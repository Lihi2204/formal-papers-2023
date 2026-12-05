module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Kume, Tomonari Sei, Andrew T. A.
   Wood, "A branch cut approach to the probability density and distribution functions of a
   linear combination of central and non-central Chi-square random variables", arXiv:2305.07434
   (v1), https://arxiv.org/abs/2305.07434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07434.BranchCutHolomorphicity
public import Papers.arxiv_2305_07434.BromwichInversion
public import Papers.arxiv_2305_07434.CdfToPdf

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2305_07434.QuadraticFormAndSpherical

/-!
# Theorem 1: Branch-Cut Contour Reductions and CDF Identity (`Theorem 1`)

Formalizes Theorem 1 of `arXiv:2305.07434v1` (`Univariate_integral_reduced.tex:572-598,
1603-1691`):

* Branch-cut contour-integral reductions (`theorem_one_pdf_even`, `theorem_one_pdf_odd`) and pure
  rescaling (`theorem_one_pdf_rescale`).
* Repaired cumulative distribution function identity (`theorem_one_cdf`) and its contour-integral
  forms (`theorem_one_cdf_contour_even`, `theorem_one_cdf_contour_odd`).
* Concrete disproof of the printed `L586`/`L589` CDF formulas missing the `n_i` exponent
  (`theorem_one_printed_cdf_counterexample`).

## Source correspondence

* `Univariate_integral_reduced.tex:572-598`, `1603-1691`.

## Formalization notes

* `Univariate_integral_reduced.tex:586, 589`: the printed CDF restatement writes
  `∏ (√θ_i / √(θ_i + θ₀))` instead of `∏ (θ_i / (θ_i + θ₀))^{n_i/2}` (proved in `L1682`),
  refuted in `theorem_one_printed_cdf_counterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal Interval NNReal Topology Pointwise

namespace Papers.arxiv_2305_07434

/-! ### 1. Theorem 1: Branch-Cut Contour Reductions for the Density -/

section TheoremOnePDF

private lemma integrand_mul_cexp_differentiableOn {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (n : Fin p → ℕ) (γ : Fin p → ℝ) (s : ℝ) :
    DifferentiableOn ℂ
      (fun t ↦ branchCutIntegrand θ n γ t * Complex.exp ((s : ℂ) * t))
      ((integrandSingularSet θ n)ᶜ) :=
  (branchCutIntegrand_differentiableOn hθ n γ).mul
    ((Complex.differentiable_exp.comp (differentiable_id.const_mul (s : ℂ))).differentiableOn)

/-- Schwarz reflection identity for `f(t) = branchCutIntegrand θ n γ t * exp(s * t)` across the
real axis away from `im = 0`. -/
theorem branchCutIntegrand_mul_cexp_sub_conj {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (n : Fin p → ℕ) (γ : Fin p → ℝ) (s x ν : ℝ) (hν : ν ≠ 0) :
    let f : ℂ → ℂ := fun t ↦ branchCutIntegrand θ n γ t * Complex.exp ((s : ℂ) * t)
    f ((x : ℂ) + (ν : ℂ) * Complex.I) - f ((x : ℂ) - (ν : ℂ) * Complex.I) =
      2 * Complex.I * ((f ((x : ℂ) + (ν : ℂ) * Complex.I)).im : ℂ) := by
  intro f
  have him : (((x : ℂ) + (ν : ℂ) * Complex.I)).im ≠ 0 := by simpa using hν
  have hconj : starRingEnd ℂ ((x : ℂ) + (ν : ℂ) * Complex.I) = (x : ℂ) - (ν : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hfc : f ((x : ℂ) - (ν : ℂ) * Complex.I) =
      starRingEnd ℂ (f ((x : ℂ) + (ν : ℂ) * Complex.I)) := by
    dsimp [f]
    rw [← hconj, branchCutIntegrand_conj_of_im_ne_zero hθ n γ him, map_mul, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal]
  rw [hfc, Complex.sub_conj]
  push_cast
  ring

private lemma tendsto_right_edge_bromwich {p : ℕ} (hp : 0 < p) {θ : Fin p → ℝ}
    (hθ : StrictMono θ) (hpos : ∀ i, 0 < θ i) {n : Fin p → ℕ} (hn : ∀ i, 0 < n i)
    (γ : Fin p → ℝ) {s t₀ : ℝ} (hs : 0 < s) (ht₀ : ∀ i : Fin p, -(θ i) < t₀) :
    Tendsto
      (fun R : ℝ ↦ Complex.I • ∫ y in (-R)..R,
        branchCutIntegrand θ n γ ((t₀ : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp ((s : ℂ) * ((t₀ : ℂ) + (y : ℂ) * Complex.I)))
      atTop
      (𝓝 (((2 * Real.pi * Complex.I) / (kappa θ n γ : ℂ)) *
        (chiSquaredLinCombPDFReal θ n γ s : ℂ))) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hbro := tendsto_bromwich_integral_chiSquaredLinCombPDFReal hpos hn γ ht₀ hs
  have hbro2 := hbro.const_mul ((2 * Real.pi * Complex.I) / (kappa θ n γ : ℂ))
  have hkap : (kappa θ n γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kappa_pos hpos n γ).ne'
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  refine hbro2.congr fun R ↦ ?_
  have hcongr : (∫ y in (-R)..R,
      naiveIntegrand θ n γ ((t₀ : ℂ) + Complex.I * (y : ℂ)) *
        Complex.exp ((s : ℂ) * ((t₀ : ℂ) + Complex.I * (y : ℂ))) * Complex.I) =
      Complex.I • ∫ y in (-R)..R,
        branchCutIntegrand θ n γ ((t₀ : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp ((s : ℂ) * ((t₀ : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_mul_const Complex.I, smul_eq_mul, mul_comm Complex.I]
    refine congrArg (· * Complex.I) (intervalIntegral.integral_congr fun y _ ↦ ?_)
    have hre : ∀ i : Fin p, -(θ i) < ((t₀ : ℂ) + (y : ℂ) * Complex.I).re := fun i ↦ by
      simpa using ht₀ i
    rw [mul_comm Complex.I (y : ℂ), ← branchCutIntegrand_eq_naiveIntegrand hθ n γ hre]
  have hcancel :
      (2 * Real.pi * Complex.I / (kappa θ n γ : ℂ)) *
        ((kappa θ n γ : ℂ) / (2 * Real.pi * Complex.I)) = 1 := by
    field_simp [hkap, hpi]
  rw [hcongr, ← mul_assoc, hcancel, one_mul]

private lemma tendsto_horiz_edge_zero {p : ℕ} (hp : 0 < p) (θ : Fin p → ℝ) {n : Fin p → ℕ}
    (hn : ∀ i, 0 < n i) (γ : Fin p → ℝ) {s t₀ σ : ℝ} (hs : 0 < s) (hσ : σ = 1 ∨ σ = -1) :
    Tendsto
      (fun R : ℝ ↦ ∫ x in (-R)..t₀,
        branchCutIntegrand θ n γ ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((s : ℂ) * ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
  let A : ℝ := Real.exp (∑ i : Fin p, γ i ^ 2 / 4)
  let C : ℝ := A * Real.exp (s * t₀) / s
  have hC : 0 ≤ C := by positivity
  have hsum : 1 ≤ ∑ i : Fin p, n i := by
    let i₀ : Fin p := ⟨0, hp⟩
    exact le_trans (hn i₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  have hlim : Tendsto (fun R : ℝ ↦ C * R ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ici_mem_atTop (max 1 (-t₀))] with R (hR : max 1 (-t₀) ≤ R)
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRt₀ : -R ≤ t₀ := by linarith [(le_max_right (1 : ℝ) (-t₀)).trans hR]
  have hσR : σ * R ≠ 0 := by rcases hσ with rfl | rfl <;> linarith
  have hσ_abs : |σ * R| = R := by
    rcases hσ with rfl | rfl <;> simp [abs_of_pos (zero_lt_one.trans_le hR1)]
  have hint_im : ∀ x : ℝ, (((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)).im = σ * R := fun x ↦ by
    simp
  have hcont_f : Continuous fun x : ℝ ↦
      branchCutIntegrand θ n γ ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((s : ℂ) * ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)) := by
    have hnaive : (fun x : ℝ ↦
        branchCutIntegrand θ n γ ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((s : ℂ) * ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I))) =
        fun x : ℝ ↦ naiveIntegrand θ n γ ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((s : ℂ) * ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)) :=
      funext fun x ↦ by
        rw [branchCutIntegrand_eq_naiveIntegrand_of_im_ne_zero θ n γ (by simpa using hσR)]
    rw [hnaive]
    refine Continuous.mul ?_ (by fun_prop)
    rw [show (fun x : ℝ ↦ naiveIntegrand θ n γ ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)) =
        fun x : ℝ ↦ Complex.exp (∑ i : Fin p, ((γ i : ℂ) ^ 2) /
          (4 * ((θ i : ℂ) + ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)))) /
          ∏ i : Fin p, ((θ i : ℂ) + ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)) ^
            ((n i : ℂ) / 2) from funext fun x ↦ naiveIntegrand_def θ n γ _]
    have hne : ∀ (i : Fin p) (x : ℝ),
        (θ i : ℂ) + ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I) ≠ 0 := fun i x h ↦ by
      have him := congrArg Complex.im h
      rw [Complex.add_im, Complex.ofReal_im, zero_add, hint_im] at him
      exact hσR him
    have hslit : ∀ (i : Fin p) (x : ℝ),
        (θ i : ℂ) + ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane :=
      fun i x ↦ Or.inr (by rw [Complex.add_im, Complex.ofReal_im, zero_add, hint_im]; exact hσR)
    refine Continuous.div (Continuous.cexp (continuous_finsetSum _ fun i _ ↦
      continuous_const.div (by fun_prop) fun x ↦ mul_ne_zero (by norm_num) (hne i x)))
      (continuous_finsetProd _ fun i _ ↦ (Continuous.cpow (by fun_prop) continuous_const
        fun x ↦ hslit i x)) fun x ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦
        Complex.cpow_ne_zero_iff.mpr (Or.inl (hne i x))
  have hnorm_le :
      ‖∫ x in (-R)..t₀, branchCutIntegrand θ n γ ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((s : ℂ) * ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I))‖ ≤
        ∫ x in (-R)..t₀, (A * R ^ (-(1 / 2 : ℝ))) * Real.exp (s * x) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hRt₀).trans
      (intervalIntegral.integral_mono_on hRt₀
        (hcont_f.intervalIntegrable (-R) t₀).norm
        ((by fun_prop : Continuous fun x : ℝ ↦
          (A * R ^ (-(1 / 2 : ℝ))) * Real.exp (s * x)).intervalIntegrable (-R) t₀)
        fun x _ ↦ ?_)
    rw [norm_mul, Complex.norm_exp,
      show ((s : ℂ) * ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)).re = s * x by simp]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact norm_branchCutIntegrand_le_inv_sqrt θ n γ hsum hR1 (by rw [hint_im, hσ_abs])
  have hint_exp : ∫ x in (-R)..t₀, (A * R ^ (-(1 / 2 : ℝ))) * Real.exp (s * x) =
      (A * R ^ (-(1 / 2 : ℝ))) * ((Real.exp (s * t₀) - Real.exp (s * (-R))) / s) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := t₀)
      (f := fun x : ℝ ↦ Real.exp (s * x) / s)
      (f' := fun x : ℝ ↦ Real.exp (s * x))
      (fun x _ ↦ (((hasDerivAt_id x).const_mul s).exp.div_const s).congr_deriv (by
        simp only [id_eq, mul_one]; field_simp [hs.ne']))
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (s * x)).intervalIntegrable (-R) t₀)
    rw [hftc, sub_div]
  refine hnorm_le.trans ?_
  rw [hint_exp]
  have hfrac : (Real.exp (s * t₀) - Real.exp (s * (-R))) / s ≤ Real.exp (s * t₀) / s :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (s * (-R))]) hs.le
  exact (mul_le_mul_of_nonneg_left hfrac (by positivity)).trans_eq (by simp only [C]; ring)

private lemma tendsto_left_edge_zero {p : ℕ} (hp : 0 < p) (θ : Fin p → ℝ) (n : Fin p → ℕ)
    (γ : Fin p → ℝ) {s : ℝ} (hs : 0 < s) {a b : ℝ → ℝ}
    (hab : ∀ᶠ R : ℝ in atTop, a R ≤ b R ∧ -R ≤ a R ∧ b R ≤ R) :
    Tendsto
      (fun R : ℝ ↦ Complex.I • ∫ y in (a R)..(b R),
        branchCutIntegrand θ n γ ((-R : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp ((s : ℂ) * ((-R : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
  let M₀ : ℝ := (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ θ) + 1
  let A : ℝ := Real.exp (∑ i : Fin p, γ i ^ 2 / 4)
  have hlim : Tendsto (fun R : ℝ ↦ (2 * A / s) * ((s * R) * Real.exp (-(s * R)))) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hs)
    simpa using h0.const_mul (2 * A / s)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hab, Ici_mem_atTop (max M₀ 0)] with R ⟨h1, h2, h3⟩ (hR : max M₀ 0 ≤ R)
  have hRM : ∀ i : Fin p, θ i + 1 ≤ R := fun i ↦ by
    have := Finset.le_sup' θ (Finset.mem_univ i)
    linarith [(le_max_left M₀ 0).trans hR]
  rw [norm_smul, Complex.norm_I, one_mul]
  have hbd : ∀ y : ℝ,
      ‖branchCutIntegrand θ n γ ((-R : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp ((s : ℂ) * ((-R : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        A * Real.exp (-s * R) := fun y ↦
    norm_branchCutIntegrand_mul_cexp_le_of_re_le θ n γ hs.le hRM (by simp)
  have hnorm : ‖∫ y in (a R)..(b R),
      branchCutIntegrand θ n γ ((-R : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp ((s : ℂ) * ((-R : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      (A * Real.exp (-s * R)) * |b R - a R| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun y _ ↦ hbd y)
  rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hnorm
  have hlen : b R - a R ≤ 2 * R := by linarith
  refine hnorm.trans ?_
  calc A * Real.exp (-s * R) * (b R - a R)
      ≤ A * Real.exp (-s * R) * (2 * R) := mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = (2 * A / s) * ((s * R) * Real.exp (-(s * R))) := by
        rw [show -s * R = -(s * R) by ring]; field_simp [hs.ne']

private lemma integrableOn_branchCut_horizontal_Iic {p : ℕ} (hp : 0 < p) {θ : Fin p → ℝ}
    (hθ : StrictMono θ) (n : Fin p → ℕ) (γ : Fin p → ℝ) {s ν σ : ℝ} (hs : 0 < s)
    (hν : 0 < ν) (hσ : σ = 1 ∨ σ = -1) (x_split : ℝ) :
    IntegrableOn
      (fun x : ℝ ↦ branchCutIntegrand θ n γ ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((s : ℂ) * ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I)))
      (Iic x_split) := by
  let f : ℂ → ℂ := fun t ↦ branchCutIntegrand θ n γ t * Complex.exp ((s : ℂ) * t)
  let M₀ : ℝ := (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ θ) + 1
  let a : ℝ := min (-M₀) x_split
  have hIic_eq : Iic x_split = Iic a ∪ Ioc a x_split :=
    (Iic_union_Ioc_eq_Iic (min_le_right _ _)).symm
  rw [hIic_eq]
  have hcont : Continuous fun x : ℝ ↦ f ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I) := by
    have him : σ * ν ≠ 0 := by rcases hσ with rfl | rfl <;> linarith
    have hf_diff := integrand_mul_cexp_differentiableOn hθ n γ s
    have hg : Continuous fun y : ℝ ↦ (y : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I := by fun_prop
    exact continuousOn_univ.mp (hf_diff.continuousOn.comp hg.continuousOn
      fun y _ ↦ notMem_integrandSingularSet_of_im_ne_zero (by simpa using him))
  have hleft : IntegrableOn (fun x : ℝ ↦ f ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I)) (Iic a) := by
    let A : ℝ := Real.exp (∑ i : Fin p, γ i ^ 2 / 4)
    have hexp_int : IntegrableOn (fun x : ℝ ↦ A * Real.exp (s * x)) (Iic a) := by
      have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) (-a)).comp_neg
      have him : (-Ioi (-a) : Set ℝ) = Iio a := by ext x; simp
      rw [him] at hi
      refine ((hi.congr_set_ae (Iio_ae_eq_Iic.symm)).const_mul A).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
      simp [mul_neg]
    refine hexp_int.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have hx_le : ∀ i : Fin p, ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I).re ≤ -(θ i) - 1 :=
      fun i ↦ by
      have := Finset.le_sup' θ (Finset.mem_univ i)
      have hx' : x ≤ -M₀ := hx.trans (min_le_left _ _)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      linarith
    have hnb := norm_branchCutIntegrand_le_of_re_le θ n γ hx_le
    dsimp only [f]
    rw [norm_mul, Complex.norm_exp, show ((s : ℂ) * ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I)).re =
      s * x by simp]
    exact mul_le_mul_of_nonneg_right hnb (Real.exp_pos _).le
  have hright : IntegrableOn (fun x : ℝ ↦ f ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I))
      (Ioc a x_split) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact hleft.union hright

private lemma oddTail_none_of_even_length {α : Type*} :
    ∀ {L : List α}, Even L.length → oddTail L = none
  | [], _ => oddTail_nil
  | [_], h => by simp at h
  | _ :: _ :: r, h => by
    rw [oddTail_cons_cons]
    exact oddTail_none_of_even_length (by
      simpa [List.length_cons, Nat.even_add_one, not_not] using h)

private lemma oddTail_eq_none_imp_even {α : Type*} :
    ∀ {L : List α}, oddTail L = none → Even L.length
  | [], _ => Even.zero
  | [_], h => by simp at h
  | _ :: _ :: r, h => by
    rw [oddTail_cons_cons] at h
    have hr := oddTail_eq_none_imp_even h
    simpa [List.length_cons, add_assoc, Nat.even_add] using hr

/-- **Theorem 1 (even count of odd multiplicities)** (`Univariate_integral_reduced.tex:572-583,
1603-1652`): contour-integral representation of `chiSquaredLinCombPDFReal θ n γ s` over
`finiteCutCycleSum θ n δ ν + typeOnePoleCycleSum θ n r` when `Even (oddIndices n).length`. -/
theorem theorem_one_pdf_even {p : ℕ} (hp : 0 < p) {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (hpos : ∀ i, 0 < θ i) {n : Fin p → ℕ} (hn : ∀ i, 0 < n i) (γ : Fin p → ℝ)
    {s : ℝ} (hs : 0 < s) (heven : Even (oddIndices n).length)
    {r δ ν : ℝ} (hr0 : 0 < r) (hr : ∀ i j : Fin p, i ≠ j → r < |θ i - θ j|)
    (hδ0 : 0 < δ) (hδ : ∀ i j : Fin p, i ≠ j → δ < |θ i - θ j|) (hν : 0 < ν) :
    ((chiSquaredLinCombPDFReal θ n γ s : ℝ) : ℂ) =
      ((kappa θ n γ : ℂ) / (2 * Real.pi * Complex.I)) *
        TauCeti.Contour.Cycle.integral
          (fun t ↦ branchCutIntegrand θ n γ t * Complex.exp ((s : ℂ) * t))
          (finiteCutCycleSum θ n δ ν + typeOnePoleCycleSum θ n r) := by
  let f : ℂ → ℂ := fun t ↦ branchCutIntegrand θ n γ t * Complex.exp ((s : ℂ) * t)
  let D : TauCeti.Contour.Cycle := finiteCutCycleSum θ n δ ν + typeOnePoleCycleSum θ n r
  have hunb_none : unboundedBranchCutStart θ n = none := by
    rw [unboundedBranchCutStart_def, oddTail_none_of_even_length heven]; rfl
  have hunb_empty : unboundedBranchCutSet θ n = ∅ :=
    even_oddIndices_unboundedBranchCutSet_empty θ heven
  let R₀ : ℝ := (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ θ) + 1
  have hR₀_pos : 0 < R₀ := by
    have := hpos ⟨0, hp⟩
    have := Finset.le_sup' θ (Finset.mem_univ ⟨0, hp⟩)
    linarith
  have hsing_box : ∀ {R : ℝ}, R₀ ≤ R → ∀ z ∈ integrandSingularSet θ n,
      z ∈ Ioo (-R) (0 : ℝ) ×ℂ Ioo (-R) R := by
    intro R hR z hz
    have hlt_R : ∀ i : Fin p, θ i < R := fun i ↦ by
      have := Finset.le_sup' θ (Finset.mem_univ i)
      linarith
    rw [Complex.mem_reProdIm]
    rw [integrandSingularSet_def, branchCutSegments_def, hunb_none] at hz
    rcases hz with (hfin | hmem_empty) | ⟨i, rfl⟩
    · rcases mem_iUnion₂.mp hfin with ⟨ab, hab, x, hx, rfl⟩
      rw [finiteBranchCutPairs_def, List.mem_map] at hab
      rcases hab with ⟨q, _, rfl⟩
      simp only [Complex.ofReal_re, Complex.ofReal_im, mem_Ioo]
      exact ⟨⟨by linarith [hx.1, hlt_R q.2], by linarith [hx.2, hpos q.1]⟩,
        ⟨by linarith, by linarith⟩⟩
    · simp at hmem_empty
    · simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
        mem_Ioo]
      exact ⟨⟨by linarith [hlt_R i], by linarith [hpos i]⟩, ⟨by linarith, by linarith⟩⟩
  have hC_in_of : ∀ {R : ℝ}, R₀ ≤ R → TauCeti.Contour.Cycle.IsIn
      (rectCycle ((-R : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) ((0 : ℂ) + (R : ℂ) * Complex.I))
      ((integrandSingularSet θ n)ᶜ) := fun {R} hR ↦ by
    rw [isIn_rectCycle_iff]
    intro z hz hzs
    have hbox := hsing_box hR z hzs
    rw [Complex.frontier_rectangle] at hz
    simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
      Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.neg_im,
      Complex.ofReal_im, Complex.mul_im, zero_add, mem_Ioo] at hz hbox
    rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;>
      linarith [hbox.1.1, hbox.1.2, hbox.2.1, hbox.2.2]
  have heq_const : ∀ᶠ R : ℝ in atTop,
      TauCeti.Contour.Cycle.integral f
          (rectCycle ((-R : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) ((0 : ℂ) + (R : ℂ) * Complex.I)) =
        TauCeti.Contour.Cycle.integral f D := by
    filter_upwards [Ici_mem_atTop R₀] with R (hR : R₀ ≤ R)
    refine TauCeti.Contour.Cycle.integral_eq_of_windingNumber_eq isOpen_univ
      (isClosed_integrandSingularSet θ n)
      ((integrand_mul_cexp_differentiableOn hθ n γ s).mono (fun _ h ↦ h.2))
      (TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
        ⟨trivial, TauCeti.Contour.Cycle.isIn_iff.mp (hC_in_of hR) hz⟩)
      (TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
        ⟨trivial, TauCeti.Contour.Cycle.isIn_iff.mp (isIn_sum_cycles hθ n hr0 hr hδ0 hδ hν) hz⟩)
      (isNullHomologous_rectCycle_univ _ _)
      (isNullHomologous_sum_cycles_univ θ n r δ ν)
      fun z hz ↦ ?_
    have hbox := hsing_box hR z hz
    rw [windingNumber_rectCycle_eq_one (by simpa using hbox),
      windingNumber_sum_cycles_eq_one hθ n hr0 hr hδ0 hδ hν ⟨hz, by simp [hunb_empty]⟩]
  have hlim_rect : Tendsto (fun R : ℝ ↦ TauCeti.Contour.Cycle.integral f
      (rectCycle ((-R : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) ((0 : ℂ) + (R : ℂ) * Complex.I)))
      atTop
      (𝓝 (((2 * Real.pi * Complex.I) / (kappa θ n γ : ℂ)) *
        (chiSquaredLinCombPDFReal θ n γ s : ℂ))) := by
    have hbot := tendsto_horiz_edge_zero hp θ hn γ (t₀ := 0) (σ := -1) hs (Or.inr rfl)
    have htop := tendsto_horiz_edge_zero hp θ hn γ (t₀ := 0) (σ := 1) hs (Or.inl rfl)
    have hright := tendsto_right_edge_bromwich hp hθ hpos hn γ hs (t₀ := 0)
      (fun i ↦ by linarith [hpos i])
    have hleft := tendsto_left_edge_zero hp θ n γ hs (a := fun R ↦ -R) (b := fun R ↦ R)
      (by filter_upwards [Ici_mem_atTop (1 : ℝ)] with R (hR : 1 ≤ R)
          exact ⟨by linarith, le_rfl, le_rfl⟩)
    have hcomb := ((hbot.sub htop).add hright).sub hleft
    rw [sub_self, zero_add, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Ici_mem_atTop R₀] with R (hR : R₀ ≤ R)
    have hcont : ContinuousOn f (frontier (Complex.Rectangle
        ((-R : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) ((0 : ℂ) + (R : ℂ) * Complex.I))) :=
      (integrand_mul_cexp_differentiableOn hθ n γ s).continuousOn.mono
        (isIn_rectCycle_iff.mp (hC_in_of hR))
    rw [integral_rectCycle hcont]
    have hre1 : ((-R : ℂ) + ((-R : ℝ) : ℂ) * Complex.I).re = -R := by simp
    have him1 : ((-R : ℂ) + ((-R : ℝ) : ℂ) * Complex.I).im = -R := by simp
    have hre2 : ((0 : ℂ) + (R : ℂ) * Complex.I).re = 0 := by simp
    have him2 : ((0 : ℂ) + (R : ℂ) * Complex.I).im = R := by simp
    rw [hre1, him1, hre2, him2]
    simp only [f, Complex.ofReal_neg, show ((-1 : ℝ) * R : ℝ) = -R by ring,
      show ((1 : ℝ) * R : ℝ) = R by ring, Complex.ofReal_zero]
  have hD_eq : TauCeti.Contour.Cycle.integral f D =
      ((2 * Real.pi * Complex.I) / (kappa θ n γ : ℂ)) *
        (chiSquaredLinCombPDFReal θ n γ s : ℂ) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (EventuallyEq.symm heq_const)) hlim_rect
  have hkap : (kappa θ n γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kappa_pos hpos n γ).ne'
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [hD_eq]
  field_simp [hkap, hpi]

/-- Existence of the starting point `c` of the unbounded branch cut when `(oddIndices n).length`
is odd. -/
theorem exists_unboundedBranchCutStart_of_odd {p : ℕ} (θ : Fin p → ℝ) {n : Fin p → ℕ}
    (hodd : Odd (oddIndices n).length) :
    ∃ c : ℝ, unboundedBranchCutStart θ n = some c := by
  have hne : oddTail (oddIndices n) ≠ none :=
    fun h ↦ Nat.not_odd_iff_even.mpr (oddTail_eq_none_imp_even h) hodd
  cases hk : oddTail (oddIndices n) with
  | none => exact absurd hk hne
  | some k => exact ⟨θ k, by rw [unboundedBranchCutStart_def, hk]; rfl⟩

/-- **Theorem 1 (odd count of odd multiplicities)** (`Univariate_integral_reduced.tex:572-583,
1603-1652`): contour-integral representation of `chiSquaredLinCombPDFReal θ n γ s` over
`finiteCutCycleSum θ n δ ν + typeOnePoleCycleSum θ n r` together with the unbounded branch-cut
jump and bridge segment at `x_split`, whenever `unboundedBranchCutStart θ n = some c`. -/
theorem theorem_one_pdf_odd {p : ℕ} (hp : 0 < p) {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (hpos : ∀ i, 0 < θ i) {n : Fin p → ℕ} (hn : ∀ i, 0 < n i) (γ : Fin p → ℝ)
    {s : ℝ} (hs : 0 < s) {c x_split : ℝ}
    (hc : unboundedBranchCutStart θ n = some c) (hx_lo : -c < x_split)
    (hx_hi : ∀ i : Fin p, θ i < c → x_split < -(θ i))
    {r δ ν : ℝ} (hr0 : 0 < r) (hr : ∀ i j : Fin p, i ≠ j → r < |θ i - θ j|)
    (hδ0 : 0 < δ) (hδ : ∀ i j : Fin p, i ≠ j → δ < |θ i - θ j|) (hν : 0 < ν) :
    let f : ℂ → ℂ := fun t ↦ branchCutIntegrand θ n γ t * Complex.exp ((s : ℂ) * t)
    ((chiSquaredLinCombPDFReal θ n γ s : ℝ) : ℂ) =
      ((kappa θ n γ : ℂ) / (2 * Real.pi * Complex.I)) *
        (TauCeti.Contour.Cycle.integral f
            (finiteCutCycleSum θ n δ ν + typeOnePoleCycleSum θ n r) -
          (∫ x in Iic x_split, (f ((x : ℂ) + (ν : ℂ) * Complex.I) -
            f ((x : ℂ) - (ν : ℂ) * Complex.I))) +
          Complex.I • ∫ y in (-ν)..ν, f ((x_split : ℂ) + (y : ℂ) * Complex.I)) := by
  intro f
  let t₀ : ℝ := max 1 (x_split + 1)
  have ht₀ : ∀ i : Fin p, -(θ i) < t₀ := fun i ↦ by
    linarith [hpos i, le_max_left (1 : ℝ) (x_split + 1)]
  have hxt : x_split ≤ t₀ := by linarith [le_max_right (1 : ℝ) (x_split + 1)]
  let D : TauCeti.Contour.Cycle := finiteCutCycleSum θ n δ ν + typeOnePoleCycleSum θ n r
  let R₁ : ℝ := max (max ν (-x_split)) (max 1 (-t₀))
  have heq_const : ∀ᶠ R : ℝ in atTop,
      TauCeti.Contour.Cycle.integral f (threeRectCycle R x_split t₀ ν R) =
        TauCeti.Contour.Cycle.integral f D := by
    filter_upwards [Ici_mem_atTop R₁] with R (hR : R₁ ≤ R)
    have hνR : ν ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
    refine TauCeti.Contour.Cycle.integral_eq_of_windingNumber_eq isOpen_univ
      (isClosed_integrandSingularSet θ n)
      ((integrand_mul_cexp_differentiableOn hθ n γ s).mono (fun _ h ↦ h.2))
      (TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
        ⟨trivial, TauCeti.Contour.Cycle.isIn_iff.mp
          (isIn_threeRectCycle hθ n hc hx_lo hx_hi ht₀ hν hνR) hz⟩)
      (TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
        ⟨trivial, TauCeti.Contour.Cycle.isIn_iff.mp (isIn_sum_cycles hθ n hr0 hr hδ0 hδ hν) hz⟩)
      (isNullHomologous_threeRectCycle_univ _ _ _ _ _)
      (isNullHomologous_sum_cycles_univ θ n r δ ν)
      fun z hz ↦ ?_
    by_cases hunb : z ∈ unboundedBranchCutSet θ n
    · rw [windingNumber_threeRectCycle_eq_zero hc hx_lo hxt hν hνR hunb,
        windingNumber_sum_cycles_eq_zero hθ n hr0 hr hδ0 hδ hunb]
    · rw [windingNumber_threeRectCycle_eq_one hθ hc hx_hi ht₀ hν hνR ⟨hz, hunb⟩,
        windingNumber_sum_cycles_eq_one hθ n hr0 hr hδ0 hδ hν ⟨hz, hunb⟩]
  have hint_pos := integrableOn_branchCut_horizontal_Iic hp hθ n γ hs hν (Or.inl rfl) x_split
  have hint_neg := integrableOn_branchCut_horizontal_Iic hp hθ n γ hs hν (Or.inr rfl) x_split
  have hpos_eq : (fun x : ℝ ↦ f ((x : ℂ) + (ν : ℂ) * Complex.I)) =
      fun x : ℝ ↦ branchCutIntegrand θ n γ ((x : ℂ) + ((1 * ν : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((s : ℂ) * ((x : ℂ) + ((1 * ν : ℝ) : ℂ) * Complex.I)) :=
    funext fun x ↦ by simp [f]
  have hneg_eq : (fun x : ℝ ↦ f ((x : ℂ) - (ν : ℂ) * Complex.I)) =
      fun x : ℝ ↦ branchCutIntegrand θ n γ ((x : ℂ) + ((-1 * ν : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((s : ℂ) * ((x : ℂ) + ((-1 * ν : ℝ) : ℂ) * Complex.I)) :=
    funext fun x ↦ by simp [f, sub_eq_add_neg]
  have hint_diff : IntegrableOn
      (fun x : ℝ ↦ f ((x : ℂ) + (ν : ℂ) * Complex.I) - f ((x : ℂ) - (ν : ℂ) * Complex.I))
      (Iic x_split) :=
    (hpos_eq ▸ hint_pos).sub (hneg_eq ▸ hint_neg)
  have hlim_jump : Tendsto
      (fun R : ℝ ↦ (∫ x in (-R)..x_split, f ((x : ℂ) + (ν : ℂ) * Complex.I)) -
        ∫ x in (-R)..x_split, f ((x : ℂ) - (ν : ℂ) * Complex.I))
      atTop
      (𝓝 (∫ x in Iic x_split,
        (f ((x : ℂ) + (ν : ℂ) * Complex.I) - f ((x : ℂ) - (ν : ℂ) * Complex.I)))) := by
    have htend := intervalIntegral_tendsto_integral_Iic x_split hint_diff
      tendsto_neg_atTop_atBot
    refine htend.congr' ?_
    filter_upwards [Ici_mem_atTop (-x_split)] with R (hR : -x_split ≤ R)
    have hRx : -R ≤ x_split := by linarith
    have hi1 := (hpos_eq ▸ hint_pos).mono_set (Ioc_subset_Iic_self (b := x_split) (a := -R))
    have hi2 := (hneg_eq ▸ hint_neg).mono_set (Ioc_subset_Iic_self (b := x_split) (a := -R))
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hRx] at hi1 hi2
    exact intervalIntegral.integral_sub hi1 hi2
  have hright := tendsto_right_edge_bromwich hp hθ hpos hn γ hs ht₀
  have hbot := tendsto_horiz_edge_zero hp θ hn γ (t₀ := t₀) (σ := -1) hs (Or.inr rfl)
  have htop := tendsto_horiz_edge_zero hp θ hn γ (t₀ := t₀) (σ := 1) hs (Or.inl rfl)
  have hleft1 := tendsto_left_edge_zero hp θ n γ hs (a := fun _ ↦ ν) (b := fun R ↦ R)
    (by filter_upwards [Ici_mem_atTop (max ν 0)] with R hR
        exact ⟨(le_max_left _ _).trans hR, by linarith [(le_max_right _ _).trans hR], le_rfl⟩)
  have hleft2 := tendsto_left_edge_zero hp θ n γ hs (a := fun R ↦ -R) (b := fun _ ↦ -ν)
    (by filter_upwards [Ici_mem_atTop (max ν 0)] with R hR
        exact ⟨by linarith [(le_max_left _ _).trans hR], le_rfl,
          by linarith [(le_max_right _ _).trans hR]⟩)
  have hmid : Tendsto
      (fun _ : ℝ ↦ Complex.I • ∫ y in (-ν)..ν, f ((x_split : ℂ) + (y : ℂ) * Complex.I))
      atTop
      (𝓝 (Complex.I • ∫ y in (-ν)..ν, f ((x_split : ℂ) + (y : ℂ) * Complex.I))) :=
    tendsto_const_nhds
  have hcomb := (((((hright.add hbot).sub htop).sub hleft1).sub hleft2).add hlim_jump).sub hmid
  rw [add_zero, sub_zero, sub_zero, sub_zero] at hcomb
  have hlim_three : Tendsto
      (fun R : ℝ ↦ TauCeti.Contour.Cycle.integral f (threeRectCycle R x_split t₀ ν R))
      atTop
      (𝓝 (((2 * Real.pi * Complex.I) / (kappa θ n γ : ℂ)) *
          (chiSquaredLinCombPDFReal θ n γ s : ℂ) +
        (∫ x in Iic x_split,
          (f ((x : ℂ) + (ν : ℂ) * Complex.I) - f ((x : ℂ) - (ν : ℂ) * Complex.I))) -
        Complex.I • ∫ y in (-ν)..ν, f ((x_split : ℂ) + (y : ℂ) * Complex.I))) := by
    refine hcomb.congr' ?_
    filter_upwards [Ici_mem_atTop R₁] with R (hR : R₁ ≤ R)
    have hνR : ν ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
    have hRx : -R ≤ x_split := by
      have := (le_max_right ν (-x_split)).trans ((le_max_left _ _).trans hR)
      linarith
    have hthree := isIn_threeRectCycle hθ n hc hx_lo hx_hi ht₀ hν hνR (M := R)
    have hmid_in : TauCeti.Contour.Cycle.IsIn
        (rectCycle ((x_split : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I) ((t₀ : ℂ) + (ν : ℂ) * Complex.I))
        ((integrandSingularSet θ n)ᶜ) := by
      rw [isIn_rectCycle_iff]
      intro z hz hzs
      rw [Complex.frontier_rectangle] at hz
      have him0 : z.im = 0 := by_contra fun h ↦ notMem_integrandSingularSet_of_im_ne_zero h hzs
      rcases hz with ⟨_, h2⟩ | ⟨h1, _⟩
      · simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, mul_zero, zero_add, mul_one, add_zero] at h2
        rcases h2 with h2' | h2' <;> linarith
      · have hre : z.re = x_split ∨ z.re = t₀ := by
          simpa only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff,
            Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re,
            Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] using h1
        by_cases hunb : z ∈ unboundedBranchCutSet θ n
        · rw [unboundedBranchCutSet_def, hc, Option.elim_some] at hunb
          rcases hunb with ⟨x, hx, rfl⟩
          simp only [Complex.ofReal_re] at hre
          rcases hre with rfl | rfl <;> linarith [mem_Iic.mp hx, hx_lo, hxt]
        · have hb := integrandSingularSet_bounded_coords hθ hc hx_hi ht₀ ⟨hzs, hunb⟩
          rcases hre with h' | h' <;> linarith [hb.1, hb.2.1]
    have hcont : ContinuousOn f
        (frontier (Complex.Rectangle (((-R : ℝ) : ℂ) + (ν : ℂ) * Complex.I)
            ((t₀ : ℂ) + (R : ℂ) * Complex.I)) ∪
          frontier (Complex.Rectangle (((-R : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)
            ((t₀ : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I)) ∪
          frontier (Complex.Rectangle ((x_split : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I)
            ((t₀ : ℂ) + (ν : ℂ) * Complex.I))) := by
      refine (integrand_mul_cexp_differentiableOn hθ n γ s).continuousOn.mono ?_
      rintro z ((hz | hz) | hz)
      · rw [Complex.frontier_rectangle] at hz
        have hzim : z.im ∈ [[ν, R]] := by
          rcases hz with ⟨_, h2⟩ | ⟨_, h2⟩
          · have h2' : z.im = ν ∨ z.im = R := by
              simpa only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff,
                Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
                Complex.I_im, mul_zero, zero_add, mul_one, add_zero] using h2
            rw [uIcc_of_le hνR]
            rcases h2' with h' | h' <;> [exact h'.symm ▸ left_mem_Icc.mpr hνR;
              exact h'.symm ▸ right_mem_Icc.mpr hνR]
          · simpa only [Set.mem_preimage, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_add, mul_one,
              add_zero] using h2
        rw [uIcc_of_le hνR] at hzim
        exact notMem_integrandSingularSet_of_im_ne_zero (by linarith [hzim.1])
      · rw [Complex.frontier_rectangle] at hz
        have hzim : z.im ∈ [[-R, -ν]] := by
          rcases hz with ⟨_, h2⟩ | ⟨_, h2⟩
          · have h2' : z.im = -R ∨ z.im = -ν := by
              simpa only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff,
                Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
                Complex.I_im, mul_zero, zero_add, mul_one, add_zero] using h2
            rw [uIcc_of_le (by linarith : -R ≤ -ν)]
            rcases h2' with h' | h' <;> constructor <;> linarith
          · simpa only [Set.mem_preimage, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_add, mul_one,
              add_zero] using h2
        rw [uIcc_of_le (by linarith : -R ≤ -ν)] at hzim
        exact notMem_integrandSingularSet_of_im_ne_zero (by linarith [hzim.2])
      · exact isIn_rectCycle_iff.mp hmid_in hz
    rw [integral_threeRectCycle hcont hRx hxt hν.le hνR]
    simp only [f, show ((-1 : ℝ) * R : ℝ) = -R by ring, show ((1 : ℝ) * R : ℝ) = R by ring]
    have heq_bot : (∫ x in (-R)..t₀, branchCutIntegrand θ n γ ((x : ℂ) - (R : ℂ) * Complex.I) *
        Complex.exp ((s : ℂ) * ((x : ℂ) - (R : ℂ) * Complex.I))) =
        ∫ x in (-R)..t₀, branchCutIntegrand θ n γ ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((s : ℂ) * ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) :=
      intervalIntegral.integral_congr fun x _ ↦ by
        rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
    rw [heq_bot]
    simp only [smul_eq_mul]
    ring
  have hD_eq := tendsto_nhds_unique (tendsto_const_nhds.congr' (EventuallyEq.symm heq_const))
    hlim_three
  have hkap : (kappa θ n γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kappa_pos hpos n γ).ne'
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hsub : ((2 * Real.pi * Complex.I) / (kappa θ n γ : ℂ)) *
      (chiSquaredLinCombPDFReal θ n γ s : ℂ) =
      TauCeti.Contour.Cycle.integral f D -
        (∫ x in Iic x_split,
          (f ((x : ℂ) + (ν : ℂ) * Complex.I) - f ((x : ℂ) - (ν : ℂ) * Complex.I))) +
        Complex.I • ∫ y in (-ν)..ν, f ((x_split : ℂ) + (y : ℂ) * Complex.I) := by
    linear_combination -hD_eq
  dsimp only [D] at hsub
  have hfin := congrArg (((kappa θ n γ : ℂ) / (2 * Real.pi * Complex.I)) * ·) hsub
  rw [← hfin, ← mul_assoc, show ((kappa θ n γ : ℂ) / (2 * Real.pi * Complex.I)) *
    ((2 * Real.pi * Complex.I) / (kappa θ n γ : ℂ)) = 1 by field_simp [hkap, hpi], one_mul]

/-- **Theorem 1 (rescaling relation)** (`Univariate_integral_reduced.tex:577`):
`f_{θ, γ^2, n}(s) = s⁻¹ * f_{s θ, s γ^2, n}(1)`. -/
theorem theorem_one_pdf_rescale {ι : Type*} [Fintype ι] {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i)
    {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    chiSquaredLinCombPDFReal θ n γ s =
      s⁻¹ * chiSquaredLinCombPDFReal (fun i ↦ s * θ i) n (fun i ↦ Real.sqrt s * γ i) 1 :=
  chiSquaredLinCombPDFReal_rescale hθ hn γ hs

end TheoremOnePDF

/-! ### 2. Theorem 1: Repaired CDF Identity and Printed `L586`/`L589` Disproof -/

section TheoremOneCDF

/-- Reindexing invariance of `chiSquaredLinCombPDFReal` along any finite equivalence
`e : ι ≃ κ`. -/
theorem chiSquaredLinCombPDFReal_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) {θ : κ → ℝ} (hθ : ∀ i, 0 < θ i) {n : κ → ℕ} (hn : ∀ i, 0 < n i)
    (γ : κ → ℝ) (s : ℝ) :
    chiSquaredLinCombPDFReal (θ ∘ e) (n ∘ e) (γ ∘ e) s =
      chiSquaredLinCombPDFReal θ n γ s := by
  by_cases hs : s ≤ 0
  · rw [chiSquaredLinCombPDFReal_of_nonpos _ _ _ hs, chiSquaredLinCombPDFReal_of_nonpos _ _ _ hs]
  · have hs0 : 0 < s := lt_of_not_ge hs
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · have : IsEmpty ι := Function.isEmpty e
      simp [chiSquaredLinCombPDFReal_def, not_nonempty_iff.mpr this,
        not_nonempty_iff.mpr hκ]
    · have : Nonempty ι := ⟨e.symm hκ.some⟩
      have hθ' : ∀ i : ι, 0 < (θ ∘ e) i := fun i ↦ hθ (e i)
      have hn' : ∀ i : ι, 0 < (n ∘ e) i := fun i ↦ hn (e i)
      have hint1 : IntegrableOn (chiSquaredLinCombPDFReal (θ ∘ e) (n ∘ e) (γ ∘ e)) (Ioi 0) := by
        simpa using (integrable_exp_neg_mul_chiSquaredLinCombPDFReal hθ' hn' (γ ∘ e) (t := 0)
          fun i ↦ neg_lt_zero.mpr (hθ' i)).integrableOn
      have hint2 : IntegrableOn (chiSquaredLinCombPDFReal θ n γ) (Ioi 0) := by
        simpa using (integrable_exp_neg_mul_chiSquaredLinCombPDFReal hθ hn γ (t := 0)
          fun i ↦ neg_lt_zero.mpr (hθ i)).integrableOn
      have heq := eqOn_Ioi_zero_of_forall_integral_exp_neg_natCast_mul_eq_zero
        ((continuousOn_chiSquaredLinCombPDFReal_Ioi _ _ _).sub
          (continuousOn_chiSquaredLinCombPDFReal_Ioi _ _ _))
        (hint1.sub hint2) (fun m ↦ by
          have hm1 : ∀ i : ι, -((θ ∘ e) i) < (m : ℝ) :=
            fun i ↦ lt_of_lt_of_le (neg_lt_zero.mpr (hθ' i)) (Nat.cast_nonneg m)
          have hm2 : ∀ j : κ, -(θ j) < (m : ℝ) :=
            fun j ↦ lt_of_lt_of_le (neg_lt_zero.mpr (hθ j)) (Nat.cast_nonneg m)
          have hi1 := (integrable_exp_neg_mul_chiSquaredLinCombPDFReal hθ' hn' (γ ∘ e)
            hm1).integrableOn (s := Ioi (0 : ℝ))
          have hi2 := (integrable_exp_neg_mul_chiSquaredLinCombPDFReal hθ hn γ hm2).integrableOn
            (s := Ioi (0 : ℝ))
          have hrew : (fun x : ℝ ↦ Real.exp (-(m : ℝ) * x) *
              (chiSquaredLinCombPDFReal (θ ∘ e) (n ∘ e) (γ ∘ e) -
                chiSquaredLinCombPDFReal θ n γ) x) =
              fun x ↦ Real.exp (-(m : ℝ) * x) *
                chiSquaredLinCombPDFReal (θ ∘ e) (n ∘ e) (γ ∘ e) x -
                Real.exp (-(m : ℝ) * x) * chiSquaredLinCombPDFReal θ n γ x :=
            funext fun x ↦ by dsimp only [Pi.sub_apply]; ring
          rw [hrew, integral_sub hi1 hi2,
            integral_Ioi_exp_neg_mul_chiSquaredLinCombPDFReal hθ' hn' (γ ∘ e) hm1,
            integral_Ioi_exp_neg_mul_chiSquaredLinCombPDFReal hθ hn γ hm2]
          simp only [Function.comp_apply]
          rw [Fintype.prod_equiv e _ (fun j ↦ (θ j / (θ j + (m : ℝ))) ^ ((n j : ℝ) / 2) *
              Real.exp (γ j ^ 2 / (4 * θ j) * (θ j / (θ j + (m : ℝ)) - 1))) (fun _ ↦ rfl),
            sub_self]) s hs0
      exact sub_eq_zero.mp heq

private def finOneSumEquivFinSucc (p : ℕ) : Fin 1 ⊕ Fin p ≃ Fin (p + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv
    | Sum.inl a => by fin_cases a; rfl
    | Sum.inr i => rfl
  right_inv := Fin.cases rfl (fun _ ↦ rfl)

private lemma cons_comp_finOneSumEquivFinSucc {p : ℕ} {α : Type*} (a₀ : α) (f : Fin p → α) :
    (Fin.cons a₀ f) ∘ finOneSumEquivFinSucc p = Sum.elim (fun _ ↦ a₀) f := by
  ext x
  rcases x with a | i
  · rfl
  · simp [finOneSumEquivFinSucc]

/-- Prepending `θ₀` to `fun i ↦ θ i + θ₀` preserves strict monotonicity whenever `θ` is strictly
increasing and strictly positive. -/
theorem strictMono_cons_add {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (hpos : ∀ i, 0 < θ i) (θ₀ : ℝ) :
    StrictMono (Fin.cons θ₀ (fun i ↦ θ i + θ₀)) := by
  intro i j hij
  refine Fin.cases (fun h0 ↦ ?_) (fun i' h' ↦ ?_) i hij
  · refine Fin.cases (fun h00 ↦ (lt_irrefl _ h00).elim) (fun j' _ ↦ ?_) j h0
    simp only [Fin.cons_zero, Fin.cons_succ, lt_add_iff_pos_left]
    exact hpos j'
  · refine Fin.cases (fun h0 ↦ (Nat.not_lt_zero _ h0).elim) (fun j' hij' ↦ ?_) j h'
    simp only [Fin.cons_succ, add_lt_add_iff_right]
    exact hθ (Fin.succ_lt_succ_iff.mp hij')

/-- Prepending degree `2` shifts `oddIndices` by `Fin.succ` without changing its parity. -/
theorem oddIndices_cons_two {p : ℕ} (n : Fin p → ℕ) :
    oddIndices (Fin.cons 2 n) = (oddIndices n).map Fin.succ := by
  rw [oddIndices_def, oddIndices_def, List.finRange_succ, List.filter_cons,
    ite_eq_right_iff.mpr (fun h ↦ by simp only [Fin.cons_zero] at h; exact absurd h (by decide)),
    List.filter_map]
  congr 1

private lemma oddTail_map {α β : Type*} (f : α → β) :
    ∀ L : List α, oddTail (L.map f) = (oddTail L).map f
  | [] => by simp
  | [a] => by simp
  | _ :: _ :: r => by simp [oddTail_map f r]

private lemma pos_cons_real {p : ℕ} {a₀ : ℝ} {f : Fin p → ℝ} (ha₀ : 0 < a₀)
    (hf : ∀ i, 0 < f i) : ∀ j : Fin (p + 1), 0 < Fin.cons (α := fun _ ↦ ℝ) a₀ f j :=
  Fin.cases ha₀ hf

private lemma pos_cons_nat {p : ℕ} {a₀ : ℕ} {f : Fin p → ℕ} (ha₀ : 0 < a₀)
    (hf : ∀ i, 0 < f i) : ∀ j : Fin (p + 1), 0 < Fin.cons (α := fun _ ↦ ℕ) a₀ f j :=
  Fin.cases ha₀ hf

/-- Under `θAug = Fin.cons θ₀ (fun i ↦ θ i + θ₀)` and `nAug = Fin.cons 2 n`, any unbounded
branch-cut endpoint `c` translates to `c + θ₀`. -/
theorem unboundedBranchCutStart_cons_add {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) (θ₀ : ℝ) :
    unboundedBranchCutStart (Fin.cons θ₀ (fun i ↦ θ i + θ₀)) (Fin.cons 2 n) =
      (unboundedBranchCutStart θ n).map (· + θ₀) := by
  rw [unboundedBranchCutStart_def, unboundedBranchCutStart_def, oddIndices_cons_two, oddTail_map]
  cases oddTail (oddIndices n) <;> simp [Fin.cons_succ]

/-- **Theorem 1 (repaired CDF identity)** (`Univariate_integral_reduced.tex:585-594, 1653-1691`):
exact distribution function `P(X ≤ x)` for `x > 0` and any auxiliary rate `θ₀ > 0` in terms of
the augmented density `f_{\tilde\theta, \tilde\gamma^2, (2, n)}` on `Fin (p + 1)` and its
rescaled evaluation at `1`, with the repaired `n_i / 2` exponent on `∏ (θ_i / (θ_i + θ₀))`. -/
theorem theorem_one_cdf {p : ℕ} {θ : Fin p → ℝ} (hθ : ∀ i, 0 < θ i) {n : Fin p → ℕ}
    (hn : ∀ i, 0 < n i) (γ : Fin p → ℝ) {θ₀ x : ℝ} (hθ₀ : 0 < θ₀) (hx : 0 < x) :
    (chiSquaredLinCombMeasure θ (fun i ↦ (n i : ℝ))
        (fun i ↦ ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩)
        (Iic x)).toReal =
      (Real.exp (x * θ₀) / θ₀) *
        chiSquaredLinCombPDFReal (Fin.cons (α := fun _ ↦ ℝ) θ₀ (fun i ↦ θ i + θ₀)) (Fin.cons 2 n)
          (Fin.cons (α := fun _ ↦ ℝ) 0 γ) x *
        (∏ i : Fin p, (θ i / (θ i + θ₀)) ^ ((n i : ℝ) / 2)) *
        Real.exp (-∑ i : Fin p, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀))) ∧
      (chiSquaredLinCombMeasure θ (fun i ↦ (n i : ℝ))
        (fun i ↦ ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩)
        (Iic x)).toReal =
      (Real.exp (x * θ₀) / (x * θ₀)) *
        chiSquaredLinCombPDFReal
          (fun j ↦ x * Fin.cons (α := fun _ ↦ ℝ) θ₀ (fun i ↦ θ i + θ₀) j) (Fin.cons 2 n)
          (fun j ↦ Real.sqrt x * Fin.cons (α := fun _ ↦ ℝ) 0 γ j) 1 *
        (∏ i : Fin p, (θ i / (θ i + θ₀)) ^ ((n i : ℝ) / 2)) *
        Real.exp (-∑ i : Fin p, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀))) := by
  let θAug : Fin (p + 1) → ℝ := Fin.cons θ₀ (fun i ↦ θ i + θ₀)
  let nAug : Fin (p + 1) → ℕ := Fin.cons 2 n
  let γAug : Fin (p + 1) → ℝ := Fin.cons (0 : ℝ) γ
  have hθAug : ∀ j : Fin (p + 1), 0 < θAug j :=
    pos_cons_real hθ₀ fun i ↦ add_pos (hθ i) hθ₀
  have hnAug : ∀ j : Fin (p + 1), 0 < nAug j :=
    pos_cons_nat (by norm_num) hn
  have haug_eq : chiSquaredLinCombPDFReal (cdfAugTheta θ₀ θ) (cdfAugDeg n) (cdfAugGamma γ) x =
      chiSquaredLinCombPDFReal θAug nAug γAug x := by
    rw [← chiSquaredLinCombPDFReal_comp_equiv (finOneSumEquivFinSucc p) hθAug hnAug γAug x]
    rw [cdfAugTheta_def, cdfAugDeg_def, cdfAugGamma_def,
      cons_comp_finOneSumEquivFinSucc θ₀ (fun i ↦ θ i + θ₀),
      cons_comp_finOneSumEquivFinSucc 2 n, cons_comp_finOneSumEquivFinSucc (0 : ℝ) γ]
  have h1 := chiSquaredLinCombMeasure_Iic_eq_pdf hθ hn γ hθ₀ hx
  rw [haug_eq] at h1
  have h1' : (chiSquaredLinCombMeasure θ (fun i ↦ (n i : ℝ))
      (fun i ↦ ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩)
      (Iic x)).toReal =
      (Real.exp (x * θ₀) / θ₀) * chiSquaredLinCombPDFReal θAug nAug γAug x *
        (∏ i : Fin p, (θ i / (θ i + θ₀)) ^ ((n i : ℝ) / 2)) *
        Real.exp (-∑ i : Fin p, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀))) := by
    rw [h1]; ring
  refine ⟨h1', ?_⟩
  rw [h1', chiSquaredLinCombPDFReal_rescale hθAug hnAug γAug hx]
  dsimp only [θAug, nAug, γAug]
  field_simp [hx.ne', hθ₀.ne']

private lemma cons_add_sep {p : ℕ} {θ : Fin p → ℝ} {a : ℝ} (ha0 : 0 ≤ a)
    (ha_sep : ∀ i j : Fin p, i ≠ j → a < |θ i - θ j|) (ha_pos : ∀ i : Fin p, a < θ i) (θ₀ : ℝ) :
    ∀ j k : Fin (p + 1), j ≠ k →
      a < |Fin.cons (α := fun _ ↦ ℝ) θ₀ (fun i ↦ θ i + θ₀) j -
        Fin.cons (α := fun _ ↦ ℝ) θ₀ (fun i ↦ θ i + θ₀) k| := by
  refine Fin.cases ?_ (fun j' ↦ ?_)
  · refine Fin.cases (fun h ↦ (h rfl).elim) (fun k' _ ↦ ?_)
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [show θ₀ - (θ k' + θ₀) = -(θ k') by ring, abs_neg,
      abs_of_pos (lt_of_le_of_lt ha0 (ha_pos k'))]
    exact ha_pos k'
  · refine Fin.cases (fun _ ↦ ?_) (fun k' hjk ↦ ?_)
    · simp only [Fin.cons_zero, Fin.cons_succ]
      rw [show θ j' + θ₀ - θ₀ = θ j' by ring, abs_of_pos (lt_of_le_of_lt ha0 (ha_pos j'))]
      exact ha_pos j'
    · simp only [Fin.cons_succ, add_sub_add_right_eq_sub]
      exact ha_sep j' k' (fun h ↦ hjk (congrArg Fin.succ h))

/-- **Theorem 1 CDF (contour representation, even odd-multiplicity count)**
(`Univariate_integral_reduced.tex:1689`): substituting the Theorem 1 contour representation into
the augmented density on `Fin (p + 1)` when `Even (oddIndices n).length`. -/
theorem theorem_one_cdf_contour_even {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (hpos : ∀ i, 0 < θ i) {n : Fin p → ℕ} (hn : ∀ i, 0 < n i) (γ : Fin p → ℝ)
    {θ₀ x : ℝ} (hθ₀ : 0 < θ₀) (hx : 0 < x) (heven : Even (oddIndices n).length)
    {r δ ν : ℝ} (hr0 : 0 < r) (hr : ∀ i j : Fin p, i ≠ j → r < |θ i - θ j|)
    (hrθ : ∀ i : Fin p, r < θ i)
    (hδ0 : 0 < δ) (hδ : ∀ i j : Fin p, i ≠ j → δ < |θ i - θ j|)
    (hδθ : ∀ i : Fin p, δ < θ i) (hν : 0 < ν) :
    let θAug : Fin (p + 1) → ℝ := Fin.cons θ₀ (fun i ↦ θ i + θ₀)
    let nAug : Fin (p + 1) → ℕ := Fin.cons 2 n
    let γAug : Fin (p + 1) → ℝ := Fin.cons (0 : ℝ) γ
    ((chiSquaredLinCombMeasure θ (fun i ↦ (n i : ℝ))
        (fun i ↦ ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hpos i)).le⟩)
        (Iic x)).toReal : ℂ) =
      ((Real.exp (x * θ₀) / θ₀ : ℝ) : ℂ) *
        (((kappa θAug nAug γAug : ℂ) / (2 * Real.pi * Complex.I)) *
          TauCeti.Contour.Cycle.integral
            (fun t ↦ branchCutIntegrand θAug nAug γAug t * Complex.exp ((x : ℂ) * t))
            (finiteCutCycleSum θAug nAug δ ν + typeOnePoleCycleSum θAug nAug r)) *
        ((∏ i : Fin p, (θ i / (θ i + θ₀)) ^ ((n i : ℝ) / 2) : ℝ) : ℂ) *
        ((Real.exp (-∑ i : Fin p, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀))) : ℝ) : ℂ) := by
  intro θAug nAug γAug
  have hθAug : ∀ j : Fin (p + 1), 0 < θAug j :=
    pos_cons_real hθ₀ fun i ↦ add_pos (hpos i) hθ₀
  have hnAug : ∀ j : Fin (p + 1), 0 < nAug j :=
    pos_cons_nat (by norm_num) hn
  have hevenAug : Even (oddIndices nAug).length := by
    simpa [nAug, oddIndices_cons_two] using heven
  have hcdf := (theorem_one_cdf hpos hn γ hθ₀ hx).1
  have hpdf := theorem_one_pdf_even (Nat.succ_pos p) (strictMono_cons_add hθ hpos θ₀)
    hθAug hnAug γAug hx hevenAug hr0 (cons_add_sep hr0.le hr hrθ θ₀) hδ0
    (cons_add_sep hδ0.le hδ hδθ θ₀) hν
  have hcdfC := congrArg ((↑) : ℝ → ℂ) hcdf
  simp only [Complex.ofReal_mul] at hcdfC
  rw [hcdfC, hpdf]

/-- **Theorem 1 CDF (contour representation, odd odd-multiplicity count)**
(`Univariate_integral_reduced.tex:1689`): substituting the Theorem 1 odd-count contour
representation into the augmented density on `Fin (p + 1)`. -/
theorem theorem_one_cdf_contour_odd {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (hpos : ∀ i, 0 < θ i) {n : Fin p → ℕ} (hn : ∀ i, 0 < n i) (γ : Fin p → ℝ)
    {θ₀ x c x_split : ℝ} (hθ₀ : 0 < θ₀) (hx : 0 < x)
    (hc : unboundedBranchCutStart θ n = some c) (hx_lo : -c < x_split) (hx_neg : x_split < 0)
    (hx_hi : ∀ i : Fin p, θ i < c → x_split < -(θ i))
    {r δ ν : ℝ} (hr0 : 0 < r) (hr : ∀ i j : Fin p, i ≠ j → r < |θ i - θ j|)
    (hrθ : ∀ i : Fin p, r < θ i)
    (hδ0 : 0 < δ) (hδ : ∀ i j : Fin p, i ≠ j → δ < |θ i - θ j|)
    (hδθ : ∀ i : Fin p, δ < θ i) (hν : 0 < ν) :
    let θAug : Fin (p + 1) → ℝ := Fin.cons θ₀ (fun i ↦ θ i + θ₀)
    let nAug : Fin (p + 1) → ℕ := Fin.cons 2 n
    let γAug : Fin (p + 1) → ℝ := Fin.cons (0 : ℝ) γ
    let f : ℂ → ℂ := fun t ↦ branchCutIntegrand θAug nAug γAug t * Complex.exp ((x : ℂ) * t)
    ((chiSquaredLinCombMeasure θ (fun i ↦ (n i : ℝ))
        (fun i ↦ ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hpos i)).le⟩)
        (Iic x)).toReal : ℂ) =
      ((Real.exp (x * θ₀) / θ₀ : ℝ) : ℂ) *
        (((kappa θAug nAug γAug : ℂ) / (2 * Real.pi * Complex.I)) *
          (TauCeti.Contour.Cycle.integral f
              (finiteCutCycleSum θAug nAug δ ν + typeOnePoleCycleSum θAug nAug r) -
            (∫ t in Iic (x_split - θ₀), (f ((t : ℂ) + (ν : ℂ) * Complex.I) -
              f ((t : ℂ) - (ν : ℂ) * Complex.I))) +
            Complex.I • ∫ y in (-ν)..ν,
              f (((x_split - θ₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) *
        ((∏ i : Fin p, (θ i / (θ i + θ₀)) ^ ((n i : ℝ) / 2) : ℝ) : ℂ) *
        ((Real.exp (-∑ i : Fin p, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀))) : ℝ) : ℂ) := by
  intro θAug nAug γAug f
  have hθAug : ∀ j : Fin (p + 1), 0 < θAug j :=
    pos_cons_real hθ₀ fun i ↦ add_pos (hpos i) hθ₀
  have hnAug : ∀ j : Fin (p + 1), 0 < nAug j :=
    pos_cons_nat (by norm_num) hn
  have hcAug : unboundedBranchCutStart θAug nAug = some (c + θ₀) := by
    rw [unboundedBranchCutStart_cons_add, hc]; rfl
  have hx_lo' : -(c + θ₀) < x_split - θ₀ := by linarith
  have hx_hi' : ∀ j : Fin (p + 1), θAug j < c + θ₀ → x_split - θ₀ < -(θAug j) := by
    refine Fin.cases (fun _ ↦ ?_) (fun i hi ↦ ?_)
    · simp only [θAug, Fin.cons_zero]; linarith
    · simp only [θAug, Fin.cons_succ] at hi ⊢
      linarith [hx_hi i (by linarith)]
  have hcdf := (theorem_one_cdf hpos hn γ hθ₀ hx).1
  have hpdf := theorem_one_pdf_odd (Nat.succ_pos p) (strictMono_cons_add hθ hpos θ₀)
    hθAug hnAug γAug hx hcAug hx_lo' hx_hi' hr0 (cons_add_sep hr0.le hr hrθ θ₀) hδ0
    (cons_add_sep hδ0.le hδ hδθ θ₀) hν
  have hcdfC := congrArg ((↑) : ℝ → ℂ) hcdf
  simp only [Complex.ofReal_mul] at hcdfC
  rw [hcdfC, hpdf]

/-- Concrete disproof of both printed `L586` and `L589` CDF formulas in Theorem 1
(`Univariate_integral_reduced.tex:586, 589`) at `p = 1, θ = ![1], n = ![2], γ = ![0], θ₀ = 1,
x = 1`: all standing assumptions hold, while both printed RHS formulas replace
`(θ_i / (θ_i + θ₀)) ^ (n_i / 2)` by `√θ_i / √(θ_i + θ₀)` and differ strictly from `P(X ≤ 1)`. -/
theorem theorem_one_printed_cdf_counterexample :
    let θ : Fin 1 → ℝ := ![1]
    let n : Fin 1 → ℕ := ![2]
    let γ : Fin 1 → ℝ := ![0]
    let θ₀ : ℝ := 1
    let x : ℝ := 1
    let lhs := (chiSquaredLinCombMeasure θ (fun i ↦ (n i : ℝ))
      (fun i ↦ ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _)
        (mul_pos two_pos (by fin_cases i; norm_num [θ] : 0 < θ i)).le⟩)
      (Iic x)).toReal
    let rhs586 := (Real.exp (x * θ₀) / θ₀) *
      chiSquaredLinCombPDFReal (Fin.cons (α := fun _ ↦ ℝ) θ₀ (fun i ↦ θ i + θ₀)) (Fin.cons 2 n)
        (Fin.cons (α := fun _ ↦ ℝ) 0 γ) x *
      (∏ i : Fin 1, Real.sqrt (θ i) / Real.sqrt (θ i + θ₀)) *
      Real.exp (-∑ i : Fin 1, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀)))
    let rhs589 := (Real.exp (x * θ₀) / (x * θ₀)) *
      chiSquaredLinCombPDFReal
        (fun j ↦ x * Fin.cons (α := fun _ ↦ ℝ) θ₀ (fun i ↦ θ i + θ₀) j) (Fin.cons 2 n)
        (fun j ↦ Real.sqrt x * Fin.cons (α := fun _ ↦ ℝ) 0 γ j) 1 *
      (∏ i : Fin 1, Real.sqrt (θ i) / Real.sqrt (θ i + θ₀)) *
      Real.exp (-∑ i : Fin 1, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀)))
    StrictMono θ ∧ (∀ i, 0 < θ i) ∧ (∀ i, 0 < n i) ∧ 0 < θ₀ ∧ 0 < x ∧
      lhs ≠ rhs586 ∧ lhs ≠ rhs589 := by
  intro θ n γ θ₀ x lhs rhs586 rhs589
  have hθ_sm : StrictMono θ := fun i j hij ↦ by fin_cases i; fin_cases j; cases hij
  have hθ_pos : ∀ i, 0 < θ i := fun i ↦ by fin_cases i; norm_num [θ]
  have hn_pos : ∀ i, 0 < n i := fun i ↦ by fin_cases i; norm_num [n]
  let θAug : Fin 2 → ℝ := Fin.cons (α := fun _ ↦ ℝ) θ₀ (fun i ↦ θ i + θ₀)
  let nAug : Fin 2 → ℕ := Fin.cons (α := fun _ ↦ ℕ) 2 n
  let γAug : Fin 2 → ℝ := Fin.cons (α := fun _ ↦ ℝ) 0 γ
  have hθAug_pos : ∀ j : Fin 2, 0 < θAug j :=
    pos_cons_real one_pos fun i ↦ add_pos (hθ_pos i) one_pos
  have hnAug_pos : ∀ j : Fin 2, 0 < nAug j :=
    pos_cons_nat (by norm_num) hn_pos
  have htrue := (theorem_one_cdf hθ_pos hn_pos γ one_pos one_pos).1
  change lhs = _ at htrue
  have hpdf_pos : 0 < chiSquaredLinCombPDFReal θAug nAug γAug x :=
    chiSquaredLinCombPDFReal_pos hθAug_pos hnAug_pos γAug one_pos
  have hfac_ne : (1 / 2 : ℝ) ≠ Real.sqrt 1 / Real.sqrt 2 := by
    intro h
    have hsq := congrArg (· ^ 2) h
    norm_num [div_pow] at hsq
  have hne1 : lhs ≠ rhs586 := by
    rw [htrue]
    intro heq
    let C : ℝ := (Real.exp (x * θ₀) / θ₀) * chiSquaredLinCombPDFReal θAug nAug γAug x *
      Real.exp (-∑ i : Fin 1, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀)))
    have hC_pos : 0 < C :=
      mul_pos (mul_pos (div_pos (Real.exp_pos _) one_pos) hpdf_pos) (Real.exp_pos _)
    have hmul : C * (1 / 2 : ℝ) = C * (Real.sqrt 1 / Real.sqrt 2) := by
      have hL : (Real.exp (x * θ₀) / θ₀) * chiSquaredLinCombPDFReal θAug nAug γAug x *
          (∏ i : Fin 1, (θ i / (θ i + θ₀)) ^ ((n i : ℝ) / 2)) *
          Real.exp (-∑ i : Fin 1, γ i ^ 2 * θ₀ / (4 * θ i * (θ i + θ₀))) = C * (1 / 2 : ℝ) := by
        simp only [C, Fin.prod_univ_one, θ, n, θ₀, Matrix.cons_val_zero]
        norm_num
        ring
      have hR : rhs586 = C * (Real.sqrt 1 / Real.sqrt 2) := by
        dsimp only [rhs586]
        simp only [C, θAug, nAug, γAug, Fin.prod_univ_one, θ, θ₀, Matrix.cons_val_zero]
        norm_num
        ring
      exact hL.symm.trans (heq.trans hR)
    exact hfac_ne (mul_left_cancel₀ hC_pos.ne' hmul)
  have h589_eq : rhs589 = rhs586 := by
    dsimp only [rhs589, rhs586]
    simp only [x, one_mul, Real.sqrt_one]
  exact ⟨hθ_sm, hθ_pos, hn_pos, one_pos, one_pos, hne1, h589_eq ▸ hne1⟩

end TheoremOneCDF

end Papers.arxiv_2305_07434
