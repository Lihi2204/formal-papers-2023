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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2305_18471.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Formalized Source Discrepancies for `arXiv:2305.18471v1`

Concrete counterexamples and refutations for the three discrepancies in Wang, Zhang, Ma, and
Chen (`arXiv:2305.18471v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
1. Literal `1 / L₀` radius in Assumption 6 refutes Lemma 4 (`Main_Results.tex:406`,
   `Appendix.tex:453, 462`).
2. Example 1 second moment `c ∈ (0, 1)` and inverted coordinate ratio (`Main_Results.tex:345`).
3. Theorem 5 step sequence monotonicity, gradient sign, and jump (`Appendix.tex:639–659`).
-/

public section

namespace Papers.arxiv_2305_18471

open MeasureTheory Filter ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace BigOperators Topology ENNReal

/-! ## Erratum 1: Literal `1 / L₀` Radius in Assumption 6 Refutes Lemma 4 -/

/-- Literal `(L₀, L₁)`-smoothness condition from `Main_Results.tex:406` (`assum: non-smooth`),
using the radius `‖w₁ - w₂‖ ≤ 1 / L₀` rather than `1 / L₁`. -/
def IsL0L1SmoothLiteralRadius {d : ℕ} (L₀ L₁ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < L₀ ∧ 0 < L₁ ∧ Differentiable ℝ f ∧
    ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), ‖w₁ - w₂‖ ≤ 1 / L₀ →
      ‖gradient f w₁ - gradient f w₂‖ ≤ (L₁ * ‖gradient f w₁‖ + L₀) * ‖w₁ - w₂‖

theorem isL0L1SmoothLiteralRadius_def {d : ℕ} (L₀ L₁ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsL0L1SmoothLiteralRadius L₀ L₁ f =
      (0 < L₀ ∧ 0 < L₁ ∧ Differentiable ℝ f ∧
        ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), ‖w₁ - w₂‖ ≤ 1 / L₀ →
          ‖gradient f w₁ - gradient f w₂‖ ≤ (L₁ * ‖gradient f w₁‖ + L₀) * ‖w₁ - w₂‖) := by rfl

@[simp]
theorem isL0L1SmoothLiteralRadius_iff {d : ℕ} {L₀ L₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsL0L1SmoothLiteralRadius L₀ L₁ f ↔
      0 < L₀ ∧ 0 < L₁ ∧ Differentiable ℝ f ∧
        ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), ‖w₁ - w₂‖ ≤ 1 / L₀ →
          ‖gradient f w₁ - gradient f w₂‖ ≤ (L₁ * ‖gradient f w₁‖ + L₀) * ‖w₁ - w₂‖ := by rfl

private theorem abs_exp_sub_one_le {u : ℝ} (hu : |u| ≤ 2 / 25) :
    |Real.exp u - 1| ≤ (5 / 4 : ℝ) * |u| := by
  rcases le_or_gt 0 u with hu0 | hu0
  · have hu_le : u ≤ 2 / 25 := by rwa [abs_of_nonneg hu0] at hu
    have hexp_pos := Real.exp_pos u
    have hinv : 1 - u ≤ (Real.exp u)⁻¹ := by
      have h0 := Real.add_one_le_exp (-u); rw [Real.exp_neg] at h0; linarith
    have hmul : (1 - u) * Real.exp u ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right hinv hexp_pos.le
      rwa [inv_mul_cancel₀ hexp_pos.ne'] at h1
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu0)), abs_of_nonneg hu0]; nlinarith
  · rw [abs_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hu0)), abs_of_neg hu0]
    linarith [Real.add_one_le_exp u]

private theorem hasGradientAt_erratumExpObj (w : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1250 * Real.exp ((4 / 5 : ℝ) * z.ofLp 0))
      (WithLp.toLp 2 ![1000 * Real.exp ((4 / 5 : ℝ) * w.ofLp 0)]) w := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := (4 / 5 : ℝ) • EuclideanSpace.proj 0
  have hf : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1250 * Real.exp ((4 / 5 : ℝ) * z.ofLp 0))
      ((1250 : ℝ) • (Real.exp (p w) • p)) w := by
    simpa [p] using ((p.hasFDerivAt (x := w)).exp).const_mul (1250 : ℝ)
  rw [hasFDerivAt_iff_hasGradientAt] at hf; convert hf using 1
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext h; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, p]; ring

private theorem norm_fin1_eq_abs (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v.ofLp 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- **Erratum 1 (`Main_Results.tex:406` vs. `Appendix.tex:453, 462`):** the literal `1 / L₀`
radius in Assumption 6 does not imply Lemma 4's quadratic bound over `‖w₁ - w₂‖ ≤ 1 / L₁`. -/
theorem erratum_literal_L0_radius_refutes_lemma4 :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ 1250 * Real.exp ((4 / 5 : ℝ) * w.ofLp 0)
    let L₀ : ℝ := 10
    let L₁ : ℝ := 1
    let w₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let w₂ : EuclideanSpace ℝ (Fin 1) := 0
    IsL0L1SmoothLiteralRadius L₀ L₁ f ∧ ‖w₁ - w₂‖ ≤ 1 / L₁ ∧
      ¬ (f w₁ ≤ f w₂ + ⟪gradient f w₂, w₁ - w₂⟫ +
          ((L₀ + L₁ * ‖gradient f w₂‖) / 2) * ‖w₁ - w₂‖ ^ 2) := by
  intro f L₀ L₁ w₁ w₂
  have hgrad : ∀ w, gradient f w = WithLp.toLp 2 ![1000 * Real.exp ((4 / 5 : ℝ) * w.ofLp 0)] :=
    fun w ↦ (hasGradientAt_erratumExpObj w).gradient
  refine ⟨⟨by norm_num, by norm_num, fun w ↦ (hasGradientAt_erratumExpObj w).differentiableAt,
      fun u v huv ↦ ?_⟩, by rw [norm_fin1_eq_abs]; simp [w₁, w₂, L₁], ?_⟩
  · have hnorm_uv : ‖u - v‖ = |u.ofLp 0 - v.ofLp 0| := by simpa using norm_fin1_eq_abs (u - v)
    have hgrad_u : ‖gradient f u‖ = 1000 * Real.exp ((4 / 5 : ℝ) * u.ofLp 0) := by
      rw [hgrad u, norm_fin1_eq_abs]; simp [abs_of_nonneg (Real.exp_nonneg _)]
    have hsub : 1000 * Real.exp ((4 / 5 : ℝ) * u.ofLp 0) -
        1000 * Real.exp ((4 / 5 : ℝ) * v.ofLp 0) =
        1000 * Real.exp ((4 / 5 : ℝ) * u.ofLp 0) *
          (1 - Real.exp ((4 / 5 : ℝ) * (v.ofLp 0 - u.ofLp 0))) := by
      rw [mul_sub, mul_one, mul_assoc, ← Real.exp_add]; ring_nf
    have hgrad_diff : ‖gradient f u - gradient f v‖ =
        ‖gradient f u‖ * |Real.exp ((4 / 5 : ℝ) * (v.ofLp 0 - u.ofLp 0)) - 1| := by
      rw [hgrad_u, hgrad u, hgrad v, norm_fin1_eq_abs]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero]
      rw [hsub, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (Real.exp_nonneg _),
        abs_sub_comm]
    have hu : |(4 / 5 : ℝ) * (v.ofLp 0 - u.ofLp 0)| ≤ 2 / 25 := by
      rw [abs_mul, abs_of_nonneg (by norm_num), abs_sub_comm, ← hnorm_uv]; linarith
    have hmul := mul_le_mul_of_nonneg_left (abs_exp_sub_one_le hu) (norm_nonneg (gradient f u))
    rw [← hgrad_diff, abs_mul, abs_of_nonneg (by norm_num), abs_sub_comm, ← hnorm_uv] at hmul
    have hmul' : ‖gradient f u - gradient f v‖ ≤ ‖gradient f u‖ * ‖u - v‖ := by linarith
    nlinarith [norm_nonneg (u - v)]
  · have hexp_lb : (827 / 375 : ℝ) ≤ Real.exp (4 / 5) := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs; exact hs
    have hgt : (2755 : ℝ) < f w₁ := by simp only [f, w₁]; norm_num; linarith
    have hrhs : f w₂ + ⟪gradient f w₂, w₁ - w₂⟫ +
        ((L₀ + L₁ * ‖gradient f w₂‖) / 2) * ‖w₁ - w₂‖ ^ 2 = 2755 := by
      rw [hgrad w₂, norm_fin1_eq_abs, norm_fin1_eq_abs]
      simp [f, w₁, w₂, L₀, L₁, PiLp.inner_apply]; norm_num
    linarith

/-! ## Erratum 2: Example 1 Second Moment and Inverted Ratio (`Main_Results.tex:345`) -/

/-- Normalization mass `∫ x in (-1)..1, gaussianPDFReal 0 1 x` of the standard Gaussian
truncated to `[-1, 1]`. -/
noncomputable def truncatedGaussianMass : ℝ := ∫ x in (-1 : ℝ)..1, gaussianPDFReal 0 1 x

theorem truncatedGaussianMass_def :
    truncatedGaussianMass = ∫ x in (-1 : ℝ)..1, gaussianPDFReal 0 1 x := by rfl

/-- Probability density on `ℝ` of the standard Gaussian truncated to `[-1, 1]`. -/
noncomputable def truncatedGaussianDensity (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (-1 : ℝ) 1 then gaussianPDFReal 0 1 x / truncatedGaussianMass else 0

theorem truncatedGaussianDensity_def (x : ℝ) :
    truncatedGaussianDensity x =
      if x ∈ Set.Icc (-1 : ℝ) 1 then gaussianPDFReal 0 1 x / truncatedGaussianMass else 0 := by
  rfl

/-- One-dimensional standard Gaussian probability measure truncated to `[-1, 1]`. -/
noncomputable def truncatedGaussian1D : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (truncatedGaussianDensity x))

theorem truncatedGaussian1D_def :
    truncatedGaussian1D =
      volume.withDensity (fun x ↦ ENNReal.ofReal (truncatedGaussianDensity x)) := by rfl

/-- Product probability measure on `EuclideanSpace ℝ (Fin d)` whose coordinates are i.i.d.
truncated standard Gaussian on `[-1, 1]` (`Main_Results.tex:345`). -/
noncomputable def truncatedGaussianProd (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi (fun _ : Fin d ↦ truncatedGaussian1D)).map (WithLp.toLp 2)

theorem truncatedGaussianProd_def (d : ℕ) :
    truncatedGaussianProd d =
      (Measure.pi (fun _ : Fin d ↦ truncatedGaussian1D)).map (WithLp.toLp 2) := by rfl

/-- Second moment `c := ∫ x in (-1)..1, x ^ 2 * truncatedGaussianDensity x`. -/
noncomputable def truncatedGaussianSecondMoment : ℝ :=
  ∫ x in (-1 : ℝ)..1, x ^ 2 * truncatedGaussianDensity x

theorem truncatedGaussianSecondMoment_def :
    truncatedGaussianSecondMoment =
      ∫ x in (-1 : ℝ)..1, x ^ 2 * truncatedGaussianDensity x := by rfl

private theorem continuous_gaussianPDFReal01 : Continuous (gaussianPDFReal 0 1) := by
  rw [gaussianPDFReal_def]; fun_prop

private theorem truncatedGaussianMass_pos : 0 < truncatedGaussianMass := by
  rw [truncatedGaussianMass_def]
  exact intervalIntegral.integral_pos (by norm_num) continuous_gaussianPDFReal01.continuousOn
    (fun x _ ↦ gaussianPDFReal_nonneg 0 1 x)
    ⟨0, by norm_num, gaussianPDFReal_pos 0 1 0 one_ne_zero⟩

private theorem truncatedGaussianDensity_nonneg (x : ℝ) : 0 ≤ truncatedGaussianDensity x := by
  rw [truncatedGaussianDensity_def]; split_ifs
  · exact div_nonneg (gaussianPDFReal_nonneg 0 1 x) truncatedGaussianMass_pos.le
  · exact le_rfl

private theorem integral_truncatedGaussian1D_eq (φ : ℝ → ℝ) :
    ∫ x, φ x ∂truncatedGaussian1D =
      ∫ x in (-1 : ℝ)..1, (gaussianPDFReal 0 1 x / truncatedGaussianMass) * φ x := by
  have hmeas : Measurable truncatedGaussianDensity := by
    rw [show truncatedGaussianDensity = fun x ↦
        if x ∈ Set.Icc (-1 : ℝ) 1 then gaussianPDFReal 0 1 x / truncatedGaussianMass else 0 from
      funext truncatedGaussianDensity_def]
    exact Measurable.ite measurableSet_Icc ((measurable_gaussianPDFReal 0 1).div_const _)
      measurable_const
  rw [truncatedGaussian1D_def, integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun x ↦ (ENNReal.ofReal (truncatedGaussianDensity x)).toReal • φ x) =
      Set.indicator (Set.Icc (-1 : ℝ) 1)
        (fun x ↦ (gaussianPDFReal 0 1 x / truncatedGaussianMass) * φ x) from by
      ext x; rw [ENNReal.toReal_ofReal (truncatedGaussianDensity_nonneg x), smul_eq_mul,
        truncatedGaussianDensity_def, Set.indicator]; split_ifs <;> simp,
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private theorem isProb_truncatedGaussian1D : IsProbabilityMeasure truncatedGaussian1D := by
  constructor
  have heq : truncatedGaussianDensity = Set.indicator (Set.Icc (-1 : ℝ) 1)
      (fun x ↦ gaussianPDFReal 0 1 x / truncatedGaussianMass) := by
    ext x; simp [truncatedGaussianDensity_def, Set.indicator]
  have hint_d : Integrable truncatedGaussianDensity volume := by
    rw [heq]; exact ((continuous_gaussianPDFReal01.div_const _).continuousOn.integrableOn_Icc)
      |>.integrable_indicator measurableSet_Icc
  have h1 : ∫ x, truncatedGaussianDensity x = 1 := by
    rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_div, ← truncatedGaussianMass_def,
      div_self truncatedGaussianMass_pos.ne']
  rw [truncatedGaussian1D_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint_d
      (Eventually.of_forall truncatedGaussianDensity_nonneg), h1, ENNReal.ofReal_one]

private theorem isProb_truncatedGaussianProd (d : ℕ) :
    IsProbabilityMeasure (truncatedGaussianProd d) := by
  have : IsProbabilityMeasure truncatedGaussian1D := isProb_truncatedGaussian1D
  rw [truncatedGaussianProd_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable).mpr inferInstance

private theorem ae_abs_le_one_truncatedGaussianProd (d : ℕ) :
    ∀ᵐ x ∂truncatedGaussianProd d, ∀ i : Fin d, |x.ofLp i| ≤ 1 := by
  have : IsProbabilityMeasure truncatedGaussian1D := isProb_truncatedGaussian1D
  have hae1 : ∀ᵐ x ∂truncatedGaussian1D, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff, truncatedGaussian1D_def]
    change (volume.withDensity fun x ↦ ENNReal.ofReal (truncatedGaussianDensity x))
      (Set.Icc (-1 : ℝ) 1)ᶜ = 0
    rw [withDensity_apply' _ (Set.Icc (-1 : ℝ) 1)ᶜ, setLIntegral_congr_fun (g := fun _ ↦ 0)
      measurableSet_Icc.compl fun x hx ↦ by
        simp [truncatedGaussianDensity_def, show x ∉ Set.Icc (-1 : ℝ) 1 from hx]]
    simp
  have hmset : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x.ofLp i| ≤ 1} := by
    rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x.ofLp i| ≤ 1} =
        ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x.ofLp i| ≤ 1} by ext x; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      (continuous_abs.comp (PiLp.continuous_apply 2 _ i)).measurable measurable_const
  rw [truncatedGaussianProd_def,
    ae_map_iff (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable hmset, ae_all_iff]
  exact fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ truncatedGaussian1D) i)
    |>.quasiMeasurePreserving.ae (hae1.mono fun _ ht ↦ abs_le.mpr ht)

private theorem integrable_of_continuous_truncatedGaussianProd {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] {φ : EuclideanSpace ℝ (Fin d) → E} (hφ : Continuous φ) :
    Integrable φ (truncatedGaussianProd d) := by
  have := isProb_truncatedGaussianProd d
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    (WithLp.toLp 2) '' Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 fun _ ↦ ℝ)
  obtain ⟨C, hC⟩ := hK.bddAbove_image hφ.norm.continuousOn
  refine (integrable_const (max C 0)).mono' hφ.aestronglyMeasurable ?_
  filter_upwards [ae_abs_le_one_truncatedGaussianProd d] with x hx
  have hxK : x ∈ K := ⟨x.ofLp, fun i _ ↦ abs_le.mp (hx i), rfl⟩
  exact le_max_of_le_left (hC ⟨x, hxK, rfl⟩)

private theorem norm_sq_le_dim_of_abs_le_one {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, |x.ofLp i| ≤ 1) : ‖x‖ ^ 2 ≤ (d : ℝ) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc ∑ i : Fin d, ‖x.ofLp i‖ ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by
          simpa [Real.norm_eq_abs] using (sq_le_one_iff_abs_le_one (x.ofLp i)).mpr (hx i)
    _ = (d : ℝ) := by simp

private theorem integral_prod_factor {d : ℕ} (h : Fin d → ℝ → ℝ) (hc : ∀ k, Continuous (h k)) :
    ∫ x : EuclideanSpace ℝ (Fin d), (∏ k : Fin d, h k (x.ofLp k)) ∂truncatedGaussianProd d =
      ∏ k : Fin d, ∫ t, h k t ∂truncatedGaussian1D := by
  have : IsProbabilityMeasure truncatedGaussian1D := isProb_truncatedGaussian1D
  rw [truncatedGaussianProd_def, integral_map (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  exact integral_fintype_prod_eq_prod h

private theorem prod_two_factors {d : ℕ} {i j : Fin d} (hij : i ≠ j) (f g : Fin d → ℝ) :
    (∏ k : Fin d, (if k = i then f k else if k = j then g k else 1)) = f i * g j := by
  have h1 : ∀ k ∈ Finset.univ.erase i,
      (if k = i then f k else if k = j then g k else 1) = if k = j then g k else 1 := fun k hk ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hk).1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left_iff.mpr fun h ↦
      absurd rfl h, Finset.prod_congr rfl h1, Finset.prod_ite_eq']
  simp [Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩]

private theorem integral_prod_single {d : ℕ} (i : Fin d) {h : ℝ → ℝ} (hc : Continuous h) :
    ∫ x : EuclideanSpace ℝ (Fin d), h (x.ofLp i) ∂truncatedGaussianProd d =
      ∫ t, h t ∂truncatedGaussian1D := by
  have : IsProbabilityMeasure truncatedGaussian1D := isProb_truncatedGaussian1D
  have hfn : ∀ k : Fin d, ∫ t, (if k = i then h t else 1) ∂truncatedGaussian1D =
      if k = i then ∫ t, h t ∂truncatedGaussian1D else 1 := fun k ↦ by split_ifs <;> simp
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ h (x.ofLp i)) =
      fun x ↦ ∏ k : Fin d, (if k = i then h (x.ofLp k) else 1) by ext x; simp,
    integral_prod_factor (fun k t ↦ if k = i then h t else 1) (fun k ↦ by split_ifs <;> fun_prop),
    Fintype.prod_congr _ _ hfn, Fintype.prod_ite_eq']

private theorem integral_prod_pair {d : ℕ} {i j : Fin d} (hij : i ≠ j) {h₁ h₂ : ℝ → ℝ}
    (hc₁ : Continuous h₁) (hc₂ : Continuous h₂) :
    ∫ x : EuclideanSpace ℝ (Fin d), h₁ (x.ofLp i) * h₂ (x.ofLp j) ∂truncatedGaussianProd d =
      (∫ t, h₁ t ∂truncatedGaussian1D) * (∫ t, h₂ t ∂truncatedGaussian1D) := by
  have : IsProbabilityMeasure truncatedGaussian1D := isProb_truncatedGaussian1D
  have hfn : ∀ k : Fin d,
      ∫ t, (if k = i then h₁ t else if k = j then h₂ t else 1) ∂truncatedGaussian1D =
      if k = i then ∫ t, h₁ t ∂truncatedGaussian1D
        else if k = j then ∫ t, h₂ t ∂truncatedGaussian1D else 1 := fun k ↦ by
    split_ifs <;> simp
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ h₁ (x.ofLp i) * h₂ (x.ofLp j)) =
      fun x ↦ ∏ k : Fin d, (if k = i then h₁ (x.ofLp k) else if k = j then h₂ (x.ofLp k) else 1)
      by ext x; exact (prod_two_factors hij (fun k ↦ h₁ (x.ofLp k)) (fun k ↦ h₂ (x.ofLp k))).symm,
    integral_prod_factor (fun k t ↦ if k = i then h₁ t else if k = j then h₂ t else 1)
      (fun k ↦ by split_ifs <;> fun_prop), Fintype.prod_congr _ _ hfn, prod_two_factors hij]

private theorem truncatedGaussian_first_moment_zero : ∫ x, x ∂truncatedGaussian1D = 0 := by
  rw [integral_truncatedGaussian1D_eq]
  have hneg := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun x ↦ (gaussianPDFReal 0 1 x / truncatedGaussianMass) * x)
  have heven : ∀ x : ℝ, gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := fun x ↦ by
    simp [gaussianPDFReal_def]
  simp only [heven, mul_neg, intervalIntegral.integral_neg, neg_neg] at hneg; linarith

private theorem truncatedGaussianSecondMoment_eq_1D :
    truncatedGaussianSecondMoment = ∫ x, x ^ 2 ∂truncatedGaussian1D := by
  rw [integral_truncatedGaussian1D_eq, truncatedGaussianSecondMoment_def]
  exact intervalIntegral.integral_congr fun x hx ↦ by
    rw [Set.uIcc_of_le (by norm_num)] at hx; simp [truncatedGaussianDensity_def, hx, mul_comm]

private theorem integral_prod_ofLp_mul {d : ℕ} (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x.ofLp i * x.ofLp j ∂truncatedGaussianProd d =
      if i = j then truncatedGaussianSecondMoment else 0 := by
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; simp_rw [← sq]
    rw [integral_prod_single i (continuous_pow 2), truncatedGaussianSecondMoment_eq_1D]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    simpa [truncatedGaussian_first_moment_zero] using
      integral_prod_pair hij continuous_id continuous_id

/-- **Erratum 2a (`Main_Results.tex:345`):** the second moment `c = ∫_{-1}^1 x² dν(x)` of the
truncated standard Gaussian on `[-1, 1]` satisfies `0 < c < 1`, so `f(w) = 𝔼[⟨w, X⟩²] = c ‖w‖²`
is strictly less than `‖w‖²` for every `w ≠ 0`. -/
theorem erratum_example1_second_moment_lt_one :
    (0 < truncatedGaussianSecondMoment ∧ truncatedGaussianSecondMoment < 1) ∧
      ∀ {d : ℕ} (w : EuclideanSpace ℝ (Fin d)),
        (∫ x, ⟪w, x⟫ ^ 2 ∂truncatedGaussianProd d) = truncatedGaussianSecondMoment * ‖w‖ ^ 2 ∧
        (w ≠ 0 → (∫ x, ⟪w, x⟫ ^ 2 ∂truncatedGaussianProd d) < ‖w‖ ^ 2) := by
  have hc_eq : truncatedGaussianSecondMoment =
      ∫ x in (-1 : ℝ)..1, (gaussianPDFReal 0 1 x / truncatedGaussianMass) * x ^ 2 := by
    rw [truncatedGaussianSecondMoment_eq_1D, integral_truncatedGaussian1D_eq]
  have hc_pos : 0 < truncatedGaussianSecondMoment := by
    rw [hc_eq]
    exact intervalIntegral.integral_pos (by norm_num)
      ((continuous_gaussianPDFReal01.div_const _).mul (continuous_pow 2)).continuousOn
      (fun x _ ↦ mul_nonneg
        (div_nonneg (gaussianPDFReal_nonneg 0 1 x) truncatedGaussianMass_pos.le)
        (sq_nonneg x)) ⟨1 / 2, by norm_num, mul_pos (div_pos
          (gaussianPDFReal_pos 0 1 _ one_ne_zero) truncatedGaussianMass_pos) (by norm_num)⟩
  have hc_lt_one : truncatedGaussianSecondMoment < 1 := by
    have h1 : ∫ x in (-1 : ℝ)..1, gaussianPDFReal 0 1 x / truncatedGaussianMass = 1 := by
      rw [intervalIntegral.integral_div, ← truncatedGaussianMass_def,
        div_self truncatedGaussianMass_pos.ne']
    rw [hc_eq]; refine lt_of_lt_of_eq ?_ h1
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
      ((continuous_gaussianPDFReal01.div_const _).mul (continuous_pow 2)).continuousOn
      (continuous_gaussianPDFReal01.div_const _).continuousOn
      (fun x hx ↦ mul_le_of_le_one_right
        (div_nonneg (gaussianPDFReal_nonneg 0 1 x) truncatedGaussianMass_pos.le)
        ((sq_le_one_iff_abs_le_one x).mpr (abs_le.mpr ⟨hx.1.le, hx.2⟩)))
      ⟨0, by norm_num, by
        simpa using div_pos (gaussianPDFReal_pos 0 1 0 one_ne_zero) truncatedGaussianMass_pos⟩
  refine ⟨⟨hc_pos, hc_lt_one⟩, fun {d} w ↦ ?_⟩
  have hexpand : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪w, x⟫ ^ 2) =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d, (w.ofLp i * w.ofLp j) * (x.ofLp i * x.ofLp j) := by
    ext x; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∀ i j : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (w.ofLp i * w.ofLp j) * (x.ofLp i * x.ofLp j)) (truncatedGaussianProd d) := fun _ _ ↦
    integrable_of_continuous_truncatedGaussianProd (by fun_prop)
  have hf_eq : ∫ x, ⟪w, x⟫ ^ 2 ∂truncatedGaussianProd d =
      truncatedGaussianSecondMoment * ‖w‖ ^ 2 := by
    rw [hexpand, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    simp_rw [integral_finsetSum _ fun j _ ↦ hint _ j, integral_const_mul, integral_prod_ofLp_mul]
    have hnorm : ‖w‖ ^ 2 = ∑ i : Fin d, (w.ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [sq, mul_comm]
  exact ⟨hf_eq, fun hw ↦ by rw [hf_eq]; nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hw)]⟩

private theorem hasGradientAt_example1 {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ∫ x, ⟪z, x⟫ ^ 2 ∂truncatedGaussianProd d)
      ((2 * truncatedGaussianSecondMoment) • w) w := by
  rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ ∫ x, ⟪z, x⟫ ^ 2 ∂truncatedGaussianProd d) =
      fun z ↦ truncatedGaussianSecondMoment * ‖z‖ ^ 2 from
    funext fun z ↦ (erratum_example1_second_moment_lt_one.2 z).1]
  have hd := ((hasStrictFDerivAt_norm_sq w).hasFDerivAt).const_mul truncatedGaussianSecondMoment
  rw [hasFDerivAt_iff_hasGradientAt] at hd; convert hd using 1
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext h; simp [InnerProductSpace.toDual_apply_apply]; ring

private theorem condExp_infinitePi_eval {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hg_cont : ∀ s, Continuous (g s))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (t : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → E) (hψc : Continuous ψ) (hψint : Integrable ψ μ) :
    let P : Measure (ℕ → EuclideanSpace ℝ (Fin d)) := Measure.infinitePi fun _ ↦ μ
    let gSeq : ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun s ω ↦ g s (ω s)
    Integrable (fun ω ↦ ψ (ω t)) P ∧
      P[fun ω ↦ ψ (ω t) | gradFiltration gSeq t] =ᵐ[P] fun _ ↦ ∫ x, ψ x ∂μ := by
  intro P gSeq
  have hmap : P.map (fun ω ↦ ω t) = μ := Measure.infinitePi_map_eval (fun _ ↦ μ) t
  have hIntP : Integrable (fun ω ↦ ψ (ω t)) P :=
    (integrable_map_measure hψc.aestronglyMeasurable
      (measurable_pi_apply t).aemeasurable).mp (by rwa [hmap])
  have hIntEq : ∫ ω, ψ (ω t) ∂P = ∫ x, ψ x ∂μ := by
    rw [← integral_map (measurable_pi_apply t).aemeasurable hψc.aestronglyMeasurable, hmap]
  have hle_fil : gradFiltration gSeq t ≤
      ⨆ s ∈ ({s : ℕ | s ≠ t} : Set ℕ),
        MeasurableSpace.comap (fun ω : ℕ → EuclideanSpace ℝ (Fin d) ↦ ω s) inferInstance := by
    rw [gradFiltration_def]; refine inf_le_left.trans (iSup₂_le fun s hs ↦ ?_)
    exact (((hg_cont s).measurable.comp
      (comap_measurable fun ω : ℕ → EuclideanSpace ℝ (Fin d) ↦ ω s)).comap_le).trans
      (le_iSup₂_of_le s (Finset.mem_Ico.mp hs).2.ne le_rfl)
  have hIndep : Indep (MeasurableSpace.comap (fun ω ↦ ω t) inferInstance)
      (gradFiltration gSeq t) P := by
    have hind : Indep (⨆ s ∈ ({t} : Set ℕ),
        MeasurableSpace.comap (fun ω : ℕ → EuclideanSpace ℝ (Fin d) ↦ ω s) inferInstance)
        (⨆ s ∈ ({s : ℕ | s ≠ t} : Set ℕ),
        MeasurableSpace.comap (fun ω : ℕ → EuclideanSpace ℝ (Fin d) ↦ ω s) inferInstance) P :=
      indep_iSup_of_disjoint (fun s ↦ (measurable_pi_apply s).comap_le)
        (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ x ↦ x) (fun _ ↦ measurable_id))
        (Set.disjoint_singleton_left.mpr fun (h : t ≠ t) ↦ h rfl)
    rw [iSup_singleton] at hind; exact indep_of_indep_of_le_right hind hle_fil
  refine ⟨hIntP, (condExp_indep_eq (measurable_pi_apply t).comap_le (Filtration.le _ t)
    (hψc.measurable.comp
      (comap_measurable fun ω : ℕ → EuclideanSpace ℝ (Fin d) ↦ ω t)).stronglyMeasurable
    hIndep).trans ?_⟩
  filter_upwards with _; simp only [Function.comp_apply, hIntEq]

/-- **Erratum 2b (`Main_Results.tex:345`):** for `d ≥ 2` and `w(M) = (1, M, 0, …)` under
`μ = truncatedGaussianProd d`, `|∂₁ f(w(M))|² / 𝔼[g(w(M))₁²] → 0` as `M → ∞` (not `∞`), its
reciprocal tends to `+∞`, Assumption 2 holds with `D₀ = 0`, and Assumption 3 fails. -/
theorem erratum_example1_ratio_tends_to_zero {d : ℕ} (hd : 2 ≤ d) :
    let μ := truncatedGaussianProd d
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ ∫ x, ⟪w, x⟫ ^ 2 ∂μ
    let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun w x ↦ (2 * ⟪w, x⟫) • x
    let wM : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun M ↦ EuclideanSpace.single i₀ 1 + EuclideanSpace.single i₁ M
    Tendsto (fun M : ℝ ↦ (partialDeriv f i₀ (wM M)) ^ 2 /
        ∫ x, ((g (wM M) x).ofLp i₀) ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun M : ℝ ↦ (∫ x, ((g (wM M) x).ofLp i₀) ^ 2 ∂μ) /
        (partialDeriv f i₀ (wM M)) ^ 2) atTop atTop ∧
      (∃ Ω : Type, ∃ mΩ : MeasurableSpace Ω, ∃ P : Measure Ω,
        IsProbabilityMeasure P ∧
        ∃ (wSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (gSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d)),
          IsUnbiasedStochasticGrad P f wSeq gSeq ∧
          IsAffineNoiseVariance P 0 ((d : ℝ) / truncatedGaussianSecondMoment) f wSeq gSeq ∧
          ¬ ∃ D₀ D₁, IsCoordAffineNoiseVariance P D₀ D₁ f wSeq gSeq) := by
  intro μ i₀ i₁ f g wM
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hc_pos : 0 < truncatedGaussianSecondMoment := erratum_example1_second_moment_lt_one.1.1
  have hm₄_pos : 0 < ∫ t, t ^ 4 ∂truncatedGaussian1D := by
    rw [integral_truncatedGaussian1D_eq]
    exact intervalIntegral.integral_pos (by norm_num)
      ((continuous_gaussianPDFReal01.div_const _).mul (continuous_pow 4)).continuousOn
      (fun x _ ↦ mul_nonneg
        (div_nonneg (gaussianPDFReal_nonneg 0 1 x) truncatedGaussianMass_pos.le)
        (by positivity)) ⟨1 / 2, by norm_num, mul_pos (div_pos
          (gaussianPDFReal_pos 0 1 _ one_ne_zero) truncatedGaussianMass_pos) (by norm_num)⟩
  have hgrad : ∀ w, gradient f w = (2 * truncatedGaussianSecondMoment) • w :=
    fun w ↦ (hasGradientAt_example1 w).gradient
  have hpart : ∀ M, partialDeriv f i₀ (wM M) = 2 * truncatedGaussianSecondMoment := fun M ↦ by
    rw [partialDeriv_def, hgrad (wM M)]; simp [wM, i₀, i₁, hi₀₁]
  have hinner_wM : ∀ M (x : EuclideanSpace ℝ (Fin d)), ⟪wM M, x⟫ = x.ofLp i₀ + M * x.ofLp i₁ :=
    fun M x ↦ by simp [wM, inner_add_left, EuclideanSpace.inner_single_left]
  have hexp_g0 : ∀ M, ∫ x, ((g (wM M) x).ofLp i₀) ^ 2 ∂μ =
      4 * (∫ t, t ^ 4 ∂truncatedGaussian1D) + 4 * truncatedGaussianSecondMoment ^ 2 * M ^ 2 := by
    intro M
    have h12 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        4 * x.ofLp i₀ ^ 4 + (8 * M) * (x.ofLp i₀ ^ 3 * x.ofLp i₁)) μ :=
      integrable_of_continuous_truncatedGaussianProd (by fun_prop)
    have hcoord : (fun x : EuclideanSpace ℝ (Fin d) ↦ ((g (wM M) x).ofLp i₀) ^ 2) =
        fun x ↦ (4 * x.ofLp i₀ ^ 4 + (8 * M) * (x.ofLp i₀ ^ 3 * x.ofLp i₁)) +
          (4 * M ^ 2) * (x.ofLp i₀ ^ 2 * x.ofLp i₁ ^ 2) := by
      ext x; simp only [g, PiLp.smul_apply, smul_eq_mul, hinner_wM]; ring
    have hm31 : ∫ x, x.ofLp i₀ ^ 3 * x.ofLp i₁ ∂μ = 0 := by
      simpa [μ, truncatedGaussian_first_moment_zero] using
        integral_prod_pair hi₀₁ (continuous_pow 3) continuous_id
    have hm22 : ∫ x, x.ofLp i₀ ^ 2 * x.ofLp i₁ ^ 2 ∂μ = truncatedGaussianSecondMoment ^ 2 := by
      rw [show μ = truncatedGaussianProd d from rfl,
        integral_prod_pair hi₀₁ (continuous_pow 2) (continuous_pow 2),
        ← truncatedGaussianSecondMoment_eq_1D, sq]
    rw [hcoord, integral_add h12 (integrable_of_continuous_truncatedGaussianProd (by fun_prop)),
      integral_add (integrable_of_continuous_truncatedGaussianProd (by fun_prop))
        (integrable_of_continuous_truncatedGaussianProd (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_prod_single i₀ (continuous_pow 4), hm31, hm22]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have hbound : ∀ᶠ M : ℝ in atTop,
        0 ≤ (partialDeriv f i₀ (wM M)) ^ 2 / ∫ x, ((g (wM M) x).ofLp i₀) ^ 2 ∂μ ∧
        (partialDeriv f i₀ (wM M)) ^ 2 / ∫ x, ((g (wM M) x).ofLp i₀) ^ 2 ∂μ ≤ (M ^ 2)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      rw [hpart M, hexp_g0 M]
      have hden_pos : 0 < 4 * (∫ t, t ^ 4 ∂truncatedGaussian1D) +
          4 * truncatedGaussianSecondMoment ^ 2 * M ^ 2 := by positivity
      refine ⟨div_nonneg (sq_nonneg _) hden_pos.le, ?_⟩
      rw [div_le_iff₀ hden_pos, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hM)]
      nlinarith [hm₄_pos, sq_nonneg truncatedGaussianSecondMoment]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num)))
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  · have heq : (fun M : ℝ ↦ (∫ x, ((g (wM M) x).ofLp i₀) ^ 2 ∂μ) /
        (partialDeriv f i₀ (wM M)) ^ 2) = fun M : ℝ ↦
        (∫ t, t ^ 4 ∂truncatedGaussian1D) / truncatedGaussianSecondMoment ^ 2 + M ^ 2 := by
      ext M; rw [hpart M, hexp_g0 M]; field_simp [hc_pos.ne']; norm_num
    rw [heq]; exact tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num))
  · have : IsProbabilityMeasure μ := isProb_truncatedGaussianProd d
    let Ω := ℕ → EuclideanSpace ℝ (Fin d)
    let P : Measure Ω := Measure.infinitePi fun _ ↦ μ
    let wSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t _ ↦ wM (t : ℝ)
    let gSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ g (wM (t : ℝ)) (ω t)
    have hg_cont : ∀ w : EuclideanSpace ℝ (Fin d), Continuous (g w) := fun w ↦ by
      change Continuous (fun x ↦ (2 * ⟪w, x⟫) • x); fun_prop
    have hg_exp : ∀ w : EuclideanSpace ℝ (Fin d), ∫ x, g w x ∂μ = gradient f w := fun w ↦ by
      ext k
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm
        (integrable_of_continuous_truncatedGaussianProd (hg_cont w))
      simp only [PiLp.proj_apply] at hproj; rw [← hproj, hgrad w]
      have heq_k : (fun x : EuclideanSpace ℝ (Fin d) ↦ (g w x).ofLp k) =
          fun x ↦ ∑ j : Fin d, (2 * w.ofLp j) * (x.ofLp j * x.ofLp k) := by
        ext x; simp only [g, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq_k, integral_finsetSum _ fun j _ ↦
        integrable_of_continuous_truncatedGaussianProd (by fun_prop)]
      dsimp only [μ]; simp_rw [integral_const_mul, integral_prod_ofLp_mul]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
        (fun hk ↦ absurd (Finset.mem_univ k) hk), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      simp only [PiLp.smul_apply, smul_eq_mul]; ring
    refine ⟨Ω, inferInstance, P, inferInstance, wSeq, gSeq, ?_, ?_, ?_⟩
    · rw [isUnbiasedStochasticGrad_iff]; intro t _
      obtain ⟨hIntP, hCE⟩ := condExp_infinitePi_eval μ (fun s ↦ g (wM (s : ℝ)))
        (fun s ↦ hg_cont _) t (g (wM (t : ℝ))) (hg_cont _)
        (integrable_of_continuous_truncatedGaussianProd (hg_cont _))
      exact ⟨(hg_cont _).measurable.comp (measurable_pi_apply t), hIntP,
        hCE.mono fun ω hω ↦ by simpa [wSeq, hg_exp] using hω⟩
    · rw [isAffineNoiseVariance_iff]
      refine ⟨le_rfl, div_pos (by exact_mod_cast (by omega : 0 < d)) hc_pos, fun t _ ↦ ?_⟩
      have hsq_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖g (wM (t : ℝ)) x‖ ^ 2) :=
        ((hg_cont _).norm).pow 2
      obtain ⟨hIntP, hCE⟩ := condExp_infinitePi_eval μ (fun s ↦ g (wM (s : ℝ)))
        (fun s ↦ hg_cont _) t (fun x ↦ ‖g (wM (t : ℝ)) x‖ ^ 2) hsq_cont
        (integrable_of_continuous_truncatedGaussianProd hsq_cont)
      have h_ae : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖g (wM (t : ℝ)) x‖ ^ 2) ≤ᵐ[μ]
          fun x ↦ (4 * (d : ℝ)) * ⟪wM (t : ℝ), x⟫ ^ 2 :=
        (ae_abs_le_one_truncatedGaussianProd d).mono fun x hx ↦ by
          have hnx := norm_sq_le_dim_of_abs_le_one hx
          simp only [g, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          nlinarith [sq_nonneg ⟪wM (t : ℝ), x⟫]
      have h_int_le : ∫ x, ‖g (wM (t : ℝ)) x‖ ^ 2 ∂μ ≤
          ((d : ℝ) / truncatedGaussianSecondMoment) * ‖gradient f (wSeq t default)‖ ^ 2 := by
        calc ∫ x, ‖g (wM (t : ℝ)) x‖ ^ 2 ∂μ
            ≤ ∫ x, (4 * (d : ℝ)) * ⟪wM (t : ℝ), x⟫ ^ 2 ∂μ := integral_mono_ae
                (integrable_of_continuous_truncatedGaussianProd hsq_cont)
                (integrable_of_continuous_truncatedGaussianProd (by fun_prop)) h_ae
          _ = (4 * (d : ℝ)) * (truncatedGaussianSecondMoment * ‖wM (t : ℝ)‖ ^ 2) := by
                rw [integral_const_mul, (erratum_example1_second_moment_lt_one.2 (wM (t : ℝ))).1]
          _ = ((d : ℝ) / truncatedGaussianSecondMoment) * ‖gradient f (wSeq t default)‖ ^ 2 := by
                rw [hgrad (wSeq t default), show wSeq t default = wM (t : ℝ) from rfl, norm_smul,
                  Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
                field_simp [hc_pos.ne']; ring
      exact ⟨hIntP, hCE.mono fun ω hω ↦ by simpa [wSeq, zero_add] using hω.le.trans h_int_le⟩
    · rintro ⟨D₀, D₁, hcoord⟩; rw [isCoordAffineNoiseVariance_iff] at hcoord
      obtain ⟨_, _, hcoord⟩ := hcoord
      obtain ⟨N, hN⟩ := exists_nat_gt ((D₀ + D₁ * (2 * truncatedGaussianSecondMoment) ^ 2) /
        (4 * truncatedGaussianSecondMoment ^ 2))
      let t : ℕ := max 1 N
      have ht1 : 1 ≤ t := le_max_left 1 N
      have ht_gt : (D₀ + D₁ * (2 * truncatedGaussianSecondMoment) ^ 2) /
          (4 * truncatedGaussianSecondMoment ^ 2) < (t : ℝ) :=
        lt_of_lt_of_le hN (by exact_mod_cast le_max_right 1 N)
      have ht_sq : (t : ℝ) ≤ (t : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
        nlinarith
      have hψ_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
          ((g (wM (t : ℝ)) x).ofLp i₀) ^ 2) :=
        ((PiLp.continuous_apply 2 _ i₀).comp (hg_cont _)).pow 2
      obtain ⟨_, hCE⟩ := condExp_infinitePi_eval μ (fun s ↦ g (wM (s : ℝ)))
        (fun s ↦ hg_cont _) t (fun x ↦ ((g (wM (t : ℝ)) x).ofLp i₀) ^ 2) hψ_cont
        (integrable_of_continuous_truncatedGaussianProd hψ_cont)
      obtain ⟨ω, hω1, hω2⟩ := (hCE.and (hcoord t ht1 i₀).2).exists
      dsimp only [wSeq] at hω1 hω2
      have hle : 4 * (∫ s, s ^ 4 ∂truncatedGaussian1D) +
          4 * truncatedGaussianSecondMoment ^ 2 * (t : ℝ) ^ 2 ≤
          D₀ + D₁ * (2 * truncatedGaussianSecondMoment) ^ 2 := by
        rw [← hexp_g0 (t : ℝ), ← hω1]; rwa [hpart (t : ℝ)] at hω2
      have hmul : D₀ + D₁ * (2 * truncatedGaussianSecondMoment) ^ 2 <
          4 * truncatedGaussianSecondMoment ^ 2 * (t : ℝ) := by
        rw [div_lt_iff₀ (by positivity)] at ht_gt; linarith
      nlinarith [hm₄_pos, sq_nonneg truncatedGaussianSecondMoment]

/-! ## Erratum 3: Proof of Theorem 5 Sequence Monotonicity, Sign, and Discontinuity -/

/-- Step-length sequence `a_t = η * 2^t / √((4^(t+1) - 1) / 3)` from `Appendix.tex:639–640`. -/
noncomputable def thm5Seq (η : ℝ) (t : ℕ) : ℝ :=
  η * (2 : ℝ) ^ t / Real.sqrt (((4 : ℝ) ^ (t + 1) - 1) / 3)

theorem thm5Seq_def (η : ℝ) (t : ℕ) :
    thm5Seq η t = η * (2 : ℝ) ^ t / Real.sqrt (((4 : ℝ) ^ (t + 1) - 1) / 3) := by rfl

@[simp]
theorem thm5Seq_apply (η : ℝ) (t : ℕ) :
    thm5Seq η t = η * (2 : ℝ) ^ t / Real.sqrt (((4 : ℝ) ^ (t + 1) - 1) / 3) := by rfl

/-- **Erratum 3a (`Appendix.tex:639–640`):** `a_t = η 2^t / √((4^(t+1) - 1)/3)` is strictly
decreasing (not increasing), with `a_2 < a_1` and `a_t < 9 / L₁` for `t ≥ 2` at
`η = 101 / (10 * L₁)`. -/
theorem erratum_thm5_seq_decreasing :
    (∀ {η : ℝ}, 0 < η →
      StrictAnti (thm5Seq η) ∧ thm5Seq η 1 = 2 * η / Real.sqrt 5 ∧
        thm5Seq η 2 = 4 * η / Real.sqrt 21 ∧ thm5Seq η 2 < thm5Seq η 1) ∧
    (∀ {L₁ : ℝ}, 0 < L₁ →
      let η : ℝ := 101 / (10 * L₁)
      9 * Real.sqrt 5 / (2 * L₁) < η ∧ ∀ t ≥ 2, thm5Seq η t < 9 / L₁) := by
  have hanti : ∀ {η : ℝ}, 0 < η → StrictAnti (thm5Seq η) := by
    intro η hη; refine strictAnti_nat_of_succ_lt fun t ↦ ?_
    have h4_pos (k : ℕ) : (0 : ℝ) < ((4 : ℝ) ^ (k + 1) - 1) / 3 := by
      have : (4 : ℝ) ≤ 4 ^ (k + 1) := by simpa using pow_le_pow_right₀ (by norm_num) k.succ_pos
      linarith
    have hpos_t : 0 < thm5Seq η t :=
      div_pos (mul_pos hη (by positivity)) (Real.sqrt_pos.mpr (h4_pos t))
    have hpos_s : 0 < thm5Seq η (t + 1) :=
      div_pos (mul_pos hη (by positivity)) (Real.sqrt_pos.mpr (h4_pos (t + 1)))
    have hsq : (thm5Seq η (t + 1)) ^ 2 < (thm5Seq η t) ^ 2 := by
      simp only [thm5Seq_apply, div_pow, mul_pow, Real.sq_sqrt (h4_pos _).le]
      rw [div_lt_div_iff₀ (h4_pos (t + 1)) (h4_pos t)]
      have h4_eq : ((4 : ℝ) ^ (t + 1)) = ((2 : ℝ) ^ t) ^ 2 * 4 := by
        rw [pow_succ, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 t, pow_mul]
      rw [show ((2 : ℝ) ^ (t + 1)) ^ 2 = 4 * ((2 : ℝ) ^ t) ^ 2 by rw [pow_succ]; ring,
        show (4 : ℝ) ^ (t + 1 + 1) = ((2 : ℝ) ^ t) ^ 2 * 16 by rw [pow_succ, h4_eq]; ring, h4_eq]
      have h2t : (1 : ℝ) ≤ ((2 : ℝ) ^ t) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      nlinarith [sq_pos_of_pos hη]
    nlinarith
  refine ⟨fun {η} hη ↦ ⟨hanti hη, ?_, ?_, hanti hη (by norm_num)⟩, fun {L₁} hL₁ ↦ ?_⟩
  · rw [thm5Seq_apply, show (((4 : ℝ) ^ (1 + 1) - 1) / 3) = 5 by norm_num]; norm_num; ring
  · rw [thm5Seq_apply, show (((4 : ℝ) ^ (2 + 1) - 1) / 3) = 21 by norm_num]; norm_num; ring
  · intro η; have hη_pos : 0 < η := by dsimp [η]; positivity
    have hη_gt : 9 * Real.sqrt 5 / (2 * L₁) < η := by
      have hlt : 9 * Real.sqrt 5 / 2 < (101 / 10 : ℝ) := by
        nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      calc 9 * Real.sqrt 5 / (2 * L₁) = (9 * Real.sqrt 5 / 2) / L₁ := by ring
        _ < (101 / 10 : ℝ) / L₁ := div_lt_div_of_pos_right hlt hL₁
        _ = η := by dsimp [η]; ring
    have ha2_lt : thm5Seq η 2 < 9 / L₁ := by
      rw [thm5Seq_apply, show (((4 : ℝ) ^ (2 + 1) - 1) / 3) = 21 by norm_num,
        show η * (2 : ℝ) ^ 2 / Real.sqrt 21 = 404 / (10 * L₁ * Real.sqrt 21) by
          dsimp [η]; norm_num; ring,
        div_lt_div_iff₀ (by positivity) hL₁]
      have hlt : (404 : ℝ) < 9 * (10 * Real.sqrt 21) := by
        nlinarith [Real.sqrt_nonneg 21, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)]
      nlinarith [mul_lt_mul_of_pos_right hlt hL₁]
    exact ⟨hη_gt, fun t ht ↦ lt_of_le_of_lt ((hanti hη_pos).antitone ht) ha2_lt⟩

/-- Literal piecewise gradient formula on segment `C₁` from `Appendix.tex:647–652`. -/
noncomputable def appendixGradC1 (L₁ : ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if x < 4 / L₁ then WithLp.toLp 2 ![2, 0] + (L₁ * x) • WithLp.toLp 2 ![-1, 1]
  else if x < 8 / L₁ then WithLp.toLp 2 ![-2, 4] + (x - 4 / L₁) • WithLp.toLp 2 ![-1, 0]
  else WithLp.toLp 2 ![0, 4]

theorem appendixGradC1_def (L₁ : ℝ) (x : ℝ) :
    appendixGradC1 L₁ x =
      if x < 4 / L₁ then WithLp.toLp 2 ![2, 0] + (L₁ * x) • WithLp.toLp 2 ![-1, 1]
      else if x < 8 / L₁ then WithLp.toLp 2 ![-2, 4] + (x - 4 / L₁) • WithLp.toLp 2 ![-1, 0]
      else WithLp.toLp 2 ![0, 4] := by rfl

/-- **Erratum 3b (`Appendix.tex:647–652`):** the literal piecewise gradient on `C₁` has
`∇f(0, 0) = (2, 0)` (moving `w₂` to `(-a₁, 0) ∉ C₁`) and jumps at `x = 8 / L₁`. -/
theorem erratum_thm5_appendix_grad_wrong_direction_and_discontinuous {L₁ η : ℝ}
    (hL₁ : 0 < L₁) (hη : 0 < η) :
    appendixGradC1 L₁ 0 = WithLp.toLp 2 ![2, 0] ∧
      (∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, gradient f 0 = appendixGradC1 L₁ 0 →
        detAdaGradNormIter f η 0 1 2 = WithLp.toLp 2 ![-(thm5Seq η 1), 0] ∧
        (detAdaGradNormIter f η 0 1 2).ofLp 0 < 0) ∧
      appendixGradC1 L₁ (8 / L₁) = WithLp.toLp 2 ![0, 4] ∧
      Tendsto (appendixGradC1 L₁) (𝓝[<] (8 / L₁))
        (𝓝 (WithLp.toLp 2 ![-2 - 4 / L₁, 4])) ∧
      WithLp.toLp 2 ![-2 - 4 / L₁, 4] ≠ appendixGradC1 L₁ (8 / L₁) ∧
      ¬ ContinuousAt (appendixGradC1 L₁) (8 / L₁) := by
  have h4lt8 : 4 / L₁ < 8 / L₁ := div_lt_div_of_pos_right (by norm_num) hL₁
  have hg0 : appendixGradC1 L₁ 0 = WithLp.toLp 2 ![2, 0] := by
    simp [appendixGradC1_def, show (0 : ℝ) < 4 / L₁ by positivity]
  have hg8 : appendixGradC1 L₁ (8 / L₁) = WithLp.toLp 2 ![0, 4] := by
    rw [appendixGradC1_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr h4lt8.le),
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]
  have hlim : Tendsto (appendixGradC1 L₁) (𝓝[<] (8 / L₁))
      (𝓝 (WithLp.toLp 2 ![-2 - 4 / L₁, 4])) := by
    have hev : ∀ᶠ x in 𝓝[<] (8 / L₁),
        appendixGradC1 L₁ x = WithLp.toLp 2 ![-2, 4] + (x - 4 / L₁) • WithLp.toLp 2 ![-1, 0] := by
      filter_upwards [Ioo_mem_nhdsLT h4lt8] with x hx
      rw [appendixGradC1_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.1.le),
        ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h]
    have hval : WithLp.toLp 2 ![-2, 4] + (8 / L₁ - 4 / L₁) • WithLp.toLp 2 ![-1, 0] =
        WithLp.toLp 2 ![-2 - 4 / L₁, 4] := by
      ext i; fin_cases i
      · simp; ring
      · simp
    rw [← hval] at *
    exact ((Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds).congr'
      (hev.mono fun _ h ↦ h.symm)
  have hne : WithLp.toLp 2 ![-2 - 4 / L₁, 4] ≠ appendixGradC1 L₁ (8 / L₁) := by
    rw [hg8]; intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp only [Matrix.cons_val_zero] at h0; linarith [show (0 : ℝ) < 4 / L₁ by positivity]
  refine ⟨hg0, fun f hf0 ↦ ?_, hg8, hlim, hne,
    fun hc ↦ hne (tendsto_nhds_unique hlim (hc.tendsto.mono_left nhdsWithin_le_nhds))⟩
  have hstep : detAdaGradNormIter f η 0 1 2 = WithLp.toLp 2 ![-(thm5Seq η 1), 0] := by
    rw [detAdaGradNormIter_succ_of_pos _ _ _ _ (by norm_num : 1 ≤ 1), detAdaGradNormIter_one,
      detAdaGradNormCond_succ, detAdaGradNormCond_zero, detAdaGradNormIter_one, hf0, hg0]
    have hnorm : ‖(WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      norm_num [Fin.sum_univ_two]
    rw [hnorm]; ext i; fin_cases i
    · simp only [zero_sub, thm5Seq_apply]; norm_num; ring
    · simp
  refine ⟨hstep, ?_⟩
  rw [hstep]; simp only [Matrix.cons_val_zero, neg_lt_zero, thm5Seq_apply]
  exact div_pos (mul_pos hη (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))

end Papers.arxiv_2305_18471
