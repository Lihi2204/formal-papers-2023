module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Bruno Volzone, "On Gilles
   Pisier’s approach to Gaussian concentration, isoperimetry, and Poincaré-type inequalities",
   arXiv:2311.03506, https://arxiv.org/abs/2311.03506, DOI: https://doi.org/10.1214/24-ejp1104.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03506.IsoperimetryAndDeviations

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Equivalence of `L¹` Poincaré and Outer Isoperimetric Inequalities (Lemmas 8.2–8.3)

This module completes the equivalence in Lemmas 8.2 and 8.3 of Bobkov and Volzone
(`arXiv:2311.03506`, Section 8):

* `isoperimetric_of_poincare`, `poincare_lintegral_of_isoperimetric`, `poincare_of_isoperimetric`,
  `isoperimetric_iff_poincare_lintegral`, and `isoperimetric_iff_poincare`
  (**Lemma 8.2**): full two-way equivalence `(a) ↔ (b)`
  between the `L¹` Poincaré-type inequality `∬ |f(x) - f(y)| dμ(x, y) ≤ ∫ ‖∇f‖ dν` and the outer
  isoperimetric bound `2 μ(A × Aᶜ) ≤ ν⁺(A)` for closed sets `A ⊂ ℝⁿ`;
* `isoperimetric_product_of_poincare`, `poincare_product_lintegral_of_isoperimetric`,
  `poincare_product_of_isoperimetric`, `isoperimetric_product_iff_poincare_lintegral`, and
  `isoperimetric_product_iff_poincare` (**Lemma 8.3**,
  Eqs. `\eqref{Poincaremunuproductmeas}`–`\eqref{isoperimetricmunuproductmeas}`): full two-way
  product-measure equivalence between `h ∬ |f(x) - f(y)| dν(x) dν(y) ≤ ∫ ‖∇f‖ dν` and
  `2 h ν(A) (1 - ν(A)) ≤ ν⁺(A)`.

## Main declarations

* `Papers.arxiv_2311_03506.isoperimetric_of_poincare`
* `Papers.arxiv_2311_03506.poincare_lintegral_of_isoperimetric`
* `Papers.arxiv_2311_03506.poincare_of_isoperimetric`
* `Papers.arxiv_2311_03506.isoperimetric_iff_poincare_lintegral`
* `Papers.arxiv_2311_03506.isoperimetric_iff_poincare`
* `Papers.arxiv_2311_03506.isoperimetric_product_of_poincare`
* `Papers.arxiv_2311_03506.poincare_product_lintegral_of_isoperimetric`
* `Papers.arxiv_2311_03506.poincare_product_of_isoperimetric`
* `Papers.arxiv_2311_03506.isoperimetric_product_iff_poincare_lintegral`
* `Papers.arxiv_2311_03506.isoperimetric_product_iff_poincare`
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Pointwise

namespace Papers.arxiv_2311_03506

/-! ### Forward equivalence of `L¹` Poincaré and outer isoperimetry (Lemmas 8.2–8.3) -/

private noncomputable def tentFunc {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max 0 (1 - Metric.infDist x A / ε)

private lemma tentFunc_bounds {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ tentFunc A ε x ∧ tentFunc A ε x ≤ 1 := by
  dsimp [tentFunc]
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  have : 0 ≤ Metric.infDist x A / ε := div_nonneg Metric.infDist_nonneg hε.le
  linarith

private lemma tentFunc_lipschitzWith {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal (1 / ε)) (tentFunc A ε) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  dsimp [tentFunc]
  rw [max_eq_left (div_nonneg zero_le_one hε.le), Real.dist_eq]
  have hmax : |max (0 : ℝ) (1 - Metric.infDist x A / ε) -
      max (0 : ℝ) (1 - Metric.infDist y A / ε)| ≤
      |(1 - Metric.infDist x A / ε) - (1 - Metric.infDist y A / ε)| := by
    have h := (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul
      (1 - Metric.infDist x A / ε) (1 - Metric.infDist y A / ε)
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
  refine hmax.trans ?_
  have hsub : |(1 - Metric.infDist x A / ε) - (1 - Metric.infDist y A / ε)| =
      |Metric.infDist y A - Metric.infDist x A| / ε := by
    rw [show (1 - Metric.infDist x A / ε) - (1 - Metric.infDist y A / ε) =
      (Metric.infDist y A - Metric.infDist x A) / ε by ring, abs_div, abs_of_pos hε]
  rw [hsub, div_eq_inv_mul, one_div]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε.le)
  rw [abs_le]
  constructor
  · have h1 := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := A)
    linarith
  · have h2 := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := A)
    rw [dist_comm y x] at h2
    linarith

private lemma tentFunc_line_deriv_le {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_ne : A.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (y v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1)
    (hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ tentFunc A ε (y + s • v)) 0) :
    |deriv (fun s : ℝ ↦ tentFunc A ε (y + s • v)) 0| ≤
      (Real.toNNReal (1 / ε) : ℝ) *
        (Metric.thickening ε A \ A).indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) y := by
  rw [Real.coe_toNNReal (1 / ε) (div_nonneg zero_le_one hε.le)]
  by_cases hyA : y ∈ A
  · have hy1 : tentFunc A ε y = 1 := by
      simp [tentFunc, Metric.infDist_zero_of_mem hyA]
    have hmax : IsLocalMax (fun s : ℝ ↦ tentFunc A ε (y + s • v)) 0 := by
      refine Filter.Eventually.of_forall fun s ↦ ?_
      simpa [hy1] using (tentFunc_bounds A hε (y + s • v)).2
    rw [hmax.deriv_eq_zero, abs_zero]
    exact mul_nonneg (div_nonneg zero_le_one hε.le)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  · by_cases hyT : y ∈ Metric.thickening ε A
    · have hyU : y ∈ Metric.thickening ε A \ A := ⟨hyT, hyA⟩
      rw [Set.indicator_of_mem hyU, mul_one]
      have hslopes : Tendsto (fun s : ℝ ↦ |s⁻¹ * (tentFunc A ε (y + s • v) - tentFunc A ε y)|)
          (𝓝[≠] (0 : ℝ)) (𝓝 |deriv (fun s : ℝ ↦ tentFunc A ε (y + s • v)) 0|) := by
        have ht := hdiff.hasDerivAt.tendsto_slope_zero
        simpa [slope_def_field, div_eq_inv_mul] using ht.abs
      refine le_of_tendsto' hslopes fun s ↦ ?_
      rw [abs_mul, abs_inv, ← Real.dist_eq]
      have hdist : dist (y + s • v) y = |s| := by
        rw [dist_eq_norm, show y + s • v - y = s • v by abel,
          norm_smul, Real.norm_eq_abs, hv, mul_one]
      have hlip := (tentFunc_lipschitzWith A hε).dist_le_mul (y + s • v) y
      rw [Real.coe_toNNReal (1 / ε) (div_nonneg zero_le_one hε.le), hdist] at hlip
      have hmul := mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (abs_nonneg s))
      by_cases hs0 : s = 0
      · simp [hs0, hε.le]
      · have habs_ne : |s| ≠ 0 := abs_ne_zero.mpr hs0
        rw [mul_comm (1 / ε) |s|, ← mul_assoc, inv_mul_cancel₀ habs_ne, one_mul] at hmul
        exact hmul
    · have hinf_ge : ε ≤ Metric.infDist y A := by
        rw [Metric.mem_thickening_iff, ← Metric.infDist_lt_iff hA_ne] at hyT
        exact not_lt.mp hyT
      have hy0 : tentFunc A ε y = 0 := by
        simp only [tentFunc, max_eq_left_iff]
        have : 1 ≤ Metric.infDist y A / ε := (one_le_div hε).mpr hinf_ge
        linarith
      have hmin : IsLocalMin (fun s : ℝ ↦ tentFunc A ε (y + s • v)) 0 := by
        refine Filter.Eventually.of_forall fun s ↦ ?_
        simpa [hy0] using (tentFunc_bounds A hε (y + s • v)).1
      rw [hmin.deriv_eq_zero, abs_zero]
      exact mul_nonneg (div_nonneg zero_le_one hε.le)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

private lemma tentFunc_mollify_tendsto {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦ gaussianMollify (tentFunc A ε) (1 / ((k : ℝ) + 1)) x)
      atTop (𝓝 (tentFunc A ε x)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let δseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k : ℕ, 0 < δseq k := fun k ↦ by dsimp [δseq]; positivity
  have hδ_lim : Tendsto δseq atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hint_norm : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) :=
    integrable_norm_stdGaussian n
  have hdiff_le : ∀ k : ℕ, |gaussianMollify (tentFunc A ε) (δseq k) x - tentFunc A ε x| ≤
      ((1 / ε) * (∫ z : E, ‖z‖ ∂(stdGaussian E))) * δseq k := by
    intro k
    have hint_g : Integrable (fun z : E ↦ tentFunc A ε (x + δseq k • z)) (stdGaussian E) :=
      Integrable.of_bound
        ((tentFunc_lipschitzWith A hε).continuous.measurable.comp
          (measurable_const.add (measurable_const_smul (δseq k)))).aestronglyMeasurable
        1 (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (tentFunc_bounds A hε _).1]
          exact (tentFunc_bounds A hε _).2)
    have hsub : gaussianMollify (tentFunc A ε) (δseq k) x - tentFunc A ε x =
        ∫ z : E, (tentFunc A ε (x + δseq k • z) - tentFunc A ε x) ∂(stdGaussian E) := by
      rw [gaussianMollify_def, integral_sub hint_g (integrable_const _),
        integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [hsub]
    calc
      |∫ z : E, (tentFunc A ε (x + δseq k • z) - tentFunc A ε x) ∂(stdGaussian E)|
        ≤ ∫ z : E, |tentFunc A ε (x + δseq k • z) - tentFunc A ε x| ∂(stdGaussian E) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z : E, (1 / ε) * δseq k * ‖z‖ ∂(stdGaussian E) := by
          refine integral_mono_ae (hint_g.sub (integrable_const _)).abs
            (hint_norm.const_mul _) (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          have hdist : dist (x + δseq k • z) x = δseq k * ‖z‖ := by
            rw [dist_eq_norm, show x + δseq k • z - x = δseq k • z by abel,
              norm_smul, Real.norm_of_nonneg (hδ_pos k).le]
          rw [← Real.dist_eq]
          refine ((tentFunc_lipschitzWith A hε).dist_le_mul _ _).trans ?_
          rw [Real.coe_toNNReal (1 / ε) (div_nonneg zero_le_one hε.le), hdist, one_div]
          exact (mul_assoc _ _ _).symm.le
      _ = ((1 / ε) * (∫ z : E, ‖z‖ ∂(stdGaussian E))) * δseq k := by
          rw [integral_const_mul]; ring
  rw [← tendsto_sub_nhds_zero_iff]
  change Tendsto (fun k : ℕ ↦ gaussianMollify (tentFunc A ε) (δseq k) x - tentFunc A ε x)
    atTop (𝓝 0)
  refine squeeze_zero_norm'
    (a := fun k : ℕ ↦ ((1 / ε) * (∫ z : E, ‖z‖ ∂(stdGaussian E))) * δseq k)
    (Eventually.of_forall fun k ↦ ?_) ?_
  · simpa [Real.norm_eq_abs] using hdiff_le k
  · have hlim := (tendsto_const_nhds (x := (1 / ε) * (∫ z : E, ‖z‖ ∂(stdGaussian E)))).mul hδ_lim
    simpa only [mul_zero] using hlim

private lemma tendsto_integral_norm_sub_shift {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : Integrable w volume)
    {v : ℕ → EuclideanSpace ℝ (Fin n)} (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ∫ y : EuclideanSpace ℝ (Fin n), ‖w (y - v k) - w y‖)
      atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [Metric.tendsto_atTop]
  intro η hη
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨g, hg_supp, hg_l1, hg_cont, hg_int⟩ :=
    hw.exists_hasCompactSupport_integral_sub_le hη4
  let K : Set E := Metric.closedBall (0 : E) 1 + tsupport g
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : E) 1).add hg_supp.isCompact
  have hK_meas : MeasurableSet K := hK_comp.measurableSet
  let CK : ℝ := (volume K).toReal + 1
  have hCK_pos : 0 < CK := by
    dsimp [CK]; linarith [ENNReal.toReal_nonneg (a := volume K)]
  have hg_ucont : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  obtain ⟨δ, hδ_pos, hδ_unif⟩ :=
    Metric.uniformContinuous_iff.mp hg_ucont ((η / 4) / CK) (div_pos hη4 hCK_pos)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv (min δ 1) (lt_min hδ_pos zero_lt_one)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hvk_lt : dist (v k) 0 < min δ 1 := hN k hk
  rw [dist_zero_right] at hvk_lt
  have hvk_δ : ‖v k‖ < δ := lt_of_lt_of_le hvk_lt (min_le_left _ _)
  have hvk_1 : ‖v k‖ ≤ 1 := (lt_of_lt_of_le hvk_lt (min_le_right _ _)).le
  have hw_shift_int : Integrable (fun y : E ↦ w (y - v k)) volume :=
    (measurePreserving_sub_right volume (v k)).integrable_comp_emb
      (Homeomorph.subRight (v k)).measurableEmbedding |>.mpr hw
  have hg_shift_int : Integrable (fun y : E ↦ g (y - v k)) volume :=
    (measurePreserving_sub_right volume (v k)).integrable_comp_emb
      (Homeomorph.subRight (v k)).measurableEmbedding |>.mpr hg_int
  have hshift_eq : ∫ y : E, ‖w (y - v k) - g (y - v k)‖ = ∫ y : E, ‖w y - g y‖ :=
    (measurePreserving_sub_right volume (v k)).integral_comp
      (Homeomorph.subRight (v k)).measurableEmbedding (fun y : E ↦ ‖w y - g y‖)
  have hg_diff_le : ∫ y : E, ‖g (y - v k) - g y‖ ≤ η / 4 := by
    have hpt : ∀ y : E, ‖g (y - v k) - g y‖ ≤ K.indicator (fun _ : E ↦ (η / 4) / CK) y := by
      intro y
      by_cases hyK : y ∈ K
      · rw [Set.indicator_of_mem hyK, ← dist_eq_norm]
        refine (hδ_unif ?_).le
        rw [dist_eq_norm, show (y - v k) - y = -(v k) by abel, norm_neg]
        exact hvk_δ
      · rw [Set.indicator_of_notMem hyK]
        have hy_not_supp : y ∉ tsupport g := by
          intro hmem
          apply hyK
          refine ⟨0, Metric.mem_closedBall_self zero_le_one, y, hmem, zero_add y⟩
        have hy_sub_not_supp : y - v k ∉ tsupport g := by
          intro hmem
          apply hyK
          refine ⟨v k, mem_closedBall_zero_iff.mpr hvk_1, y - v k, hmem, add_sub_cancel (v k) y⟩
        rw [image_eq_zero_of_notMem_tsupport hy_sub_not_supp,
          image_eq_zero_of_notMem_tsupport hy_not_supp, sub_self, norm_zero]
    have hint_ind : Integrable (K.indicator (fun _ : E ↦ (η / 4) / CK)) volume :=
      (integrableOn_const (hs := hK_comp.measure_lt_top.ne)
        (hC := ENNReal.coe_ne_top)).integrable_indicator hK_meas
    calc
      ∫ y : E, ‖g (y - v k) - g y‖
        ≤ ∫ y : E, K.indicator (fun _ : E ↦ (η / 4) / CK) y :=
          integral_mono_ae (hg_shift_int.sub hg_int).norm hint_ind (Eventually.of_forall hpt)
      _ = (volume K).toReal * ((η / 4) / CK) := by
          rw [integral_indicator hK_meas, setIntegral_const, Measure.real, smul_eq_mul]
      _ ≤ CK * ((η / 4) / CK) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [CK]; linarith
      _ = η / 4 := mul_div_cancel₀ _ hCK_pos.ne'
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hint_sub1 : Integrable (fun y : E ↦ ‖w (y - v k) - g (y - v k)‖) volume :=
    (hw_shift_int.sub hg_shift_int).norm
  have hint_sub2 : Integrable (fun y : E ↦ ‖g (y - v k) - g y‖) volume :=
    (hg_shift_int.sub hg_int).norm
  have hint_sub12 : Integrable (fun y : E ↦
      ‖w (y - v k) - g (y - v k)‖ + ‖g (y - v k) - g y‖) volume :=
    hint_sub1.add hint_sub2
  have hint_sub3 : Integrable (fun y : E ↦ ‖w y - g y‖) volume :=
    (hw.sub hg_int).norm
  have hl1 : ∫ y : E, ‖w y - g y‖ ≤ η / 4 := hg_l1
  calc
    ∫ y : E, ‖w (y - v k) - w y‖
      ≤ ∫ y : E,
          (‖w (y - v k) - g (y - v k)‖ + ‖g (y - v k) - g y‖ + ‖w y - g y‖) := by
        refine integral_mono_ae (hw_shift_int.sub hw).norm (hint_sub12.add hint_sub3)
          (Eventually.of_forall fun y ↦ ?_)
        have h1 : ‖w (y - v k) - w y‖ ≤
            ‖w (y - v k) - g (y - v k)‖ + ‖g (y - v k) - w y‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have h2 : ‖g (y - v k) - w y‖ ≤
            ‖g (y - v k) - g y‖ + ‖g y - w y‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        rw [norm_sub_rev (g y) (w y)] at h2
        linarith
    _ = (∫ y : E, ‖w (y - v k) - g (y - v k)‖) +
          (∫ y : E, ‖g (y - v k) - g y‖) +
          (∫ y : E, ‖w y - g y‖) := by
        rw [integral_add hint_sub12 hint_sub3, integral_add hint_sub1 hint_sub2]
    _ ≤ η / 4 + η / 4 + η / 4 := by linarith
    _ < η := by linarith

private lemma tendsto_integral_indicator_add_smul {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure ν] (hν_ac : ν ≪ volume)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    (z : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin n),
        U.indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
          (x + (1 / ((k : ℝ) + 1)) • z) ∂ν)
      atTop (𝓝 (ν.real U)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let w : E → ℝ := fun x ↦ (ν.rnDeriv volume x).toReal
  have hw_meas : Measurable w := (Measure.measurable_rnDeriv ν volume).ennreal_toReal
  have hw_int : Integrable w volume := by
    refine ⟨hw_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hle : (∫⁻ x : E, ‖w x‖ₑ) ≤ ∫⁻ x : E, ν.rnDeriv volume x := by
      refine lintegral_mono fun x ↦ ?_
      dsimp [w]
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    have hlt : (∫⁻ x : E, ν.rnDeriv volume x) < ⊤ := by
      have huniv := Measure.withDensity_rnDeriv_eq ν volume hν_ac
      have h_eq : (∫⁻ x : E, ν.rnDeriv volume x) = ν Set.univ := by
        rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, huniv]
      rw [h_eq]
      exact measure_lt_top ν Set.univ
    exact lt_of_le_of_lt hle hlt
  have hν_int_eq : ∀ φ : E → ℝ, Measurable φ → (∀ x, |φ x| ≤ 1) →
      ∫ x : E, φ x ∂ν = ∫ x : E, w x * φ x := by
    intro φ hφ_meas hφ_bdd
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν volume hν_ac]
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ν volume)
      (Measure.rnDeriv_lt_top ν volume)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [w, smul_eq_mul]
  let v : ℕ → E := fun k ↦ (1 / ((k : ℝ) + 1)) • z
  have hv_lim : Tendsto v atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • z) atTop (𝓝 ((0 : ℝ) • z)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.smul_const z
    simpa [v] using h0
  have hU_real_eq : ν.real U = ∫ y : E, w y * U.indicator (fun _ : E ↦ (1 : ℝ)) y := by
    have h_ind : ν.real U = ∫ y : E, U.indicator (fun _ : E ↦ (1 : ℝ)) y ∂ν := by
      rw [integral_indicator hU, setIntegral_const, smul_eq_mul, mul_one]
    rw [h_ind]
    exact hν_int_eq (U.indicator (fun _ : E ↦ (1 : ℝ))) (measurable_const.indicator hU)
      (fun y ↦ by by_cases hy : y ∈ U <;> simp [hy])
  have hdiff_le : ∀ k : ℕ,
      |(∫ x : E, U.indicator (fun _ : E ↦ (1 : ℝ)) (x + (1 / ((k : ℝ) + 1)) • z) ∂ν) -
        ν.real U| ≤ ∫ y : E, ‖w (y - v k) - w y‖ := by
    intro k
    change |(∫ x : E, U.indicator (fun _ : E ↦ (1 : ℝ)) (x + v k) ∂ν) - ν.real U| ≤ _
    have hshift_meas : Measurable (fun x : E ↦ U.indicator (fun _ : E ↦ (1 : ℝ)) (x + v k)) :=
      (measurable_const.indicator hU).comp (measurable_id.add measurable_const)
    have h1 : (∫ x : E, U.indicator (fun _ : E ↦ (1 : ℝ)) (x + v k) ∂ν) =
        ∫ x : E, w x * U.indicator (fun _ : E ↦ (1 : ℝ)) (x + v k) :=
      hν_int_eq _ hshift_meas (fun x ↦ by by_cases hx : x + v k ∈ U <;> simp [hx])
    have h2 : (∫ x : E, w x * U.indicator (fun _ : E ↦ (1 : ℝ)) (x + v k)) =
        ∫ y : E, w (y - v k) * U.indicator (fun _ : E ↦ (1 : ℝ)) y := by
      have hmp := (measurePreserving_add_right volume (v k)).integral_comp
        (Homeomorph.addRight (v k)).measurableEmbedding
        (fun y : E ↦ w (y - v k) * U.indicator (fun _ : E ↦ (1 : ℝ)) y)
      simpa [add_sub_cancel_right] using hmp
    rw [h1, h2, hU_real_eq]
    have hw_shift_int : Integrable (fun y : E ↦ w (y - v k)) volume :=
      (measurePreserving_sub_right volume (v k)).integrable_comp_emb
        (Homeomorph.subRight (v k)).measurableEmbedding |>.mpr hw_int
    have hint_prod1 : Integrable (fun y : E ↦ w (y - v k) * U.indicator (fun _ : E ↦ (1 : ℝ)) y)
        volume := by
      refine hw_shift_int.norm.mono'
        ((hw_shift_int.aestronglyMeasurable).mul
          (measurable_const.indicator hU).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hy : y ∈ U <;> simp [hy]
    have hint_prod2 : Integrable (fun y : E ↦ w y * U.indicator (fun _ : E ↦ (1 : ℝ)) y)
        volume := by
      refine hw_int.norm.mono'
        ((hw_int.aestronglyMeasurable).mul
          (measurable_const.indicator hU).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hy : y ∈ U <;> simp [hy]
    rw [← integral_sub hint_prod1 hint_prod2]
    refine abs_integral_le_integral_abs.trans ?_
    refine integral_mono_ae (hint_prod1.sub hint_prod2).abs (hw_shift_int.sub hw_int).norm
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← sub_mul, abs_mul, Real.norm_eq_abs]
    by_cases hy : y ∈ U <;> simp [hy]
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm'
    (a := fun k : ℕ ↦ ∫ y : E, ‖w (y - v k) - w y‖)
    (Eventually.of_forall fun k ↦ ?_)
    (tendsto_integral_norm_sub_shift hw_int hv_lim)
  simpa [Real.norm_eq_abs] using hdiff_le k

/-- **Lemma 8.2 (`\label{geometricmeaningSobineq}`, `(a) ⇒ (b)` via Gaussian mollification)**:
If `μ` is a symmetric finite Borel measure on `ℝⁿ × ℝⁿ`, `ν` is an absolutely continuous finite
Borel measure on `ℝⁿ` (`ν ≪ volume`), and the `L¹` Poincaré-type inequality
`∬ |f(x) - f(y)| dμ(x, y) ≤ ∫ ‖∇f‖ dν` holds for every bounded `C¹` function `f : ℝⁿ → ℝ`,
then every closed set `A ⊂ ℝⁿ` satisfies the outer isoperimetric inequality
`2 μ(A × Aᶜ) ≤ ν⁺(A)`. -/
theorem isoperimetric_of_poincare {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ_symm : μ.map Prod.swap = μ)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure ν] (hν_ac : ν ≪ volume)
    (hpoinc : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 f →
      (∃ M : ℝ, ∀ x, |f x| ≤ M) →
      Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |f q.1 - f q.2|) μ →
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖gradient f x‖) ν →
      ∫ q, |f q.1 - f q.2| ∂μ ≤ ∫ x, ‖gradient f x‖ ∂ν)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsClosed A) :
    2 * μ (A ×ˢ Aᶜ) ≤ outerPerimeter ν A := by
  let E := EuclideanSpace ℝ (Fin n)
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · simp
  have htent_step : ∀ {ε : ℝ}, 0 < ε →
      ∫ q : E × E, |tentFunc A ε q.1 - tentFunc A ε q.2| ∂μ ≤
        ν.real (Metric.thickening ε A \ A) / ε := by
    intro ε hε
    let U : Set E := Metric.thickening ε A \ A
    have hU_meas : MeasurableSet U :=
      Metric.isOpen_thickening.measurableSet.diff hA.measurableSet
    let δseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hδ_pos : ∀ k : ℕ, 0 < δseq k := fun k ↦ by dsimp [δseq]; positivity
    have hstep_k : ∀ k : ℕ,
        ∫ q : E × E,
            |gaussianMollify (tentFunc A ε) (δseq k) q.1 -
              gaussianMollify (tentFunc A ε) (δseq k) q.2| ∂μ ≤
          (1 / ε) * ∫ z : E,
            (∫ x : E, U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δseq k • z) ∂ν)
            ∂(stdGaussian E) := by
      intro k
      let fk : E → ℝ := gaussianMollify (tentFunc A ε) (δseq k)
      have hfk_diff : ContDiff ℝ 1 fk :=
        contDiff_one_gaussianMollify (tentFunc_lipschitzWith A hε).continuous.measurable
          (C := 1) (fun y ↦ by
            rw [abs_of_nonneg (tentFunc_bounds A hε y).1]
            exact (tentFunc_bounds A hε y).2) (hδ_pos k)
      have hfk_bounds : ∀ x : E, 0 ≤ fk x ∧ fk x ≤ 1 := by
        intro x
        dsimp [fk]
        rw [gaussianMollify_def]
        refine ⟨integral_nonneg fun z ↦ (tentFunc_bounds A hε _).1, ?_⟩
        have h1 : (1 : ℝ) = ∫ _ : E, (1 : ℝ) ∂(stdGaussian E) := by
          simp [Measure.real]
        rw [h1]
        refine integral_mono_ae
          (Integrable.of_bound
            ((tentFunc_lipschitzWith A hε).continuous.measurable.comp
              (measurable_const.add (measurable_const_smul (δseq k)))).aestronglyMeasurable
            1 (Eventually.of_forall fun z ↦ by
              rw [Real.norm_of_nonneg (tentFunc_bounds A hε _).1]
              exact (tentFunc_bounds A hε _).2))
          (integrable_const (1 : ℝ))
          (Eventually.of_forall fun z ↦ (tentFunc_bounds A hε _).2)
      have hfk_bdd : ∃ M : ℝ, ∀ x : E, |fk x| ≤ M :=
        ⟨1, fun x ↦ by
          rw [abs_of_nonneg (hfk_bounds x).1]
          exact (hfk_bounds x).2⟩
      have hint_lhs : Integrable (fun q : E × E ↦ |fk q.1 - fk q.2|) μ := by
        refine Integrable.of_bound
          (((hfk_diff.continuous.comp continuous_fst).sub
            (hfk_diff.continuous.comp continuous_snd)).abs.aestronglyMeasurable)
          2 (Eventually.of_forall fun q ↦ ?_)
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
        rcases hfk_bounds q.1 with ⟨h1a, h1b⟩
        rcases hfk_bounds q.2 with ⟨h2a, h2b⟩
        constructor <;> linarith
      have hgrad_pt : ∀ x : E,
          ‖gradient fk x‖ ≤
            (1 / ε) * ∫ z : E, U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δseq k • z)
              ∂(stdGaussian E) := by
        intro x
        have hg := norm_gradient_gaussianMollify_le (tentFunc_lipschitzWith A hε)
          (C := 1) (fun y ↦ by
            rw [abs_of_nonneg (tentFunc_bounds A hε y).1]
            exact (tentFunc_bounds A hε y).2)
          (hδ_pos k) hU_meas (tentFunc_line_deriv_le hA_ne hε) x
        rwa [Real.coe_toNNReal (1 / ε) (div_nonneg zero_le_one hε.le)] at hg
      have hint_rhs : Integrable (fun x : E ↦ ‖gradient fk x‖) ν := by
        have hgrad_cont : Continuous (gradient fk) :=
          (InnerProductSpace.toDual ℝ E).symm.continuous.comp
            (hfk_diff.continuous_fderiv one_ne_zero)
        refine Integrable.of_bound hgrad_cont.norm.aestronglyMeasurable (1 / ε)
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        refine (hgrad_pt x).trans ?_
        have hle1 : ∫ z : E, U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δseq k • z)
            ∂(stdGaussian E) ≤ 1 := by
          have h1 : (1 : ℝ) = ∫ _ : E, (1 : ℝ) ∂(stdGaussian E) := by simp [Measure.real]
          rw [h1]
          refine integral_mono_ae
            (Integrable.of_bound
              ((measurable_const.indicator hU_meas).comp
                (measurable_const.add (measurable_const_smul (δseq k)))).aestronglyMeasurable
              1 (Eventually.of_forall fun z ↦ by
                by_cases hz : x + δseq k • z ∈ U <;> simp [hz]))
            (integrable_const (1 : ℝ))
            (Eventually.of_forall fun z ↦ by
              by_cases hz : x + δseq k • z ∈ U <;> simp [hz])
        nlinarith [div_nonneg zero_le_one hε.le]
      have hpoinc_fk := hpoinc fk hfk_diff hfk_bdd hint_lhs hint_rhs
      have hmeas_prod : Measurable (fun p : E × E ↦
          U.indicator (fun _ : E ↦ (1 : ℝ)) (p.1 + δseq k • p.2)) :=
        (measurable_const.indicator hU_meas).comp
          (measurable_fst.add (measurable_const_smul (δseq k) |>.comp measurable_snd))
      have hint_prod : Integrable (fun p : E × E ↦
          U.indicator (fun _ : E ↦ (1 : ℝ)) (p.1 + δseq k • p.2))
          (ν.prod (stdGaussian E)) := by
        refine Integrable.of_bound hmeas_prod.aestronglyMeasurable 1
          (Eventually.of_forall fun p ↦ ?_)
        by_cases hp : p.1 + δseq k • p.2 ∈ U <;> simp [hp]
      refine hpoinc_fk.trans ?_
      calc
        ∫ x : E, ‖gradient fk x‖ ∂ν
          ≤ ∫ x : E,
              ((1 / ε) * ∫ z : E, U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δseq k • z)
                ∂(stdGaussian E)) ∂ν := by
            refine integral_mono_ae hint_rhs
              ((hint_prod.integral_prod_left).const_mul (1 / ε))
              (Eventually.of_forall hgrad_pt)
        _ = (1 / ε) * ∫ x : E,
              (∫ z : E, U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δseq k • z) ∂(stdGaussian E)) ∂ν :=
            integral_const_mul _ _
        _ = (1 / ε) * ∫ z : E,
              (∫ x : E, U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δseq k • z) ∂ν)
                ∂(stdGaussian E) := by
            rw [← integral_prod _ hint_prod, integral_prod_symm _ hint_prod]
    have hlim_lhs :
        Tendsto (fun k : ℕ ↦
          ∫ q : E × E,
            |gaussianMollify (tentFunc A ε) (δseq k) q.1 -
              gaussianMollify (tentFunc A ε) (δseq k) q.2| ∂μ)
          atTop
          (𝓝 (∫ q : E × E, |tentFunc A ε q.1 - tentFunc A ε q.2| ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2)
        (fun k ↦ (((contDiff_one_gaussianMollify (tentFunc_lipschitzWith A hε).continuous.measurable
          (C := 1) (fun y ↦ by
            rw [abs_of_nonneg (tentFunc_bounds A hε y).1]
            exact (tentFunc_bounds A hε y).2) (hδ_pos k)).continuous.comp continuous_fst).sub
          ((contDiff_one_gaussianMollify (tentFunc_lipschitzWith A hε).continuous.measurable
          (C := 1) (fun y ↦ by
            rw [abs_of_nonneg (tentFunc_bounds A hε y).1]
            exact (tentFunc_bounds A hε y).2) (hδ_pos k)).continuous.comp
              continuous_snd)).abs.aestronglyMeasurable)
        (integrable_const 2)
        (fun k ↦ Eventually.of_forall fun q ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
          have hb : ∀ x : E, 0 ≤ gaussianMollify (tentFunc A ε) (δseq k) x ∧
              gaussianMollify (tentFunc A ε) (δseq k) x ≤ 1 := by
            intro x
            rw [gaussianMollify_def]
            refine ⟨integral_nonneg fun z ↦ (tentFunc_bounds A hε _).1, ?_⟩
            have h1 : (1 : ℝ) = ∫ _ : E, (1 : ℝ) ∂(stdGaussian E) := by simp [Measure.real]
            rw [h1]
            refine integral_mono_ae
              (Integrable.of_bound
                ((tentFunc_lipschitzWith A hε).continuous.measurable.comp
                  (measurable_const.add (measurable_const_smul (δseq k)))).aestronglyMeasurable
                1 (Eventually.of_forall fun z ↦ by
                  rw [Real.norm_of_nonneg (tentFunc_bounds A hε _).1]
                  exact (tentFunc_bounds A hε _).2))
              (integrable_const (1 : ℝ))
              (Eventually.of_forall fun z ↦ (tentFunc_bounds A hε _).2)
          rcases hb q.1 with ⟨h1a, h1b⟩
          rcases hb q.2 with ⟨h2a, h2b⟩
          constructor <;> linarith)
        (Eventually.of_forall fun q ↦
          ((tentFunc_mollify_tendsto A hε q.1).sub (tentFunc_mollify_tendsto A hε q.2)).abs)
    have hlim_inner :
        Tendsto (fun k : ℕ ↦
          ∫ z : E, (∫ x : E, U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δseq k • z) ∂ν)
            ∂(stdGaussian E))
          atTop (𝓝 (ν.real U)) := by
      have hconst_eq : ν.real U = ∫ _ : E, ν.real U ∂(stdGaussian E) := by
        simp [Measure.real]
      rw [hconst_eq]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ν.real Set.univ)
        (fun k ↦ ?_)
        (integrable_const _)
        (fun k ↦ Eventually.of_forall fun z ↦ ?_)
        (Eventually.of_forall fun z ↦ tendsto_integral_indicator_add_smul hν_ac hU_meas z)
      · have hmeas_p : Measurable (fun p : E × E ↦
            U.indicator (fun _ : E ↦ (1 : ℝ)) (p.2 + δseq k • p.1)) :=
          (measurable_const.indicator hU_meas).comp
            (measurable_snd.add (measurable_const_smul (δseq k) |>.comp measurable_fst))
        have hint_p : Integrable (fun p : E × E ↦
            U.indicator (fun _ : E ↦ (1 : ℝ)) (p.2 + δseq k • p.1))
            ((stdGaussian E).prod ν) := by
          refine Integrable.of_bound hmeas_p.aestronglyMeasurable 1
            (Eventually.of_forall fun p ↦ ?_)
          by_cases hp : p.2 + δseq k • p.1 ∈ U <;> simp [hp]
        exact hint_p.aestronglyMeasurable.integral_prod_right'
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
        have h1 : ν.real Set.univ = ∫ _ : E, (1 : ℝ) ∂ν := by
          rw [integral_const, smul_eq_mul, mul_one]
        rw [h1]
        refine integral_mono_ae
          (Integrable.of_bound
            ((measurable_const.indicator hU_meas).comp
              (measurable_id.add measurable_const)).aestronglyMeasurable
            1 (Eventually.of_forall fun x ↦ by
              by_cases hx : x + δseq k • z ∈ U <;> simp [hx]))
          (integrable_const (1 : ℝ))
          (Eventually.of_forall fun x ↦ by
            by_cases hx : x + δseq k • z ∈ U <;> simp [hx])
    have hlim_rhs :
        Tendsto (fun k : ℕ ↦
          (1 / ε) * ∫ z : E,
            (∫ x : E, U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δseq k • z) ∂ν)
            ∂(stdGaussian E))
          atTop (𝓝 ((1 / ε) * ν.real U)) :=
      tendsto_const_nhds.mul hlim_inner
    rw [show ν.real U / ε = (1 / ε) * ν.real U by ring]
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hstep_k)
  have h_eps_tendsto :
      Tendsto (fun ε : ℝ ↦ ∫ q : E × E, |tentFunc A ε q.1 - tentFunc A ε q.2| ∂μ)
        (𝓝[>] (0 : ℝ))
        (𝓝 (2 * μ.real (A ×ˢ Aᶜ))) := by
    have h_lim_eq : 2 * μ.real (A ×ˢ Aᶜ) =
        ∫ q : E × E,
          |A.indicator (fun _ : E ↦ (1 : ℝ)) q.1 - A.indicator (fun _ : E ↦ (1 : ℝ)) q.2| ∂μ := by
      have hsplit : ∀ q : E × E,
          |A.indicator (fun _ : E ↦ (1 : ℝ)) q.1 - A.indicator (fun _ : E ↦ (1 : ℝ)) q.2| =
            (A ×ˢ Aᶜ).indicator (fun _ : E × E ↦ (1 : ℝ)) q +
              (Aᶜ ×ˢ A).indicator (fun _ : E × E ↦ (1 : ℝ)) q := by
        intro q
        by_cases h1 : q.1 ∈ A <;> by_cases h2 : q.2 ∈ A <;> simp [h1, h2]
      simp_rw [hsplit]
      rw [integral_add
        ((integrable_const (1 : ℝ)).indicator (hA.measurableSet.prod hA.measurableSet.compl))
        ((integrable_const (1 : ℝ)).indicator (hA.measurableSet.compl.prod hA.measurableSet)),
        integral_indicator (hA.measurableSet.prod hA.measurableSet.compl),
        integral_indicator (hA.measurableSet.compl.prod hA.measurableSet),
        setIntegral_const, setIntegral_const,
        smul_eq_mul, mul_one, smul_eq_mul, mul_one]
      have hsymm : μ.real (Aᶜ ×ˢ A) = μ.real (A ×ˢ Aᶜ) := by
        simp only [Measure.real]
        congr 1
        have hpre : Prod.swap ⁻¹' (A ×ˢ Aᶜ) = Aᶜ ×ˢ A := by ext ⟨x, y⟩; exact and_comm
        conv_rhs =>
          rw [← hμ_symm,
            Measure.map_apply measurable_swap (hA.measurableSet.prod hA.measurableSet.compl), hpre]
      rw [hsymm]
      ring
    rw [h_lim_eq]
    have hg_pt_lim : ∀ x : E, Tendsto (fun ε : ℝ ↦ tentFunc A ε x) (𝓝[>] (0 : ℝ))
        (𝓝 (A.indicator (fun _ : E ↦ (1 : ℝ)) x)) := by
      intro x
      by_cases hxA : x ∈ A
      · rw [Set.indicator_of_mem hxA]
        refine tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun ε _ ↦ ?_)
        simp [tentFunc, Metric.infDist_zero_of_mem hxA]
      · rw [Set.indicator_of_notMem hxA]
        have hpos : 0 < Metric.infDist x A := (hA.notMem_iff_infDist_pos hA_ne).mp hxA
        have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), tentFunc A ε x = 0 := by
          filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
          simp only [tentFunc, max_eq_left_iff]
          have : 1 ≤ Metric.infDist x A / ε := (one_le_div hε.1).mpr hε.2.le
          linarith
        exact tendsto_const_nhds.congr' (hev.mono fun ε hε ↦ hε.symm)
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
      (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦
        (((tentFunc_lipschitzWith A hε).continuous.comp continuous_fst).sub
          ((tentFunc_lipschitzWith A hε).continuous.comp continuous_snd)).abs.aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ Eventually.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
        rcases tentFunc_bounds A hε q.1 with ⟨h1a, h1b⟩
        rcases tentFunc_bounds A hε q.2 with ⟨h2a, h2b⟩
        constructor <;> linarith)
      (integrable_const 1)
      (Eventually.of_forall fun q ↦ ((hg_pt_lim q.1).sub (hg_pt_lim q.2)).abs)
  have h_enn_le : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (∫ q : E × E, |tentFunc A ε q.1 - tentFunc A ε q.2| ∂μ) ≤
        (ν (Metric.thickening ε A) - ν A) / ENNReal.ofReal ε := by
    refine eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_
    have hdiff_meas : ν (Metric.thickening ε A) - ν A = ν (Metric.thickening ε A \ A) := by
      rw [← measure_sdiff (Metric.self_subset_thickening hε A) hA.measurableSet.nullMeasurableSet
        (measure_ne_top _ _)]
    have hquot_eq : (ν (Metric.thickening ε A) - ν A) / ENNReal.ofReal ε =
        ENNReal.ofReal (ν.real (Metric.thickening ε A \ A) / ε) := by
      rw [hdiff_meas, Measure.real, ENNReal.ofReal_div_of_pos hε,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hquot_eq]
    exact ENNReal.ofReal_le_ofReal (htent_step hε)
  have hlim_lhs :
      Filter.liminf (fun ε : ℝ ↦
        ENNReal.ofReal (∫ q : E × E, |tentFunc A ε q.1 - tentFunc A ε q.2| ∂μ))
        (𝓝[>] (0 : ℝ)) =
      2 * μ (A ×ˢ Aᶜ) := by
    have ht := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_eps_tendsto).liminf_eq
    simp only [Function.comp_def] at ht
    rw [ht, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  calc
    2 * μ (A ×ˢ Aᶜ)
      = Filter.liminf (fun ε : ℝ ↦
          ENNReal.ofReal (∫ q : E × E, |tentFunc A ε q.1 - tentFunc A ε q.2| ∂μ))
          (𝓝[>] (0 : ℝ)) := hlim_lhs.symm
    _ ≤ Filter.liminf (fun ε : ℝ ↦
          (ν (Metric.thickening ε A) - ν A) / ENNReal.ofReal ε)
          (𝓝[>] (0 : ℝ)) := Filter.liminf_le_liminf h_enn_le
    _ = outerPerimeter ν A := (outerPerimeter_def ν A).symm

/-- **Lemma 8.3 (`\label{geometricmeaningSobineqproductmeas}`, `(a) ⇒ (b)`)**:
If `ν` is an absolutely continuous probability measure on `ℝⁿ` (`ν ≪ volume`), `0 ≤ h`, and the
`L¹` product Poincaré inequality `h ∬ |f(x) - f(y)| dν(x) dν(y) ≤ ∫ ‖∇f‖ dν` holds for every
bounded `C¹` function `f : ℝⁿ → ℝ`, then every closed set `A ⊂ ℝⁿ` satisfies the Cheeger-type
isoperimetric inequality `2 h ν(A) (1 - ν(A)) ≤ ν⁺(A)`. -/
theorem isoperimetric_product_of_poincare {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν] (hν_ac : ν ≪ volume)
    {h : ℝ} (hh : 0 ≤ h)
    (hpoinc : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 f →
      (∃ M : ℝ, ∀ x, |f x| ≤ M) →
      Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |f q.1 - f q.2|) (ν.prod ν) →
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖gradient f x‖) ν →
      h * ∫ q, |f q.1 - f q.2| ∂(ν.prod ν) ≤ ∫ x, ‖gradient f x‖ ∂ν)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsClosed A) :
    ENNReal.ofReal (2 * h) * (ν A * (1 - ν A)) ≤ outerPerimeter ν A := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure (E × E) := ENNReal.ofReal h • (ν.prod ν)
  have : IsFiniteMeasure μ := ⟨by
    dsimp [μ]
    rw [smul_apply, smul_eq_mul, measure_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top⟩
  have hμ_symm : μ.map Prod.swap = μ := by
    dsimp [μ]
    rw [Measure.map_smul (ENNReal.ofReal h) measurable_swap.aemeasurable, Measure.prod_swap]
  have hpoinc_μ : ∀ f : E → ℝ, ContDiff ℝ 1 f →
      (∃ M : ℝ, ∀ x, |f x| ≤ M) →
      Integrable (fun q : E × E ↦ |f q.1 - f q.2|) μ →
      Integrable (fun x : E ↦ ‖gradient f x‖) ν →
      ∫ q, |f q.1 - f q.2| ∂μ ≤ ∫ x, ‖gradient f x‖ ∂ν := by
    intro f hf hf_bdd _ hint_rhs
    have hint_prod : Integrable (fun q : E × E ↦ |f q.1 - f q.2|) (ν.prod ν) := by
      rcases hf_bdd with ⟨M, hM⟩
      refine Integrable.of_bound
        (((hf.continuous.comp continuous_fst).sub
          (hf.continuous.comp continuous_snd)).abs.aestronglyMeasurable)
        (2 * max M 0) (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
      have h1 : |f q.1| ≤ max M 0 := (hM q.1).trans (le_max_left M 0)
      have h2 : |f q.2| ≤ max M 0 := (hM q.2).trans (le_max_left M 0)
      rw [abs_le] at h1 h2
      constructor <;> linarith
    have hint_eq : ∫ q, |f q.1 - f q.2| ∂μ = h * ∫ q, |f q.1 - f q.2| ∂(ν.prod ν) := by
      dsimp [μ]
      rw [integral_smul_measure, ENNReal.toReal_ofReal hh, smul_eq_mul]
    rw [hint_eq]
    exact hpoinc f hf hf_bdd hint_prod hint_rhs
  have hiso := isoperimetric_of_poincare hμ_symm hν_ac hpoinc_μ hA
  have hlhs : 2 * μ (A ×ˢ Aᶜ) = ENNReal.ofReal (2 * h) * (ν A * (1 - ν A)) := by
    dsimp [μ]
    rw [smul_apply, smul_eq_mul, Measure.prod_prod,
      prob_compl_eq_one_sub hA.measurableSet,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]
  rwa [hlhs] at hiso

private lemma lintegral_abs_sub_eq_level {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} [SFinite μ]
    (hμ_symm : μ.map Prod.swap = μ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f) :
    ∫⁻ q, ENNReal.ofReal |f q.1 - f q.2| ∂μ =
      ∫⁻ t : ℝ, 2 * μ ({x | t ≤ f x} ×ˢ {x | t ≤ f x}ᶜ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S₁ : Set (ℝ × (E × E)) := {p | p.1 ≤ f p.2.1 ∧ ¬ p.1 ≤ f p.2.2}
  let S₂ : Set (ℝ × (E × E)) := {p | ¬ p.1 ≤ f p.2.1 ∧ p.1 ≤ f p.2.2}
  have hS₁ : MeasurableSet S₁ :=
    (measurableSet_le measurable_fst (hf_meas.comp (measurable_fst.comp measurable_snd))).inter
      (measurableSet_le measurable_fst
        (hf_meas.comp (measurable_snd.comp measurable_snd))).compl
  have hS₂ : MeasurableSet S₂ :=
    (measurableSet_le measurable_fst
      (hf_meas.comp (measurable_fst.comp measurable_snd))).compl.inter
      (measurableSet_le measurable_fst (hf_meas.comp (measurable_snd.comp measurable_snd)))
  let F : ℝ → (E × E) → ℝ≥0∞ := fun t q ↦
    S₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, q) +
      S₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, q)
  have hF_meas : Measurable (Function.uncurry F) :=
    (measurable_const.indicator hS₁).add (measurable_const.indicator hS₂)
  have hq_int : ∀ q : E × E, ∫⁻ t : ℝ, F t q = ENNReal.ofReal |f q.1 - f q.2| := by
    intro q
    have h1 : ∀ t : ℝ, S₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, q) =
        (Set.Ioc (f q.2) (f q.1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
      intro t
      by_cases ht1 : t ≤ f q.1 <;> by_cases ht2 : t ≤ f q.2
      · rw [Set.indicator_of_notMem (by simp [S₁, ht2]),
          Set.indicator_of_notMem
            (fun h : t ∈ Set.Ioc (f q.2) (f q.1) ↦ absurd ht2 (not_le.mpr h.1))]
      · rw [Set.indicator_of_mem (show (t, q) ∈ S₁ from ⟨ht1, ht2⟩),
          Set.indicator_of_mem (show t ∈ Set.Ioc (f q.2) (f q.1) from ⟨not_le.mp ht2, ht1⟩)]
      · rw [Set.indicator_of_notMem (by simp [S₁, ht1]),
          Set.indicator_of_notMem (by simp [Set.Ioc, ht1])]
      · rw [Set.indicator_of_notMem (by simp [S₁, ht1]),
          Set.indicator_of_notMem (by simp [Set.Ioc, ht1])]
    have h2 : ∀ t : ℝ, S₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, q) =
        (Set.Ioc (f q.1) (f q.2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
      intro t
      by_cases ht1 : t ≤ f q.1 <;> by_cases ht2 : t ≤ f q.2
      · rw [Set.indicator_of_notMem (by simp [S₂, ht1]),
          Set.indicator_of_notMem
            (fun h : t ∈ Set.Ioc (f q.1) (f q.2) ↦ absurd ht1 (not_le.mpr h.1))]
      · rw [Set.indicator_of_notMem (by simp [S₂, ht1]),
          Set.indicator_of_notMem (by simp [Set.Ioc, ht2])]
      · rw [Set.indicator_of_mem (show (t, q) ∈ S₂ from ⟨ht1, ht2⟩),
          Set.indicator_of_mem (show t ∈ Set.Ioc (f q.1) (f q.2) from ⟨not_le.mp ht1, ht2⟩)]
      · rw [Set.indicator_of_notMem (by simp [S₂, ht2]),
          Set.indicator_of_notMem (by simp [Set.Ioc, ht2])]
    dsimp only [F]
    simp_rw [h1, h2]
    rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc),
      lintegral_indicator measurableSet_Ioc, lintegral_indicator measurableSet_Ioc]
    simp only [setLIntegral_const, one_mul, Real.volume_Ioc]
    rcases le_total (f q.2) (f q.1) with hle | hle
    · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hle), add_zero,
        abs_of_nonneg (sub_nonneg.mpr hle)]
    · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hle), zero_add,
        abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  calc
    ∫⁻ q : E × E, ENNReal.ofReal |f q.1 - f q.2| ∂μ
      = ∫⁻ q : E × E, ∫⁻ t : ℝ, F t q ∂volume ∂μ := lintegral_congr fun q ↦ (hq_int q).symm
    _ = ∫⁻ t : ℝ, ∫⁻ q : E × E, F t q ∂μ :=
        (lintegral_lintegral_swap hF_meas.aemeasurable).symm
    _ = ∫⁻ t : ℝ, 2 * μ ({x : E | t ≤ f x} ×ˢ {x : E | t ≤ f x}ᶜ) := by
      refine lintegral_congr fun t ↦ ?_
      let A : Set E := {x | t ≤ f x}
      have hA : MeasurableSet A := measurableSet_le measurable_const hf_meas
      have ht1 : ∀ q : E × E, S₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, q) =
          (A ×ˢ Aᶜ).indicator (fun _ ↦ (1 : ℝ≥0∞)) q := by
        intro q
        by_cases h1 : t ≤ f q.1 <;> by_cases h2 : t ≤ f q.2
        · rw [Set.indicator_of_notMem (by simp [S₁, h2]),
            Set.indicator_of_notMem (by simp [A, h2])]
        · rw [Set.indicator_of_mem (show (t, q) ∈ S₁ from ⟨h1, h2⟩),
            Set.indicator_of_mem (show q ∈ A ×ˢ Aᶜ from ⟨h1, h2⟩)]
        · rw [Set.indicator_of_notMem (by simp [S₁, h1]),
            Set.indicator_of_notMem (by simp [A, h1])]
        · rw [Set.indicator_of_notMem (by simp [S₁, h1]),
            Set.indicator_of_notMem (by simp [A, h1])]
      have ht2 : ∀ q : E × E, S₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, q) =
          (Aᶜ ×ˢ A).indicator (fun _ ↦ (1 : ℝ≥0∞)) q := by
        intro q
        by_cases h1 : t ≤ f q.1 <;> by_cases h2 : t ≤ f q.2
        · rw [Set.indicator_of_notMem (by simp [S₂, h1]),
            Set.indicator_of_notMem (by simp [A, h1])]
        · rw [Set.indicator_of_notMem (by simp [S₂, h1]),
            Set.indicator_of_notMem (by simp [A, h1])]
        · rw [Set.indicator_of_mem (show (t, q) ∈ S₂ from ⟨h1, h2⟩),
            Set.indicator_of_mem (show q ∈ Aᶜ ×ˢ A from ⟨h1, h2⟩)]
        · rw [Set.indicator_of_notMem (by simp [S₂, h2]),
            Set.indicator_of_notMem (by simp [A, h2])]
      dsimp only [F]
      simp_rw [ht1, ht2]
      rw [lintegral_add_left (measurable_const.indicator (hA.prod hA.compl)),
        lintegral_indicator (hA.prod hA.compl), lintegral_indicator (hA.compl.prod hA)]
      simp only [setLIntegral_const, one_mul]
      have hsymm_eq : μ (Aᶜ ×ˢ A) = μ (A ×ˢ Aᶜ) := by
        have hpre : Prod.swap ⁻¹' (A ×ˢ Aᶜ) = Aᶜ ×ˢ A := by ext ⟨x, y⟩; exact and_comm
        conv_lhs => rw [← hpre, ← Measure.map_apply measurable_swap (hA.prod hA.compl), hμ_symm]
      rw [hsymm_eq, ← two_mul]

private lemma norm_gradient_eq_norm_fderiv {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradient g x‖ = ‖fderiv ℝ g x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

private lemma fderiv_eq_zero_of_eventuallyEq_zero {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h0 : g =ᶠ[𝓝 x] 0) :
    fderiv ℝ g x = 0 :=
  ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq h0).fderiv

/-- **Lemma 8.2 (`\label{geometricmeaningSobineq}`, `(b) ⇒ (a)` in `ℝ≥0∞`)**:
if `μ` is a symmetric `SFinite` Borel measure on `ℝⁿ × ℝⁿ`, `ν` is a finite Borel measure on
`ℝⁿ`, and every closed set `A ⊂ ℝⁿ` satisfies `2 μ(A × Aᶜ) ≤ ν⁺(A)`, then every `C¹` function
`f : ℝⁿ → ℝ` satisfies `∬ |f(x) - f(y)| dμ(x, y) ≤ ∫ ‖∇f(x)‖ dν(x)` in `ℝ≥0∞`. -/
theorem poincare_lintegral_of_isoperimetric {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} [SFinite μ]
    (hμ_symm : μ.map Prod.swap = μ)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure ν]
    (hiso : ∀ A : Set (EuclideanSpace ℝ (Fin n)), IsClosed A →
      2 * μ (A ×ˢ Aᶜ) ≤ outerPerimeter ν A)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫⁻ q, ENNReal.ofReal |f q.1 - f q.2| ∂μ ≤
      ∫⁻ x, ENNReal.ofReal ‖gradient f x‖ ∂ν := by
  have hstep_bdd_grad :
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 1 g →
        (∃ L : ℝ, ∀ x, ‖gradient g x‖ ≤ L) →
        ∫⁻ q, ENNReal.ofReal |g q.1 - g q.2| ∂μ ≤
          ∫⁻ x, ENNReal.ofReal ‖gradient g x‖ ∂ν := by
    intro g hg hg_bdd
    calc
      ∫⁻ q, ENNReal.ofReal |g q.1 - g q.2| ∂μ
        = ∫⁻ t : ℝ, 2 * μ ({x | t ≤ g x} ×ˢ {x | t ≤ g x}ᶜ) :=
          lintegral_abs_sub_eq_level hμ_symm hg.continuous.measurable
      _ ≤ ∫⁻ t : ℝ, outerPerimeter ν {x | t ≤ g x} :=
          lintegral_mono fun t ↦ hiso _ (isClosed_le continuous_const hg.continuous)
      _ ≤ ∫⁻ x, ENNReal.ofReal ‖gradient g x‖ ∂ν := outerPerimeter_coarea_le ν hg hg_bdd
  have hstep_bdd_val :
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 1 g →
        (∃ M : ℝ, ∀ x, |g x| ≤ M) →
        ∫⁻ q, ENNReal.ofReal |g q.1 - g q.2| ∂μ ≤
          ∫⁻ x, ENNReal.ofReal ‖gradient g x‖ ∂ν := by
    intro g hg ⟨M, hM⟩
    obtain ⟨φ₁, hφ_rIn, hφ_rOut⟩ :
        ∃ φ₁ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)), φ₁.rIn = 1 ∧ φ₁.rOut = 2 :=
      ⟨⟨1, 2, zero_lt_one, one_lt_two⟩, rfl, rfl⟩
    have hφ_cd : ContDiff ℝ 1 (φ₁ : EuclideanSpace ℝ (Fin n) → ℝ) :=
      φ₁.contDiff (n := (1 : ℕ∞))
    have hφ_fderiv_cont : Continuous (fderiv ℝ (φ₁ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
      hφ_cd.continuous_fderiv one_ne_zero
    obtain ⟨Cφ, hCφ_ball⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2).exists_bound_of_continuousOn
        hφ_fderiv_cont.norm.continuousOn
    let Cφ₀ : ℝ := max Cφ 0
    have hφ_fderiv_le : ∀ w : EuclideanSpace ℝ (Fin n),
        ‖fderiv ℝ (φ₁ : EuclideanSpace ℝ (Fin n) → ℝ) w‖ ≤ Cφ₀ := by
      intro w
      by_cases hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2
      · have h1 := hCφ_ball w hw
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      · have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | 2 < ‖z‖} :=
          isOpen_lt continuous_const continuous_norm
        have hw_mem : w ∈ {z : EuclideanSpace ℝ (Fin n) | 2 < ‖z‖} := by
          simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hw
          exact hw
        have hev : (φ₁ : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 w] 0 := by
          filter_upwards [hopen.mem_nhds hw_mem] with z hz
          exact φ₁.zero_of_le_dist (by rw [hφ_rOut, dist_zero_right]; exact hz.le)
        rw [fderiv_eq_zero_of_eventuallyEq_zero hev, norm_zero]
        exact le_max_right _ _
    let R : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    have hR_pos : ∀ k, 0 < R k := fun k ↦ by dsimp [R]; positivity
    let gk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ φ₁ ((R k)⁻¹ • x) * g x
    have hgk_cd : ∀ k, ContDiff ℝ 1 (gk k) := fun k ↦
      (hφ_cd.comp (contDiff_id.const_smul (R k)⁻¹)).mul hg
    have hgk_grad_bdd : ∀ k, ∃ L : ℝ, ∀ x, ‖gradient (gk k) x‖ ≤ L := by
      intro k
      have hg_k_cont : Continuous (fun x ↦ ‖fderiv ℝ (gk k) x‖) :=
        ((hgk_cd k).continuous_fderiv one_ne_zero).norm
      obtain ⟨Lk, hLk⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
          (2 * R k)).exists_bound_of_continuousOn hg_k_cont.continuousOn
      refine ⟨max Lk 0, fun x ↦ ?_⟩
      rw [norm_gradient_eq_norm_fderiv]
      by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R k)
      · have h1 := hLk x hx
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      · have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | 2 * R k < ‖z‖} :=
          isOpen_lt continuous_const continuous_norm
        have hx_mem : x ∈ {z : EuclideanSpace ℝ (Fin n) | 2 * R k < ‖z‖} := by
          simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
          exact hx
        have hev : gk k =ᶠ[𝓝 x] 0 := by
          filter_upwards [hopen.mem_nhds hx_mem] with z hz
          dsimp [gk]
          have hz_scale : φ₁.rOut ≤ dist ((R k)⁻¹ • z) 0 := by
            rw [hφ_rOut, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos k).le)]
            have : 2 * R k < ‖z‖ := hz
            exact (le_inv_mul_iff₀ (hR_pos k)).mpr (by linarith)
          rw [φ₁.zero_of_le_dist hz_scale, zero_mul]
        rw [fderiv_eq_zero_of_eventuallyEq_zero hev, norm_zero]
        exact le_max_right _ _
    let M₀ : ℝ := max M 0
    have hgk_grad_pt : ∀ k x,
        ‖gradient (gk k) x‖ ≤ ‖gradient g x‖ + (M₀ * Cφ₀) / R k := by
      intro k x
      rw [norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv]
      have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (R k)⁻¹ • z)
          ((R k)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
        (hasFDerivAt_id x).const_smul (R k)⁻¹
      have hη_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦
          (φ₁ : EuclideanSpace ℝ (Fin n) → ℝ) ((R k)⁻¹ • z))
          ((fderiv ℝ (φ₁ : EuclideanSpace ℝ (Fin n) → ℝ) ((R k)⁻¹ • x)).comp
            ((R k)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x :=
        (hφ_cd.differentiable one_ne_zero _).hasFDerivAt.comp x hlin
      have hg_fd : HasFDerivAt g (fderiv ℝ g x) x :=
        (hg.differentiable one_ne_zero x).hasFDerivAt
      have hprod_fd := hη_fd.mul hg_fd
      have hgk_eq : gk k = (fun z ↦ (φ₁ : EuclideanSpace ℝ (Fin n) → ℝ) ((R k)⁻¹ • z)) * g := rfl
      rw [hgk_eq, hprod_fd.fderiv]
      have hcomp_norm :
          ‖(fderiv ℝ (φ₁ : EuclideanSpace ℝ (Fin n) → ℝ) ((R k)⁻¹ • x)).comp
            ((R k)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))‖ ≤
          (R k)⁻¹ * Cφ₀ := by
        calc
          ‖(fderiv ℝ (φ₁ : EuclideanSpace ℝ (Fin n) → ℝ) ((R k)⁻¹ • x)).comp
              ((R k)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))‖
            ≤ ‖fderiv ℝ (φ₁ : EuclideanSpace ℝ (Fin n) → ℝ) ((R k)⁻¹ • x)‖ *
                ‖(R k)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ Cφ₀ * ((R k)⁻¹ * 1) := by
              refine mul_le_mul (hφ_fderiv_le _) ?_ (norm_nonneg _) (le_max_right Cφ 0)
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos k).le)]
              exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
                (inv_nonneg.mpr (hR_pos k).le)
          _ = (R k)⁻¹ * Cφ₀ := by ring
      calc
        ‖φ₁ ((R k)⁻¹ • x) • fderiv ℝ g x +
            g x • (fderiv ℝ (φ₁ : EuclideanSpace ℝ (Fin n) → ℝ) ((R k)⁻¹ • x)).comp
              ((R k)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))‖
          ≤ ‖φ₁ ((R k)⁻¹ • x) • fderiv ℝ g x‖ +
              ‖g x • (fderiv ℝ (φ₁ : EuclideanSpace ℝ (Fin n) → ℝ) ((R k)⁻¹ • x)).comp
                ((R k)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))‖ :=
            norm_add_le _ _
        _ = |φ₁ ((R k)⁻¹ • x)| * ‖fderiv ℝ g x‖ +
              |g x| * ‖(fderiv ℝ (φ₁ : EuclideanSpace ℝ (Fin n) → ℝ) ((R k)⁻¹ • x)).comp
                ((R k)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 1 * ‖fderiv ℝ g x‖ + M₀ * ((R k)⁻¹ * Cφ₀) := by
            refine add_le_add
              (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
              (mul_le_mul ((hM x).trans (le_max_left M 0)) hcomp_norm (norm_nonneg _)
                (le_max_right M 0))
            rw [abs_of_nonneg φ₁.nonneg]
            exact φ₁.le_one
        _ = ‖fderiv ℝ g x‖ + (M₀ * Cφ₀) / R k := by ring
    have hstep_k : ∀ k : ℕ,
        ∫⁻ q, ENNReal.ofReal |gk k q.1 - gk k q.2| ∂μ ≤
          (∫⁻ x, ENNReal.ofReal ‖gradient g x‖ ∂ν) +
            ENNReal.ofReal ((M₀ * Cφ₀) / R k) * ν univ := by
      intro k
      refine (hstep_bdd_grad (hgk_cd k) (hgk_grad_bdd k)).trans ?_
      have hgrad_g_meas : Measurable (fun x ↦ ENNReal.ofReal ‖gradient g x‖) :=
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
          (hg.continuous_fderiv one_ne_zero)).norm.measurable.ennreal_ofReal
      calc
        ∫⁻ x, ENNReal.ofReal ‖gradient (gk k) x‖ ∂ν
          ≤ ∫⁻ x, (ENNReal.ofReal ‖gradient g x‖ +
              ENNReal.ofReal ((M₀ * Cφ₀) / R k)) ∂ν := by
            refine lintegral_mono fun x ↦ ?_
            exact (ENNReal.ofReal_le_ofReal (hgk_grad_pt k x)).trans
              ENNReal.ofReal_add_le
        _ = (∫⁻ x, ENNReal.ofReal ‖gradient g x‖ ∂ν) +
              ENNReal.ofReal ((M₀ * Cφ₀) / R k) * ν univ := by
            rw [lintegral_add_left hgrad_g_meas, lintegral_const]
    have hpt_eq : ∀ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        Tendsto (fun k ↦ ENNReal.ofReal |gk k q.1 - gk k q.2|) atTop
          (𝓝 (ENNReal.ofReal |g q.1 - g q.2|)) := by
      intro q
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (max ‖q.1‖ ‖q.2‖)
      filter_upwards [Filter.Ici_mem_atTop N] with k hk
      have hk1 : ‖q.1‖ ≤ R k := by
        dsimp [R]
        have : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
        linarith [(le_max_left ‖q.1‖ ‖q.2‖).trans hN]
      have hk2 : ‖q.2‖ ≤ R k := by
        dsimp [R]
        have : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
        linarith [(le_max_right ‖q.1‖ ‖q.2‖).trans hN]
      have hφ1 : φ₁ ((R k)⁻¹ • q.1) = 1 := by
        refine φ₁.one_of_mem_closedBall ?_
        rw [hφ_rIn, Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos k).le)]
        change (R k)⁻¹ * ‖q.1‖ ≤ 1
        exact (inv_mul_le_iff₀ (hR_pos k)).mpr (by linarith)
      have hφ2 : φ₁ ((R k)⁻¹ • q.2) = 1 := by
        refine φ₁.one_of_mem_closedBall ?_
        rw [hφ_rIn, Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos k).le)]
        change (R k)⁻¹ * ‖q.2‖ ≤ 1
        exact (inv_mul_le_iff₀ (hR_pos k)).mpr (by linarith)
      simp [gk, hφ1, hφ2]
    have hlim_err : Tendsto
        (fun k ↦ (∫⁻ x, ENNReal.ofReal ‖gradient g x‖ ∂ν) +
          ENNReal.ofReal ((M₀ * Cφ₀) / R k) * ν univ)
        atTop (𝓝 (∫⁻ x, ENNReal.ofReal ‖gradient g x‖ ∂ν)) := by
      have hdiv0 : Tendsto (fun k : ℕ ↦ (M₀ * Cφ₀) / R k) atTop (𝓝 0) := by
        have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (M₀ * Cφ₀)
        simpa [R, div_eq_mul_inv, mul_comm] using h1
      have hof0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((M₀ * Cφ₀) / R k)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiv0
      have hmul0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((M₀ * Cφ₀) / R k) * ν univ)
          atTop (𝓝 0) := by
        simpa [zero_mul] using ENNReal.Tendsto.mul_const hof0 (Or.inr (measure_ne_top ν univ))
      simpa [add_zero] using
        (tendsto_const_nhds (x := ∫⁻ x, ENNReal.ofReal ‖gradient g x‖ ∂ν)).add hmul0
    calc
      ∫⁻ q, ENNReal.ofReal |g q.1 - g q.2| ∂μ
        = ∫⁻ q, Filter.liminf (fun k ↦ ENNReal.ofReal |gk k q.1 - gk k q.2|) atTop ∂μ :=
          lintegral_congr fun q ↦ (hpt_eq q).liminf_eq.symm
      _ ≤ Filter.liminf (fun k ↦ ∫⁻ q, ENNReal.ofReal |gk k q.1 - gk k q.2| ∂μ) atTop :=
          lintegral_liminf_le fun k ↦
            (((hgk_cd k).continuous.comp continuous_fst).sub
              ((hgk_cd k).continuous.comp continuous_snd)).abs.measurable.ennreal_ofReal
      _ ≤ Filter.liminf (fun k ↦ (∫⁻ x, ENNReal.ofReal ‖gradient g x‖ ∂ν) +
            ENNReal.ofReal ((M₀ * Cφ₀) / R k) * ν univ) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hstep_k)
      _ = ∫⁻ x, ENNReal.ofReal ‖gradient g x‖ ∂ν := hlim_err.liminf_eq
  let Mseq : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hM_pos : ∀ k, 0 < Mseq k := fun k ↦ by dsimp [Mseq]; positivity
  let τ : ℕ → ℝ → ℝ := fun k s ↦ s * (1 + (s / Mseq k) ^ 2) ^ (-(1 / 2 : ℝ))
  have hτ_cd : ∀ k, ContDiff ℝ 1 (τ k) := by
    intro k
    exact contDiff_id.mul
      ((contDiff_const.add ((contDiff_id.div_const (Mseq k)).pow 2)).rpow_const_of_ne
        fun s ↦ by positivity)
  have hτ_bdd : ∀ k s, |τ k s| ≤ Mseq k := by
    intro k s
    dsimp [τ]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    have h1 : |s| ≤ Mseq k * (1 + (s / Mseq k) ^ 2) ^ (1 / 2 : ℝ) := by
      have hsq : |s| ^ 2 ≤ (Mseq k) ^ 2 * (1 + (s / Mseq k) ^ 2) := by
        have hm_ne : Mseq k ≠ 0 := (hM_pos k).ne'
        have : (Mseq k) ^ 2 * (1 + (s / Mseq k) ^ 2) = (Mseq k) ^ 2 + s ^ 2 := by
          field_simp [hm_ne]
        rw [this, sq_abs]
        linarith [sq_nonneg (Mseq k)]
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (abs_nonneg s), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (hM_pos k).le, Real.sqrt_eq_rpow] at hsqrt
      exact hsqrt
    have hrpow_inv : (1 + (s / Mseq k) ^ 2) ^ (1 / 2 : ℝ) *
        (1 + (s / Mseq k) ^ 2) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
    calc
      |s| * (1 + (s / Mseq k) ^ 2) ^ (-(1 / 2 : ℝ))
        ≤ (Mseq k * (1 + (s / Mseq k) ^ 2) ^ (1 / 2 : ℝ)) *
            (1 + (s / Mseq k) ^ 2) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos (by positivity) _).le
      _ = Mseq k := by rw [mul_assoc, hrpow_inv, mul_one]
  have hτ_deriv : ∀ k s,
      HasDerivAt (τ k) ((1 + (s / Mseq k) ^ 2) ^ (-(3 / 2 : ℝ))) s := by
    intro k s
    have hinner : HasDerivAt (fun r : ℝ ↦ 1 + (r / Mseq k) ^ 2)
        (2 * (s / Mseq k) * (1 / Mseq k)) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r / Mseq k) (1 / Mseq k) s := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id' s).mul_const (Mseq k)⁻¹
      simpa using (h1.pow 2).const_add 1
    have hrpow := hinner.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (by positivity))
    have hprod := (hasDerivAt_id' s).mul hrpow
    refine hprod.congr_deriv ?_
    have hbase_pos : 0 < 1 + (s / Mseq k) ^ 2 := by positivity
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    have hsplit : (1 + (s / Mseq k) ^ 2) ^ (-(1 / 2 : ℝ)) =
        (1 + (s / Mseq k) ^ 2) * (1 + (s / Mseq k) ^ 2) ^ (-(3 / 2 : ℝ)) := by
      calc
        (1 + (s / Mseq k) ^ 2) ^ (-(1 / 2 : ℝ))
          = (1 + (s / Mseq k) ^ 2) ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := by congr 1; norm_num
        _ = (1 + (s / Mseq k) ^ 2) ^ (1 : ℝ) *
              (1 + (s / Mseq k) ^ 2) ^ (-(3 / 2 : ℝ)) := Real.rpow_add hbase_pos _ _
        _ = (1 + (s / Mseq k) ^ 2) * (1 + (s / Mseq k) ^ 2) ^ (-(3 / 2 : ℝ)) := by
            rw [Real.rpow_one]
    rw [one_mul, hexp, hsplit]
    have hm_ne : Mseq k ≠ 0 := (hM_pos k).ne'
    field_simp [hm_ne]
    ring
  let hk_fn : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ τ k (f x)
  have hhk_cd : ∀ k, ContDiff ℝ 1 (hk_fn k) := fun k ↦ (hτ_cd k).comp hf
  have hhk_grad_le : ∀ k x, ‖gradient (hk_fn k) x‖ ≤ ‖gradient f x‖ := by
    intro k x
    rw [norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv]
    have hcomp_fd := (hτ_deriv k (f x)).comp_hasFDerivAt x
      (hf.differentiable one_ne_zero x).hasFDerivAt
    have hhk_eq : hk_fn k = τ k ∘ f := rfl
    rw [hhk_eq, hcomp_fd.fderiv, norm_smul,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos (by positivity) _).le]
    have h1_le : 1 ≤ 1 + (f x / Mseq k) ^ 2 := by linarith [sq_nonneg (f x / Mseq k)]
    have hle1 : (1 + (f x / Mseq k) ^ 2) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1_le (by norm_num)
    exact mul_le_of_le_one_left (norm_nonneg _) hle1
  have hhk_step : ∀ k : ℕ,
      ∫⁻ q, ENNReal.ofReal |hk_fn k q.1 - hk_fn k q.2| ∂μ ≤
        ∫⁻ x, ENNReal.ofReal ‖gradient f x‖ ∂ν := fun k ↦
    (hstep_bdd_val (hhk_cd k) ⟨Mseq k, fun x ↦ hτ_bdd k (f x)⟩).trans
      (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hhk_grad_le k x))
  have hτ_tendsto : ∀ s : ℝ, Tendsto (fun k ↦ τ k s) atTop (𝓝 s) := by
    intro s
    have hdiv : Tendsto (fun k : ℕ ↦ s / Mseq k) atTop (𝓝 0) := by
      simpa [Mseq, div_eq_mul_inv, mul_comm] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul s
    have hbase : Tendsto (fun k : ℕ ↦ 1 + (s / Mseq k) ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hdiv.pow 2)
    have hrpow : Tendsto (fun k : ℕ ↦ (1 + (s / Mseq k) ^ 2) ^ (-(1 / 2 : ℝ)))
        atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (Real.continuousAt_rpow_const 1 (-(1 / 2 : ℝ)) (Or.inl one_ne_zero)).tendsto.comp hbase
    simpa [τ] using (tendsto_const_nhds (x := s)).mul hrpow
  calc
    ∫⁻ q, ENNReal.ofReal |f q.1 - f q.2| ∂μ
      = ∫⁻ q, Filter.liminf (fun k ↦ ENNReal.ofReal |hk_fn k q.1 - hk_fn k q.2|) atTop ∂μ := by
        refine lintegral_congr fun q ↦ ?_
        have hlim : Tendsto (fun k ↦ ENNReal.ofReal |hk_fn k q.1 - hk_fn k q.2|) atTop
            (𝓝 (ENNReal.ofReal |f q.1 - f q.2|)) := by
          simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (((hτ_tendsto (f q.1)).sub (hτ_tendsto (f q.2))).abs)
        exact hlim.liminf_eq.symm
    _ ≤ Filter.liminf (fun k ↦ ∫⁻ q, ENNReal.ofReal |hk_fn k q.1 - hk_fn k q.2| ∂μ) atTop :=
        lintegral_liminf_le fun k ↦
          (((hhk_cd k).continuous.comp continuous_fst).sub
            ((hhk_cd k).continuous.comp continuous_snd)).abs.measurable.ennreal_ofReal
    _ ≤ Filter.liminf (fun _ : ℕ ↦ ∫⁻ x, ENNReal.ofReal ‖gradient f x‖ ∂ν) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall hhk_step)
    _ = ∫⁻ x, ENNReal.ofReal ‖gradient f x‖ ∂ν := liminf_const _

/-- **Lemma 8.2 (`\label{geometricmeaningSobineq}`, `(b) ⇒ (a)` via coarea inequality)**:
if `μ` is a symmetric `SFinite` Borel measure on `ℝⁿ × ℝⁿ`, `ν` is a finite Borel measure on
`ℝⁿ`, and every closed set `A ⊂ ℝⁿ` satisfies `2 μ(A × Aᶜ) ≤ ν⁺(A)`, then every `C¹` function
`f : ℝⁿ → ℝ` with `∫ ‖∇f‖ dν < ∞` satisfies `|f(x) - f(y)| ∈ L¹(μ)` and
`∬ |f(x) - f(y)| dμ(x, y) ≤ ∫ ‖∇f(x)‖ dν(x)`. -/
theorem poincare_of_isoperimetric {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} [SFinite μ]
    (hμ_symm : μ.map Prod.swap = μ)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure ν]
    (hiso : ∀ A : Set (EuclideanSpace ℝ (Fin n)), IsClosed A →
      2 * μ (A ×ˢ Aᶜ) ≤ outerPerimeter ν A)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖gradient f x‖) ν) :
    Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |f q.1 - f q.2|) μ ∧
      ∫ q, |f q.1 - f q.2| ∂μ ≤ ∫ x, ‖gradient f x‖ ∂ν := by
  have hlint := poincare_lintegral_of_isoperimetric hμ_symm hiso hf
  have hrhs_eq := ofReal_integral_eq_lintegral_ofReal hint_rhs
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have haes_lhs : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ |f q.1 - f q.2|) μ :=
    (((hf.continuous.comp continuous_fst).sub
      (hf.continuous.comp continuous_snd)).abs).aestronglyMeasurable
  have hint_lhs : Integrable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ |f q.1 - f q.2|) μ := by
    refine ⟨haes_lhs, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hen : (∫⁻ q, ‖|f q.1 - f q.2|‖ₑ ∂μ) = ∫⁻ q, ENNReal.ofReal |f q.1 - f q.2| ∂μ :=
      lintegral_congr fun q ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_abs]
    rw [hen]
    exact lt_of_le_of_lt (hlint.trans_eq hrhs_eq.symm) ENNReal.ofReal_lt_top
  refine ⟨hint_lhs, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs
    (Eventually.of_forall fun _ ↦ abs_nonneg _), ← hrhs_eq] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).mp hlint

/-- **Lemma 8.2 (`\label{geometricmeaningSobineq}`, `(a) ↔ (b)` in `ℝ≥0∞`)**:
For any absolutely continuous probability measure `ν` on `ℝⁿ` (`ν ≪ volume`) and any symmetric
finite Borel measure `μ` on `ℝⁿ × ℝⁿ`, the `L¹` Poincaré-type inequality
`∬ |f(x) - f(y)| dμ(x, y) ≤ ∫ ‖∇f‖ dν` holds for all `C¹` functions `f : ℝⁿ → ℝ` if and only if
`2 μ(A × Aᶜ) ≤ ν⁺(A)` holds for all closed sets `A ⊂ ℝⁿ`. -/
theorem isoperimetric_iff_poincare_lintegral {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ_symm : μ.map Prod.swap = μ)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν] (hν_ac : ν ≪ volume) :
    (∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 f →
      ∫⁻ q, ENNReal.ofReal |f q.1 - f q.2| ∂μ ≤
        ∫⁻ x, ENNReal.ofReal ‖gradient f x‖ ∂ν) ↔
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), IsClosed A →
        2 * μ (A ×ˢ Aᶜ) ≤ outerPerimeter ν A := by
  constructor
  · intro hpoinc A hA
    refine isoperimetric_of_poincare hμ_symm hν_ac (fun f hf _ hint_lhs hint_rhs ↦ ?_) hA
    have hlint := hpoinc f hf
    rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs
        (Eventually.of_forall fun _ ↦ abs_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hint_rhs
        (Eventually.of_forall fun _ ↦ norm_nonneg _)] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).mp hlint
  · intro hiso f hf
    exact poincare_lintegral_of_isoperimetric hμ_symm hiso hf

/-- **Lemma 8.2 (`\label{geometricmeaningSobineq}`, `(a) ↔ (b)` Bochner equivalence)**:
For any absolutely continuous probability measure `ν` on `ℝⁿ` (`ν ≪ volume`) and any symmetric
finite Borel measure `μ` on `ℝⁿ × ℝⁿ`, the Bochner `L¹` Poincaré-type inequality holds for all
`C¹` functions `f : ℝⁿ → ℝ` with `∫ ‖∇f‖ dν < ∞` if and only if `2 μ(A × Aᶜ) ≤ ν⁺(A)` holds for
all closed sets `A ⊂ ℝⁿ`. -/
theorem isoperimetric_iff_poincare {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ_symm : μ.map Prod.swap = μ)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν] (hν_ac : ν ≪ volume) :
    (∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 f →
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖gradient f x‖) ν →
      Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |f q.1 - f q.2|) μ ∧
        ∫ q, |f q.1 - f q.2| ∂μ ≤ ∫ x, ‖gradient f x‖ ∂ν) ↔
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), IsClosed A →
        2 * μ (A ×ˢ Aᶜ) ≤ outerPerimeter ν A := by
  constructor
  · intro hpoinc A hA
    exact isoperimetric_of_poincare hμ_symm hν_ac
      (fun f hf _ _ hint_rhs ↦ (hpoinc f hf hint_rhs).2) hA
  · intro hiso f hf hint_rhs
    exact poincare_of_isoperimetric hμ_symm hiso hf hint_rhs

/-- **Lemma 8.3 (`\label{geometricmeaningSobineqproductmeas}`, `(b) ⇒ (a)` in `ℝ≥0∞`)**:
If `ν` is a probability measure on `ℝⁿ`, `h : ℝ`, and every closed set `A ⊂ ℝⁿ` satisfies
`2 h ν(A) (1 - ν(A)) ≤ ν⁺(A)`, then every `C¹` function `f : ℝⁿ → ℝ` satisfies
`h ∬ |f(x) - f(y)| dν(x) dν(y) ≤ ∫ ‖∇f‖ dν` in `ℝ≥0∞`. -/
theorem poincare_product_lintegral_of_isoperimetric {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν]
    {h : ℝ}
    (hiso : ∀ A : Set (EuclideanSpace ℝ (Fin n)), IsClosed A →
      ENNReal.ofReal (2 * h) * (ν A * (1 - ν A)) ≤ outerPerimeter ν A)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) :
    ENNReal.ofReal h * ∫⁻ q, ENNReal.ofReal |f q.1 - f q.2| ∂(ν.prod ν) ≤
      ∫⁻ x, ENNReal.ofReal ‖gradient f x‖ ∂ν := by
  let μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    ENNReal.ofReal h • (ν.prod ν)
  have : IsFiniteMeasure μ := ⟨by
    dsimp [μ]
    rw [smul_apply, smul_eq_mul, measure_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top⟩
  have hμ_symm : μ.map Prod.swap = μ := by
    dsimp [μ]
    rw [Measure.map_smul (ENNReal.ofReal h) measurable_swap.aemeasurable, Measure.prod_swap]
  have hiso_μ : ∀ A : Set (EuclideanSpace ℝ (Fin n)), IsClosed A →
      2 * μ (A ×ˢ Aᶜ) ≤ outerPerimeter ν A := by
    intro A hA
    have hlhs : 2 * μ (A ×ˢ Aᶜ) = ENNReal.ofReal (2 * h) * (ν A * (1 - ν A)) := by
      dsimp [μ]
      rw [smul_apply, smul_eq_mul, Measure.prod_prod,
        prob_compl_eq_one_sub hA.measurableSet,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]
    rw [hlhs]
    exact hiso A hA
  have hlint := poincare_lintegral_of_isoperimetric hμ_symm hiso_μ hf
  simpa [μ, lintegral_smul_measure] using hlint

/-- **Lemma 8.3 (`\label{geometricmeaningSobineqproductmeas}`, `(b) ⇒ (a)`)**:
If `ν` is a probability measure on `ℝⁿ`, `0 < h`, and every closed set `A ⊂ ℝⁿ` satisfies
`2 h ν(A) (1 - ν(A)) ≤ ν⁺(A)`, then every `C¹` function `f : ℝⁿ → ℝ` with `∫ ‖∇f‖ dν < ∞`
satisfies `|f(x) - f(y)| ∈ L¹(ν ⊗ ν)` and `h ∬ |f(x) - f(y)| dν(x) dν(y) ≤ ∫ ‖∇f‖ dν`. -/
theorem poincare_product_of_isoperimetric {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν]
    {h : ℝ} (hh : 0 < h)
    (hiso : ∀ A : Set (EuclideanSpace ℝ (Fin n)), IsClosed A →
      ENNReal.ofReal (2 * h) * (ν A * (1 - ν A)) ≤ outerPerimeter ν A)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖gradient f x‖) ν) :
    Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |f q.1 - f q.2|) (ν.prod ν) ∧
      h * ∫ q, |f q.1 - f q.2| ∂(ν.prod ν) ≤ ∫ x, ‖gradient f x‖ ∂ν := by
  have hlint := poincare_product_lintegral_of_isoperimetric hiso hf
  have hrhs_eq := ofReal_integral_eq_lintegral_ofReal hint_rhs
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have haes_lhs : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ |f q.1 - f q.2|)
      (ν.prod ν) :=
    (((hf.continuous.comp continuous_fst).sub
      (hf.continuous.comp continuous_snd)).abs).aestronglyMeasurable
  have hint_prod : Integrable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ |f q.1 - f q.2|)
      (ν.prod ν) := by
    refine ⟨haes_lhs, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hen : (∫⁻ q, ‖|f q.1 - f q.2|‖ₑ ∂(ν.prod ν)) =
        ∫⁻ q, ENNReal.ofReal |f q.1 - f q.2| ∂(ν.prod ν) :=
      lintegral_congr fun q ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_abs]
    rw [hen]
    by_contra htop
    rw [not_lt_top_iff] at htop
    have hmul_top : ENNReal.ofReal h *
        ∫⁻ q, ENNReal.ofReal |f q.1 - f q.2| ∂(ν.prod ν) = ⊤ := by
      rw [htop, ENNReal.mul_top (pos_iff_ne_zero.mp (ENNReal.ofReal_pos.mpr hh))]
    exact ENNReal.ofReal_ne_top (top_le_iff.mp (hmul_top ▸ hlint |>.trans_eq hrhs_eq.symm))
  refine ⟨hint_prod, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod
      (Eventually.of_forall fun _ ↦ abs_nonneg _),
    ← ENNReal.ofReal_mul hh.le, ← hrhs_eq] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).mp hlint

/-- **Lemma 8.3 (`\label{geometricmeaningSobineqproductmeas}`, `(a) ↔ (b)` in `ℝ≥0∞`)**:
For any absolutely continuous probability measure `ν` on `ℝⁿ` (`ν ≪ volume`) and any `h > 0`,
`h ∬ |f(x) - f(y)| dν(x) dν(y) ≤ ∫ ‖∇f‖ dν` holds in `ℝ≥0∞` for all `C¹` functions
`f : ℝⁿ → ℝ` if and only if `2 h ν(A) (1 - ν(A)) ≤ ν⁺(A)` holds for all closed sets `A ⊂ ℝⁿ`. -/
theorem isoperimetric_product_iff_poincare_lintegral {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν] (hν_ac : ν ≪ volume)
    {h : ℝ} (hh : 0 < h) :
    (∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 f →
      ENNReal.ofReal h * ∫⁻ q, ENNReal.ofReal |f q.1 - f q.2| ∂(ν.prod ν) ≤
        ∫⁻ x, ENNReal.ofReal ‖gradient f x‖ ∂ν) ↔
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), IsClosed A →
        ENNReal.ofReal (2 * h) * (ν A * (1 - ν A)) ≤ outerPerimeter ν A := by
  constructor
  · intro hpoinc A hA
    refine isoperimetric_product_of_poincare hν_ac hh.le
      (fun f hf _ hint_lhs hint_rhs ↦ ?_) hA
    have hlint := hpoinc f hf
    rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs
        (Eventually.of_forall fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_mul hh.le,
      ← ofReal_integral_eq_lintegral_ofReal hint_rhs
        (Eventually.of_forall fun _ ↦ norm_nonneg _)] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).mp hlint
  · intro hiso f hf
    exact poincare_product_lintegral_of_isoperimetric hiso hf

/-- **Lemma 8.3 (`\label{geometricmeaningSobineqproductmeas}`, `(a) ↔ (b)` Bochner equivalence)**:
For any absolutely continuous probability measure `ν` on `ℝⁿ` (`ν ≪ volume`) and any `h > 0`,
the Bochner `L¹` product Poincaré inequality holds for all `C¹` functions `f : ℝⁿ → ℝ` with
`∫ ‖∇f‖ dν < ∞` if and only if `2 h ν(A) (1 - ν(A)) ≤ ν⁺(A)` holds for all closed sets `A ⊂ ℝⁿ`. -/
theorem isoperimetric_product_iff_poincare {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν] (hν_ac : ν ≪ volume)
    {h : ℝ} (hh : 0 < h) :
    (∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 f →
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖gradient f x‖) ν →
      Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |f q.1 - f q.2|) (ν.prod ν) ∧
        h * ∫ q, |f q.1 - f q.2| ∂(ν.prod ν) ≤ ∫ x, ‖gradient f x‖ ∂ν) ↔
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), IsClosed A →
        ENNReal.ofReal (2 * h) * (ν A * (1 - ν A)) ≤ outerPerimeter ν A := by
  constructor
  · intro hpoinc A hA
    exact isoperimetric_product_of_poincare hν_ac hh.le
      (fun f hf _ _ hint_rhs ↦ (hpoinc f hf hint_rhs).2) hA
  · intro hiso f hf hint_rhs
    exact poincare_product_of_isoperimetric hh hiso hf hint_rhs

end Papers.arxiv_2311_03506
