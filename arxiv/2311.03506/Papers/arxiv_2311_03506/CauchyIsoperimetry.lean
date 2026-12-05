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

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2311_03506.GammaBounds

/-!
# Cheeger-Type Isoperimetric Inequalities for Multidimensional Cauchy Measures

This module formalizes Section 9 and Corollary 2.4 of Bobkov and Volzone (`arXiv:2311.03506`):

* `isoperimetric_cauchy_prod` (**Corollary 9.1**,
  Eq. `\eqref{isopineqcauchy}`): `2 𝔪_{2n,α}(A × Aᶜ) ≤ (√π / √(α - n)) 𝔪_{n,β}⁺(A)` for
  `α ≥ n + 1` and `β = α - (n + 1) / 2`;
* `cauchyComparisonConst`, `cauchyComparisonConst_ge_half`, and `cauchyProdMeasure_ge_mul_prod`
  (**Lemma 9.2**,
  Eqs. `\eqref{boundcauchymeas}`–`\eqref{boundratiogamma}`):
  pointwise density comparison `𝔪_{2n,α} ≥ d_{n,α} (𝔪_{n,α} ⊗ 𝔪_{n,α})` with `d_{n,α} ≥ 1 / 2`
  for `α ≥ max (n + 1) n²`;
* `cauchyIsoperimetricConst`, `cauchyIsoperimetricConst_ge`, `isoperimetric_cauchy_exact`,
  `isoperimetric_cauchy`, and `isoperimetric_cauchy_of_sq`
  (**Corollary 2.4**, Eq. `\eqref{isopineqcauc}`):
  Cheeger-type isoperimetric inequalities for Borel sets `A ⊂ ℝⁿ`, together with formalization
  notes `cauchy_alpha_sub_n_ge_half_beta_iff`, `not_cauchy_alpha_sub_n_ge_half_beta`, and
  `not_cauchy_large_beta_const_gt_half_sqrt` on the algebraic steps in lines 1728–1735.

## Main declarations

* `Papers.arxiv_2311_03506.isoperimetric_cauchy_prod`
* `Papers.arxiv_2311_03506.cauchyComparisonConst`
* `Papers.arxiv_2311_03506.cauchyComparisonConst_ge_half`
* `Papers.arxiv_2311_03506.cauchyProdMeasure_ge_mul_prod`
* `Papers.arxiv_2311_03506.cauchyIsoperimetricConst`
* `Papers.arxiv_2311_03506.isoperimetric_cauchy_exact`
* `Papers.arxiv_2311_03506.isoperimetric_cauchy`
* `Papers.arxiv_2311_03506.isoperimetric_cauchy_of_sq`
* `Papers.arxiv_2311_03506.not_cauchy_alpha_sub_n_ge_half_beta`
* `Papers.arxiv_2311_03506.not_cauchy_large_beta_const_gt_half_sqrt`

## Source correspondence

* `main.tex` (`arXiv:2311.03506`, Sections 2 and 9):
  - Corollary `\ref{coroisopineqcauc}`, Eq. `\eqref{isopineqcauchy}` (`isoperimetric_cauchy_prod`)
  - Lemma `\ref{lemmaboundcauchy}`, Eqs. `\eqref{boundcauchymeas}`–`\eqref{boundratiogamma}`
    (`cauchyComparisonConst`, `cauchyComparisonConst_ge_half`, `cauchyProdMeasure_ge_mul_prod`)
  - Corollary `\ref{corisopercauchymeasure}`, Eq. `\eqref{isopineqcauc}`
    (`cauchyIsoperimetricConst`, `cauchyIsoperimetricConst_ge`, `isoperimetric_cauchy_exact`,
    `isoperimetric_cauchy`, `isoperimetric_cauchy_of_sq`).

## Formalization Notes

* In the proof of Corollary 2.4 (`main.tex:1728`), the inequality `α - n = β - (n - 1) / 2 ≥ β / 2`
  holds iff `β ≥ n - 1` (`cauchy_alpha_sub_n_ge_half_beta_iff`), which omits
  `(n + 1) / 2 ≤ β < n - 1` for `n ≥ 4` (`not_cauchy_alpha_sub_n_ge_half_beta`); the unsimplified
  Pisier bound `(2 d_{n,β*} / √π) √(β* - n)` holds for all `β ≥ (n + 1) / 2`
  (`isoperimetric_cauchy_exact`). On `main.tex:1735`, `(1 / √π) √(β / 2) > (1 / 2) √β` reverses the
  inequality `(1 / √(2π)) < 1 / 2` (`not_cauchy_large_beta_const_gt_half_sqrt`), whereas the bound
  `c ≥ (1 / √(2π)) √β` stated in Corollary 2.4 (`main.tex:454`) holds for all `β ≥ n²`
  (`cauchyIsoperimetricConst_ge`, `isoperimetric_cauchy_of_sq`). See
  `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2311_03506

/-! ### Isoperimetric inequalities for Cauchy measures (Corollary 9.1, Lemma 9.2, Corollary 2.4) -/

private lemma cauchyProdMeasure_isProbabilityMeasure {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : (n : ℝ) < α) :
    IsProbabilityMeasure (cauchyProdMeasure n α) := by
  have h2n : 1 ≤ 2 * n := by omega
  have hα2 : ((2 * n : ℕ) : ℝ) / 2 < α := by push_cast; linarith
  have hprob2n : IsProbabilityMeasure (cauchyMeasure (2 * n) α) :=
    isProbabilityMeasure_cauchyMeasure h2n hα2
  rw [cauchyProdMeasure_eq_map_cauchyMeasure]
  refine ⟨?_⟩
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin (2 * n)) ↦
      (WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp ((finCongr (two_mul n)).symm (Fin.castAdd n i))),
       WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp ((finCongr (two_mul n)).symm (Fin.natAdd n i))))) := by
    fun_prop
  rw [Measure.map_apply hmeas MeasurableSet.univ]
  exact measure_univ

private lemma cauchyProdMeasure_swap {n : ℕ} (α : ℝ) :
    (cauchyProdMeasure n α).map Prod.swap = cauchyProdMeasure n α := by
  ext s hs
  rw [Measure.map_apply measurable_swap hs]
  rw [cauchyProdMeasure_def]
  rw [withDensity_apply _ (measurable_swap hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_swap hs), ← lintegral_indicator hs,
    Measure.volume_eq_prod]
  have hvol : MeasurePreserving Prod.swap
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume) :=
    Measure.measurePreserving_swap
  have hcomp : ∀ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      (Prod.swap ⁻¹' s).indicator (fun a ↦ ENNReal.ofReal
        ((cauchyNormalizingConst (2 * n) α)⁻¹ * (1 + ‖a.1‖ ^ 2 + ‖a.2‖ ^ 2) ^ (-α))) q =
      (fun a ↦ s.indicator (fun b ↦ ENNReal.ofReal
        ((cauchyNormalizingConst (2 * n) α)⁻¹ * (1 + ‖b.1‖ ^ 2 + ‖b.2‖ ^ 2) ^ (-α))) a)
        (Prod.swap q) := by
    intro ⟨x, y⟩
    by_cases h : (y, x) ∈ s
    · simp only [Set.indicator, Set.mem_preimage, Prod.swap_prod_mk, h, ↓reduceIte]
      congr 3; ring
    · simp only [Set.indicator, Set.mem_preimage, Prod.swap_prod_mk, h, ↓reduceIte]
  simp_rw [hcomp]
  exact hvol.lintegral_comp_emb
    (MeasurableEquiv.prodComm (α := EuclideanSpace ℝ (Fin n))
      (β := EuclideanSpace ℝ (Fin n))).measurableEmbedding _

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

private lemma tentFunc_cauchyMeasure_tendsto {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} (hβ : (n : ℝ) / 2 < β)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_meas : MeasurableSet U)
    (z : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦
      ∫ x : EuclideanSpace ℝ (Fin n),
        U.indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
          (x + (1 / ((k : ℝ) + 1)) • z) ∂(cauchyMeasure n β))
      atTop (𝓝 ((cauchyMeasure n β).real U)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let δseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k : ℕ, 0 < δseq k := fun k ↦ by dsimp [δseq]; positivity
  have hδ_le_one : ∀ k : ℕ, δseq k ≤ 1 := fun k ↦ by
    dsimp [δseq]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hδ_lim : Tendsto δseq atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hprob_β : IsProbabilityMeasure (cauchyMeasure n β) :=
    isProbabilityMeasure_cauchyMeasure hn hβ
  have hcauchy_dens_pos : ∀ x : E, 0 < cauchyDensity n β x := fun x ↦
    mul_pos (inv_pos.mpr (cauchyNormalizingConst_pos hβ))
      (Real.rpow_pos_of_pos (by positivity) _)
  have hcauchy_dens_cont : Continuous (cauchyDensity n β) := by
    rw [show cauchyDensity n β = fun x : E ↦
      (cauchyNormalizingConst n β)⁻¹ * (1 + ‖x‖ ^ 2) ^ (-β) from
      funext (cauchyDensity_def n β)]
    exact continuous_const.mul
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const
        fun x ↦ Or.inl (by positivity : (1 + ‖x‖ ^ 2) ≠ 0))
  have h_eq_k : ∀ k : ℕ,
      (∫ x : E, U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δseq k • z) ∂(cauchyMeasure n β)) =
      ∫ w : E, U.indicator (fun _ : E ↦ (1 : ℝ)) w * cauchyDensity n β (w - δseq k • z) := by
    intro k
    rw [cauchyMeasure_def]
    rw [show (fun x : E ↦ ENNReal.ofReal (cauchyDensity n β x)) =
      ENNReal.ofReal ∘ cauchyDensity n β from rfl]
    rw [integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp hcauchy_dens_cont.measurable)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [Function.comp_def, smul_eq_mul]
    have htoR : ∀ x : E,
        (ENNReal.ofReal (cauchyDensity n β x)).toReal = cauchyDensity n β x :=
      fun x ↦ ENNReal.toReal_ofReal (hcauchy_dens_pos x).le
    simp_rw [htoR]
    have hmp : MeasurePreserving (MeasurableEquiv.addRight (δseq k • z)) volume volume :=
      measurePreserving_add_right volume (δseq k • z)
    have hrew : ∀ x : E,
        cauchyDensity n β x * U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δseq k • z) =
        (fun w : E ↦
          U.indicator (fun _ : E ↦ (1 : ℝ)) w * cauchyDensity n β (w - δseq k • z))
          (MeasurableEquiv.addRight (δseq k • z) x) := by
      intro x
      simp [mul_comm]
    simp_rw [hrew]
    exact hmp.integral_comp' (fun w : E ↦
      U.indicator (fun _ : E ↦ (1 : ℝ)) w * cauchyDensity n β (w - δseq k • z))
  refine Tendsto.congr (fun k ↦ (h_eq_k k).symm) ?_
  have h_rhs_eq : (cauchyMeasure n β).real U =
      ∫ w : E, U.indicator (fun _ : E ↦ (1 : ℝ)) w * cauchyDensity n β w := by
    rw [← integral_indicator_one hU_meas]
    rw [cauchyMeasure_def]
    rw [show (fun x : E ↦ ENNReal.ofReal (cauchyDensity n β x)) =
      ENNReal.ofReal ∘ cauchyDensity n β from rfl]
    rw [integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp hcauchy_dens_cont.measurable)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [Function.comp_def, smul_eq_mul]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hcauchy_dens_pos w).le, mul_comm]
    rfl
  rw [h_rhs_eq]
  have hint_base : Integrable (fun w : E ↦ cauchyDensity n β w) volume := by
    have h1 := integrable_one_add_norm_sq_rpow hn hβ
    have heq : (fun w : E ↦ cauchyDensity n β w) =
        fun w : E ↦ (cauchyNormalizingConst n β)⁻¹ * (1 + ‖w‖ ^ 2) ^ (-β) := rfl
    rw [heq]
    exact h1.const_mul _
  let C_z : ℝ := 2 * (1 + ‖z‖ ^ 2)
  have hCz_pos : 0 < C_z := by dsimp [C_z]; positivity
  refine tendsto_integral_of_dominated_convergence
    (fun w : E ↦ C_z ^ β * cauchyDensity n β w)
    (fun k ↦ ((measurable_const.indicator hU_meas).mul
      (hcauchy_dens_cont.comp
        (continuous_id.sub continuous_const)).measurable).aestronglyMeasurable)
    (hint_base.const_mul _)
    (fun k ↦ Eventually.of_forall fun w ↦ ?_)
    (Eventually.of_forall fun w ↦ ?_)
  · rw [Real.norm_of_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (hcauchy_dens_pos _).le)]
    have hind1 : U.indicator (fun _ : E ↦ (1 : ℝ)) w ≤ 1 := by
      by_cases hw : w ∈ U <;> simp [hw]
    have hshift_norm : ‖δseq k • z‖ ≤ ‖z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hδ_pos k).le]
      exact mul_le_of_le_one_left (norm_nonneg z) (hδ_le_one k)
    have hquad_w : 1 + ‖w‖ ^ 2 ≤ C_z * (1 + ‖w - δseq k • z‖ ^ 2) := by
      have htri : ‖w‖ ≤ ‖w - δseq k • z‖ + ‖z‖ := by
        calc
          ‖w‖ = ‖(w - δseq k • z) + δseq k • z‖ := by abel_nf
          _ ≤ ‖w - δseq k • z‖ + ‖δseq k • z‖ := norm_add_le _ _
          _ ≤ ‖w - δseq k • z‖ + ‖z‖ := by linarith
      have hw_sq : ‖w‖ ^ 2 ≤ 2 * ‖w - δseq k • z‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
        have hsq1 : ‖w‖ ^ 2 ≤ (‖w - δseq k • z‖ + ‖z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg w) htri 2
        have hsq2 : 0 ≤ (‖w - δseq k • z‖ - ‖z‖) ^ 2 := sq_nonneg _
        linarith
      dsimp [C_z]
      nlinarith [sq_nonneg ‖w - δseq k • z‖, sq_nonneg ‖z‖]
    have hrpow_le : (1 + ‖w - δseq k • z‖ ^ 2) ^ (-β) ≤
        C_z ^ β * (1 + ‖w‖ ^ 2) ^ (-β) := by
      have hβ_pos : 0 < β := lt_of_le_of_lt (by positivity) hβ
      have h1 : (C_z * (1 + ‖w - δseq k • z‖ ^ 2)) ^ (-β) ≤ (1 + ‖w‖ ^ 2) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hquad_w (by linarith)
      rw [Real.mul_rpow hCz_pos.le (by positivity)] at h1
      have h4 : C_z ^ (-β) * C_z ^ β = 1 := by
        rw [← Real.rpow_add hCz_pos, neg_add_cancel, Real.rpow_zero]
      calc
        (1 + ‖w - δseq k • z‖ ^ 2) ^ (-β)
          = C_z ^ β * (C_z ^ (-β) * (1 + ‖w - δseq k • z‖ ^ 2) ^ (-β)) := by
              rw [← mul_assoc, mul_comm (C_z ^ β), h4, one_mul]
        _ ≤ C_z ^ β * (1 + ‖w‖ ^ 2) ^ (-β) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hCz_pos _).le
    have hdens_le : cauchyDensity n β (w - δseq k • z) ≤
        C_z ^ β * cauchyDensity n β w := by
      rw [cauchyDensity_def, cauchyDensity_def]
      have hc_pos : 0 < (cauchyNormalizingConst n β)⁻¹ :=
        inv_pos.mpr (cauchyNormalizingConst_pos hβ)
      calc
        (cauchyNormalizingConst n β)⁻¹ * (1 + ‖w - δseq k • z‖ ^ 2) ^ (-β)
          ≤ (cauchyNormalizingConst n β)⁻¹ * (C_z ^ β * (1 + ‖w‖ ^ 2) ^ (-β)) :=
              mul_le_mul_of_nonneg_left hrpow_le hc_pos.le
        _ = C_z ^ β * ((cauchyNormalizingConst n β)⁻¹ * (1 + ‖w‖ ^ 2) ^ (-β)) := by
              ring
    calc
      U.indicator (fun _ : E ↦ (1 : ℝ)) w * cauchyDensity n β (w - δseq k • z)
        ≤ 1 * (C_z ^ β * cauchyDensity n β w) :=
            mul_le_mul hind1 hdens_le (hcauchy_dens_pos _).le zero_le_one
      _ = C_z ^ β * cauchyDensity n β w := one_mul _
  · have hsub_lim : Tendsto (fun k : ℕ ↦ w - δseq k • z) atTop (𝓝 w) := by
      have h0 : Tendsto (fun k : ℕ ↦ δseq k • z) atTop (𝓝 0) := by
        simpa using hδ_lim.smul_const z
      simpa using tendsto_const_nhds.sub h0
    exact tendsto_const_nhds.mul (hcauchy_dens_cont.continuousAt.tendsto.comp hsub_lim)

private lemma tentFunc_mollify_diff_tendsto {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : (n : ℝ) + 1 ≤ α)
    {A : Set (EuclideanSpace ℝ (Fin n))}
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦
      ∫ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        |gaussianMollify (tentFunc A ε) (1 / ((k : ℝ) + 1)) q.1 -
          gaussianMollify (tentFunc A ε) (1 / ((k : ℝ) + 1)) q.2| ∂(cauchyProdMeasure n α))
      atTop (𝓝 (∫ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        |tentFunc A ε q.1 - tentFunc A ε q.2| ∂(cauchyProdMeasure n α))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let δseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k : ℕ, 0 < δseq k := fun k ↦ by dsimp [δseq]; positivity
  have hprob_2n : IsProbabilityMeasure (cauchyProdMeasure n α) :=
    cauchyProdMeasure_isProbabilityMeasure hn (by linarith)
  have hgm_bounds : ∀ k : ℕ, ∀ x : E,
      0 ≤ gaussianMollify (tentFunc A ε) (δseq k) x ∧
        gaussianMollify (tentFunc A ε) (δseq k) x ≤ 1 := by
    intro k x
    rw [gaussianMollify_def]
    refine ⟨integral_nonneg fun z ↦ (tentFunc_bounds A hε _).1, ?_⟩
    calc
      ∫ z : E, tentFunc A ε (x + δseq k • z) ∂(stdGaussian E)
        ≤ ∫ _ : E, (1 : ℝ) ∂(stdGaussian E) := by
          refine integral_mono_ae
            (Integrable.of_bound
              ((tentFunc_lipschitzWith A hε).continuous.measurable.comp
                (measurable_const.add (measurable_const_smul (δseq k)))).aestronglyMeasurable
              1 (Eventually.of_forall fun z ↦ by
                rw [Real.norm_of_nonneg (tentFunc_bounds A hε _).1]
                exact (tentFunc_bounds A hε _).2))
            (integrable_const 1)
            (Eventually.of_forall fun z ↦ (tentFunc_bounds A hε _).2)
      _ = 1 := by simp
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
    (fun k ↦ ?_) (integrable_const 1)
    (fun k ↦ Eventually.of_forall fun q ↦ ?_)
    (Eventually.of_forall fun q ↦
      ((tentFunc_mollify_tendsto A hε q.1).sub (tentFunc_mollify_tendsto A hε q.2)).abs)
  · exact ((contDiff_one_gaussianMollify (tentFunc_lipschitzWith A hε).continuous.measurable
      (fun y ↦ by
        rw [abs_of_nonneg (tentFunc_bounds A hε y).1]
        exact (tentFunc_bounds A hε y).2)
      (hδ_pos k)).continuous.comp continuous_fst |>.sub
      ((contDiff_one_gaussianMollify (tentFunc_lipschitzWith A hε).continuous.measurable
        (fun y ↦ by
          rw [abs_of_nonneg (tentFunc_bounds A hε y).1]
          exact (tentFunc_bounds A hε y).2)
        (hδ_pos k)).continuous.comp continuous_snd)).abs.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
    rcases hgm_bounds k q.1 with ⟨h1a, h1b⟩
    rcases hgm_bounds k q.2 with ⟨h2a, h2b⟩
    constructor <;> linarith

private lemma tentFunc_cauchyProd_step {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : (n : ℝ) + 1 ≤ α)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsClosed A) (hA_ne : A.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∫ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        |gaussianMollify (tentFunc A ε) (1 / ((k : ℝ) + 1)) q.1 -
          gaussianMollify (tentFunc A ε) (1 / ((k : ℝ) + 1)) q.2| ∂(cauchyProdMeasure n α) ≤
      (Real.sqrt Real.pi / Real.sqrt (α - (n : ℝ))) *
        ((1 / ε) * ∫ z : EuclideanSpace ℝ (Fin n),
          (∫ x : EuclideanSpace ℝ (Fin n),
            (Metric.thickening ε A \ A).indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
              (x + (1 / ((k : ℝ) + 1)) • z)
            ∂(cauchyMeasure n (α - ((n : ℝ) + 1) / 2)))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let β : ℝ := α - ((n : ℝ) + 1) / 2
  have hβ : (n : ℝ) / 2 < β := by dsimp [β]; linarith
  have hprob_β : IsProbabilityMeasure (cauchyMeasure n β) :=
    isProbabilityMeasure_cauchyMeasure hn hβ
  have hprob_2n : IsProbabilityMeasure (cauchyProdMeasure n α) :=
    cauchyProdMeasure_isProbabilityMeasure hn (by linarith)
  let c₀ : ℝ := Real.sqrt Real.pi / Real.sqrt (α - (n : ℝ))
  have hc₀_pos : 0 < c₀ :=
    div_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr (by linarith))
  let U : Set E := Metric.thickening ε A \ A
  have hU_meas : MeasurableSet U := (Metric.isOpen_thickening.sdiff hA).measurableSet
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hgm_cd : ContDiff ℝ 1 (gaussianMollify (tentFunc A ε) δ) :=
    contDiff_one_gaussianMollify (tentFunc_lipschitzWith A hε).continuous.measurable
      (fun y ↦ by
        rw [abs_of_nonneg (tentFunc_bounds A hε y).1]
        exact (tentFunc_bounds A hε y).2)
      hδ_pos
  have hgm_bounds : ∀ x : E,
      0 ≤ gaussianMollify (tentFunc A ε) δ x ∧ gaussianMollify (tentFunc A ε) δ x ≤ 1 := by
    intro x
    rw [gaussianMollify_def]
    refine ⟨integral_nonneg fun z ↦ (tentFunc_bounds A hε _).1, ?_⟩
    calc
      ∫ z : E, tentFunc A ε (x + δ • z) ∂(stdGaussian E)
        ≤ ∫ _ : E, (1 : ℝ) ∂(stdGaussian E) := by
          refine integral_mono_ae
            (Integrable.of_bound
              ((tentFunc_lipschitzWith A hε).continuous.measurable.comp
                (measurable_const.add (measurable_const_smul δ))).aestronglyMeasurable
              1 (Eventually.of_forall fun z ↦ by
                rw [Real.norm_of_nonneg (tentFunc_bounds A hε _).1]
                exact (tentFunc_bounds A hε _).2))
            (integrable_const 1)
            (Eventually.of_forall fun z ↦ (tentFunc_bounds A hε _).2)
      _ = 1 := by simp
  have hint_rhs : Integrable
      (fun x : E ↦ ‖gradient (gaussianMollify (tentFunc A ε) δ) x‖)
      (cauchyMeasure n β) := by
    refine Integrable.of_bound
      (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (hgm_cd.continuous_fderiv one_ne_zero)).norm).aestronglyMeasurable
      (1 / ε) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_gradient_gaussianMollify_le (tentFunc_lipschitzWith A hε)
      (fun y ↦ by
        rw [abs_of_nonneg (tentFunc_bounds A hε y).1]
        exact (tentFunc_bounds A hε y).2)
      hδ_pos hU_meas (tentFunc_line_deriv_le hA_ne hε) x).trans ?_
    rw [Real.coe_toNNReal (1 / ε) (div_nonneg zero_le_one hε.le)]
    have hle1 : ∫ z : E,
        U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δ • z) ∂(stdGaussian E) ≤ 1 := by
      calc
        ∫ z : E, U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δ • z) ∂(stdGaussian E)
          ≤ ∫ _ : E, (1 : ℝ) ∂(stdGaussian E) := by
            refine integral_mono_ae
              (Integrable.of_bound
                ((measurable_const.indicator hU_meas).comp
                  (measurable_const.add (measurable_const_smul _))).aestronglyMeasurable
                1 (Eventually.of_forall fun z ↦ by
                  rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
                  by_cases hz : x + δ • z ∈ U <;> simp [hz]))
              (integrable_const 1)
              (Eventually.of_forall fun z ↦ by
                by_cases hz : x + δ • z ∈ U <;> simp [hz])
        _ = 1 := by simp
    have hinv_nn : (0 : ℝ) ≤ 1 / ε := div_nonneg zero_le_one hε.le
    nlinarith
  have hpoinc := (poincare_cauchy_abs_le_sqrt hn (by linarith) hgm_cd hint_rhs).2
  refine hpoinc.trans (mul_le_mul_of_nonneg_left ?_ hc₀_pos.le)
  have hint_joint : Integrable (fun p : E × E ↦
      (1 / ε) * U.indicator (fun _ : E ↦ (1 : ℝ)) (p.1 + δ • p.2))
      ((cauchyMeasure n β).prod (stdGaussian E)) := by
    refine Integrable.of_bound
      (measurable_const.mul ((measurable_const.indicator hU_meas).comp
        (measurable_fst.add (measurable_const_smul _ |>.comp measurable_snd)))).aestronglyMeasurable
      (1 / ε) (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg zero_le_one hε.le)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
    have hind1 : U.indicator (fun _ : E ↦ (1 : ℝ)) (p.1 + δ • p.2) ≤ 1 := by
      by_cases hz : p.1 + δ • p.2 ∈ U <;> simp [hz]
    have hinv_nn : (0 : ℝ) ≤ 1 / ε := div_nonneg zero_le_one hε.le
    nlinarith
  calc
    ∫ x : E, ‖gradient (gaussianMollify (tentFunc A ε) δ) x‖ ∂(cauchyMeasure n β)
      ≤ ∫ x : E, ((1 / ε) * ∫ z : E,
          U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δ • z) ∂(stdGaussian E))
          ∂(cauchyMeasure n β) := by
        refine integral_mono_ae hint_rhs ?_ (Eventually.of_forall fun x ↦ ?_)
        · have heq : (fun x : E ↦ (1 / ε) * ∫ z : E,
              U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δ • z) ∂(stdGaussian E)) =
              fun x ↦ ∫ z : E, (1 / ε) * U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δ • z)
                ∂(stdGaussian E) := by
            ext x; rw [integral_const_mul]
          rw [heq]
          exact hint_joint.integral_prod_left
        · have hnb := norm_gradient_gaussianMollify_le (tentFunc_lipschitzWith A hε)
            (fun y ↦ by
              rw [abs_of_nonneg (tentFunc_bounds A hε y).1]
              exact (tentFunc_bounds A hε y).2)
            hδ_pos hU_meas (tentFunc_line_deriv_le hA_ne hε) x
          rwa [Real.coe_toNNReal (1 / ε) (div_nonneg zero_le_one hε.le)] at hnb
    _ = (1 / ε) * ∫ z : E,
          (∫ x : E, U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δ • z) ∂(cauchyMeasure n β))
          ∂(stdGaussian E) := by
        have heq : (fun x : E ↦ (1 / ε) * ∫ z : E,
            U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δ • z) ∂(stdGaussian E)) =
            fun x ↦ ∫ z : E, (1 / ε) * U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δ • z)
              ∂(stdGaussian E) := by
          ext x; rw [integral_const_mul]
        rw [heq, ← integral_prod _ hint_joint, integral_prod_symm _ hint_joint,
          ← integral_const_mul]
        congr 1; ext z; rw [integral_const_mul]

private lemma tentFunc_cauchyProd_outer_tendsto {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} (hβ : (n : ℝ) / 2 < β)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_meas : MeasurableSet U) :
    Tendsto (fun k : ℕ ↦ ∫ z : EuclideanSpace ℝ (Fin n),
      (∫ x : EuclideanSpace ℝ (Fin n),
        U.indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
          (x + (1 / ((k : ℝ) + 1)) • z) ∂(cauchyMeasure n β))
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))))
      atTop (𝓝 ((cauchyMeasure n β).real U)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let δseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hprob_β : IsProbabilityMeasure (cauchyMeasure n β) :=
    isProbabilityMeasure_cauchyMeasure hn hβ
  have h_rhs_g : (cauchyMeasure n β).real U =
      ∫ _ : E, (cauchyMeasure n β).real U ∂(stdGaussian E) := by simp
  rw [h_rhs_g]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
    (fun k ↦ ?_) (integrable_const 1)
    (fun k ↦ Eventually.of_forall fun z ↦ ?_)
    (Eventually.of_forall fun z ↦ tentFunc_cauchyMeasure_tendsto hn hβ hU_meas z)
  · have hmeas_p : Measurable (fun p : E × E ↦
        U.indicator (fun _ : E ↦ (1 : ℝ)) (p.2 + δseq k • p.1)) :=
      (measurable_const.indicator hU_meas).comp
        (measurable_snd.add ((measurable_const_smul (δseq k)).comp measurable_fst))
    exact (hmeas_p.stronglyMeasurable.integral_prod_right'
      (ν := cauchyMeasure n β)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    have hint_u : Integrable
        (fun x : E ↦ U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δseq k • z))
        (cauchyMeasure n β) :=
      Integrable.of_bound
        ((measurable_const.indicator hU_meas).comp
          (measurable_id.add measurable_const)).aestronglyMeasurable
        1 (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
          by_cases hx : x + δseq k • z ∈ U <;> simp [hx])
    calc
      ∫ x : E, U.indicator (fun _ : E ↦ (1 : ℝ)) (x + δseq k • z) ∂(cauchyMeasure n β)
        ≤ ∫ _ : E, (1 : ℝ) ∂(cauchyMeasure n β) :=
          integral_mono_ae hint_u (integrable_const (1 : ℝ))
            (Eventually.of_forall fun x ↦ by
              by_cases hx : x + δseq k • z ∈ U <;> simp [hx])
      _ = 1 := by
          rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

private lemma tentFunc_cauchyProd_bound {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : (n : ℝ) + 1 ≤ α)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsClosed A) (hA_ne : A.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        |tentFunc A ε q.1 - tentFunc A ε q.2| ∂(cauchyProdMeasure n α) ≤
      (Real.sqrt Real.pi / Real.sqrt (α - (n : ℝ))) *
        ((cauchyMeasure n (α - ((n : ℝ) + 1) / 2)).real (Metric.thickening ε A \ A) / ε) := by
  let β : ℝ := α - ((n : ℝ) + 1) / 2
  have hβ : (n : ℝ) / 2 < β := by dsimp [β]; linarith
  have hU_meas : MeasurableSet (Metric.thickening ε A \ A) :=
    (Metric.isOpen_thickening.sdiff hA).measurableSet
  have hlim_rhs : Tendsto (fun k : ℕ ↦
      (Real.sqrt Real.pi / Real.sqrt (α - (n : ℝ))) *
        ((1 / ε) * ∫ z : EuclideanSpace ℝ (Fin n),
          (∫ x : EuclideanSpace ℝ (Fin n),
            (Metric.thickening ε A \ A).indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
              (x + (1 / ((k : ℝ) + 1)) • z)
            ∂(cauchyMeasure n (α - ((n : ℝ) + 1) / 2)))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))))
      atTop
      (𝓝 ((Real.sqrt Real.pi / Real.sqrt (α - (n : ℝ))) *
        ((1 / ε) * (cauchyMeasure n (α - ((n : ℝ) + 1) / 2)).real
          (Metric.thickening ε A \ A)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.mul
      (tentFunc_cauchyProd_outer_tendsto hn hβ hU_meas))
  rw [show (cauchyMeasure n (α - ((n : ℝ) + 1) / 2)).real (Metric.thickening ε A \ A) / ε =
      (1 / ε) * (cauchyMeasure n (α - ((n : ℝ) + 1) / 2)).real (Metric.thickening ε A \ A) by
    ring]
  exact le_of_tendsto_of_tendsto (tentFunc_mollify_diff_tendsto hn hα hε) hlim_rhs
    (Eventually.of_forall fun k ↦ tentFunc_cauchyProd_step hn hα hA hA_ne hε k)

/-- **Corollary 9.1 (`\label{coroisopineqcauc}`, Eq. `\eqref{isopineqcauchy}`)**:
For `n ≥ 1`, `α ≥ n + 1`, `β = α - (n + 1) / 2`, and any closed set `A ⊂ ℝⁿ`,
`2 𝔪_{2n,α}(A × Aᶜ) ≤ (√π / √(α - n)) 𝔪_{n,β}⁺(A)`. -/
theorem isoperimetric_cauchy_prod {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : (n : ℝ) + 1 ≤ α)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsClosed A) :
    2 * cauchyProdMeasure n α (A ×ˢ Aᶜ) ≤
      ENNReal.ofReal (Real.sqrt Real.pi / Real.sqrt (α - (n : ℝ))) *
        outerPerimeter (cauchyMeasure n (α - ((n : ℝ) + 1) / 2)) A := by
  let E := EuclideanSpace ℝ (Fin n)
  let β : ℝ := α - ((n : ℝ) + 1) / 2
  have hβ : (n : ℝ) / 2 < β := by dsimp [β]; linarith
  have hprob_β : IsProbabilityMeasure (cauchyMeasure n β) :=
    isProbabilityMeasure_cauchyMeasure hn hβ
  have hprob_2n : IsProbabilityMeasure (cauchyProdMeasure n α) :=
    cauchyProdMeasure_isProbabilityMeasure hn (by linarith)
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · simp
  let c₀ : ℝ := Real.sqrt Real.pi / Real.sqrt (α - (n : ℝ))
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]
    exact div_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr (by linarith))
  have h_eps_tendsto :
      Tendsto (fun ε : ℝ ↦
        ∫ q : E × E, |tentFunc A ε q.1 - tentFunc A ε q.2| ∂(cauchyProdMeasure n α))
        (𝓝[>] (0 : ℝ))
        (𝓝 (2 * (cauchyProdMeasure n α).real (A ×ˢ Aᶜ))) := by
    have h_lim_eq : 2 * (cauchyProdMeasure n α).real (A ×ˢ Aᶜ) =
        ∫ q : E × E,
          |A.indicator (fun _ : E ↦ (1 : ℝ)) q.1 - A.indicator (fun _ : E ↦ (1 : ℝ)) q.2|
          ∂(cauchyProdMeasure n α) := by
      have hsplit : ∀ q : E × E,
          |A.indicator (fun _ : E ↦ (1 : ℝ)) q.1 - A.indicator (fun _ : E ↦ (1 : ℝ)) q.2| =
            (A ×ˢ Aᶜ).indicator (fun _ : E × E ↦ (1 : ℝ)) q +
              (Aᶜ ×ˢ A).indicator (fun _ : E × E ↦ (1 : ℝ)) q := by
        intro q
        by_cases h1 : q.1 ∈ A <;> by_cases h2 : q.2 ∈ A <;>
          simp [h1, h2]
      simp_rw [hsplit]
      rw [integral_add
        ((integrable_const (1 : ℝ)).indicator (hA.measurableSet.prod hA.measurableSet.compl))
        ((integrable_const (1 : ℝ)).indicator (hA.measurableSet.compl.prod hA.measurableSet)),
        integral_indicator (hA.measurableSet.prod hA.measurableSet.compl),
        integral_indicator (hA.measurableSet.compl.prod hA.measurableSet),
        setIntegral_const, setIntegral_const,
        smul_eq_mul, mul_one, smul_eq_mul, mul_one]
      have hsymm : (cauchyProdMeasure n α).real (Aᶜ ×ˢ A) =
          (cauchyProdMeasure n α).real (A ×ˢ Aᶜ) := by
        simp only [Measure.real]
        congr 1
        have hpre : Prod.swap ⁻¹' (A ×ˢ Aᶜ) = Aᶜ ×ˢ A := by ext ⟨x, y⟩; exact and_comm
        conv_rhs =>
          rw [← cauchyProdMeasure_swap α,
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
      ENNReal.ofReal (∫ q : E × E,
          |tentFunc A ε q.1 - tentFunc A ε q.2| ∂(cauchyProdMeasure n α)) ≤
        ENNReal.ofReal c₀ *
          ((cauchyMeasure n β (Metric.thickening ε A) - cauchyMeasure n β A) /
            ENNReal.ofReal ε) := by
    refine eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_
    have hdiff_meas : cauchyMeasure n β (Metric.thickening ε A) - cauchyMeasure n β A =
        cauchyMeasure n β (Metric.thickening ε A \ A) := by
      rw [← measure_sdiff (Metric.self_subset_thickening hε A) hA.measurableSet.nullMeasurableSet
        (measure_ne_top _ _)]
    have hquot_eq : (cauchyMeasure n β (Metric.thickening ε A) - cauchyMeasure n β A) /
        ENNReal.ofReal ε =
        ENNReal.ofReal ((cauchyMeasure n β).real (Metric.thickening ε A \ A) / ε) := by
      rw [hdiff_meas, Measure.real, ENNReal.ofReal_div_of_pos hε,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hquot_eq, ← ENNReal.ofReal_mul hc₀_pos.le]
    exact ENNReal.ofReal_le_ofReal (tentFunc_cauchyProd_bound hn hα hA hA_ne hε)
  have hlim_lhs :
      Filter.liminf (fun ε : ℝ ↦
        ENNReal.ofReal (∫ q : E × E,
          |tentFunc A ε q.1 - tentFunc A ε q.2| ∂(cauchyProdMeasure n α)))
        (𝓝[>] (0 : ℝ)) =
      2 * cauchyProdMeasure n α (A ×ˢ Aᶜ) := by
    have ht := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_eps_tendsto).liminf_eq
    simp only [Function.comp_def] at ht
    rw [ht, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hlim_rhs :
      Filter.liminf (fun ε : ℝ ↦
        ENNReal.ofReal c₀ *
          ((cauchyMeasure n β (Metric.thickening ε A) - cauchyMeasure n β A) /
            ENNReal.ofReal ε))
        (𝓝[>] (0 : ℝ)) =
      ENNReal.ofReal c₀ * outerPerimeter (cauchyMeasure n β) A := by
    rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top, outerPerimeter_def]
  calc
    2 * cauchyProdMeasure n α (A ×ˢ Aᶜ)
      = Filter.liminf (fun ε : ℝ ↦
          ENNReal.ofReal (∫ q : E × E,
            |tentFunc A ε q.1 - tentFunc A ε q.2| ∂(cauchyProdMeasure n α)))
          (𝓝[>] (0 : ℝ)) := hlim_lhs.symm
    _ ≤ Filter.liminf (fun ε : ℝ ↦
          ENNReal.ofReal c₀ *
            ((cauchyMeasure n β (Metric.thickening ε A) - cauchyMeasure n β A) /
              ENNReal.ofReal ε))
          (𝓝[>] (0 : ℝ)) := Filter.liminf_le_liminf h_enn_le
    _ = ENNReal.ofReal c₀ * outerPerimeter (cauchyMeasure n β) A := hlim_rhs

/-- **Lemma 9.2 (`\label{lemmaboundcauchy}`, Eq. `\eqref{boundcauchymeas}`)**:
The comparison constant `d_{n,α} = Γ(α - n / 2)² / (Γ(α - n) Γ(α))` between `𝔪_{2n,α}` and
`𝔪_{n,α} ⊗ 𝔪_{n,α}`. -/
noncomputable def cauchyComparisonConst (n : ℕ) (α : ℝ) : ℝ :=
  Real.Gamma (α - (n : ℝ) / 2) ^ 2 / (Real.Gamma (α - (n : ℝ)) * Real.Gamma α)

/-- Positivity of `d_{n,α}` for `α > n`. -/
theorem cauchyComparisonConst_pos {n : ℕ} {α : ℝ} (hα : (n : ℝ) < α) :
    0 < cauchyComparisonConst n α := by
  have hα0 : 0 < α := lt_of_le_of_lt (by positivity) hα
  have hα2 : 0 < α - (n : ℝ) / 2 := by linarith
  have hαn : 0 < α - (n : ℝ) := by linarith
  exact div_pos (pow_pos (Real.Gamma_pos_of_pos hα2) 2)
    (mul_pos (Real.Gamma_pos_of_pos hαn) (Real.Gamma_pos_of_pos hα0))

/-- Lower bound `d_{n,α} ≥ 1 / 2` for `α ≥ max (n + 1) n²` (**Lemma 9.2**,
Eq. `\eqref{boundratiogamma}`). -/
theorem cauchyComparisonConst_ge_half {n : ℕ} {α : ℝ}
    (hα : max ((n : ℝ) + 1) ((n : ℝ) ^ 2) ≤ α) :
    (1 / 2 : ℝ) ≤ cauchyComparisonConst n α :=
  cauchy_gamma_ratio_ge_half ((le_max_left _ _).trans hα) ((le_max_right _ _).trans hα)

/-- **Lemma 9.2 (`\label{lemmaboundcauchy}`, Eq. `\eqref{boundcauchymeas}`)**:
For `n ≥ 1` and `α ≥ n + 1`, `𝔪_{2n,α} ≥ d_{n,α} (𝔪_{n,α} ⊗ 𝔪_{n,α})`. -/
theorem cauchyProdMeasure_ge_mul_prod {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : (n : ℝ) + 1 ≤ α)
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
    ENNReal.ofReal (cauchyComparisonConst n α) *
        ((cauchyMeasure n α).prod (cauchyMeasure n α) S) ≤
      cauchyProdMeasure n α S := by
  let E := EuclideanSpace ℝ (Fin n)
  have hα_half : (n : ℝ) / 2 < α := by linarith
  have hα_pos : 0 < α := by linarith
  have hprob_n : IsProbabilityMeasure (cauchyMeasure n α) :=
    isProbabilityMeasure_cauchyMeasure hn hα_half
  have hprod_eq : (cauchyMeasure n α).prod (cauchyMeasure n α) =
      volume.withDensity (fun q : E × E ↦
        ENNReal.ofReal (cauchyDensity n α q.1 * cauchyDensity n α q.2)) := by
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.prod_prod, withDensity_apply _ (hA.prod hB)]
    rw [cauchyMeasure_def]
    rw [withDensity_apply _ hA, withDensity_apply _ hB]
    have hm1 : Measurable (fun x : E ↦ ENNReal.ofReal (cauchyDensity n α x)) := by
      simp_rw [cauchyDensity_def]
      fun_prop
    have hprod_fun : (fun q : E × E ↦
        ENNReal.ofReal (cauchyDensity n α q.1 * cauchyDensity n α q.2)) =
        fun q : E × E ↦ ENNReal.ofReal (cauchyDensity n α q.1) *
          ENNReal.ofReal (cauchyDensity n α q.2) := by
      ext q
      exact ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (cauchyNormalizingConst_pos hα_half).le)
        (Real.rpow_pos_of_pos (by positivity) _).le)
    rw [hprod_fun, Measure.volume_eq_prod,
      ← lintegral_indicator hA, ← lintegral_indicator hB, ← lintegral_indicator (hA.prod hB)]
    have hind_prod : ∀ q : E × E,
        (A ×ˢ B).indicator (fun q ↦ ENNReal.ofReal (cauchyDensity n α q.1) *
          ENNReal.ofReal (cauchyDensity n α q.2)) q =
        A.indicator (fun x ↦ ENNReal.ofReal (cauchyDensity n α x)) q.1 *
          B.indicator (fun y ↦ ENNReal.ofReal (cauchyDensity n α y)) q.2 := by
      intro ⟨x, y⟩
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy]
    rw [show (fun a : E × E ↦ (A ×ˢ B).indicator (fun q ↦ ENNReal.ofReal (cauchyDensity n α q.1) *
          ENNReal.ofReal (cauchyDensity n α q.2)) a) =
        fun q : E × E ↦ A.indicator (fun x ↦ ENNReal.ofReal (cauchyDensity n α x)) q.1 *
          B.indicator (fun y ↦ ENNReal.ofReal (cauchyDensity n α y)) q.2 from funext hind_prod]
    exact (lintegral_prod_mul (μ := volume) (ν := volume)
      (hm1.indicator hA).aemeasurable (hm1.indicator hB).aemeasurable).symm
  rw [hprod_eq, withDensity_apply _ hS]
  rw [cauchyProdMeasure_def]
  rw [withDensity_apply _ hS, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hS fun q _ ↦ ?_
  have hd_nonneg : 0 ≤ cauchyComparisonConst n α :=
    (cauchyComparisonConst_pos (by linarith)).le
  have hdens_prod_nonneg : 0 ≤ cauchyDensity n α q.1 * cauchyDensity n α q.2 := by
    rw [cauchyDensity_def, cauchyDensity_def]
    exact mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (cauchyNormalizingConst_pos hα_half).le)
        (Real.rpow_pos_of_pos (by positivity) _).le)
      (mul_nonneg (inv_nonneg.mpr (cauchyNormalizingConst_pos hα_half).le)
        (Real.rpow_pos_of_pos (by positivity) _).le)
  rw [← ENNReal.ofReal_mul hd_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hconst_id : cauchyComparisonConst n α *
      ((cauchyNormalizingConst n α)⁻¹ * (cauchyNormalizingConst n α)⁻¹) =
      (cauchyNormalizingConst (2 * n) α)⁻¹ := by
    rw [cauchyNormalizingConst_prod]
    unfold cauchyComparisonConst
    rw [cauchyNormalizingConst_def]
    have hpi_sq : (Real.pi ^ ((n : ℝ) / 2)) ^ 2 = Real.pi ^ n := by
      rw [← Real.rpow_natCast (Real.pi ^ ((n : ℝ) / 2)) 2,
        ← Real.rpow_mul Real.pi_pos.le, Nat.cast_ofNat]
      have h2 : (n : ℝ) / 2 * 2 = (n : ℝ) := by ring
      rw [h2, Real.rpow_natCast]
    have hpi_ne : Real.pi ^ n ≠ 0 := pow_ne_zero n Real.pi_ne_zero
    have hg1 : Real.Gamma (α - (n : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hg2 : Real.Gamma (α - (n : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hg3 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα_pos).ne'
    have hsq : (Real.pi ^ ((n : ℝ) / 2) * (Real.Gamma (α - (n : ℝ) / 2) / Real.Gamma α))⁻¹ *
        (Real.pi ^ ((n : ℝ) / 2) * (Real.Gamma (α - (n : ℝ) / 2) / Real.Gamma α))⁻¹ =
        ((Real.pi ^ ((n : ℝ) / 2)) ^ 2 *
          (Real.Gamma (α - (n : ℝ) / 2) / Real.Gamma α) ^ 2)⁻¹ := by
      rw [← mul_inv, sq, sq]; ring
    rw [hsq, hpi_sq]
    field_simp [hpi_ne, hg1, hg2, hg3]
    exact div_self (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hrpow_prod : (1 + ‖q.1‖ ^ 2) ^ (-α) * (1 + ‖q.2‖ ^ 2) ^ (-α) ≤
      (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) ^ (-α) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    nlinarith [sq_nonneg ‖q.1‖, sq_nonneg ‖q.2‖]
  calc
    cauchyComparisonConst n α * (cauchyDensity n α q.1 * cauchyDensity n α q.2)
      = (cauchyComparisonConst n α *
          ((cauchyNormalizingConst n α)⁻¹ * (cauchyNormalizingConst n α)⁻¹)) *
          ((1 + ‖q.1‖ ^ 2) ^ (-α) * (1 + ‖q.2‖ ^ 2) ^ (-α)) := by
          rw [cauchyDensity_def, cauchyDensity_def]; ring
    _ = (cauchyNormalizingConst (2 * n) α)⁻¹ *
          ((1 + ‖q.1‖ ^ 2) ^ (-α) * (1 + ‖q.2‖ ^ 2) ^ (-α)) := by
          rw [hconst_id]
    _ ≤ (cauchyNormalizingConst (2 * n) α)⁻¹ *
          (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) ^ (-α) :=
          mul_le_mul_of_nonneg_left hrpow_prod
            (inv_nonneg.mpr (cauchyNormalizingConst_pos (by push_cast; linarith)).le)

/-- **Corollary 2.4**: Isoperimetric constant
`c = (d_{n,β*} / √π) √(2 β)` where `β* = β + (n + 1) / 2`. -/
noncomputable def cauchyIsoperimetricConst (n : ℕ) (β : ℝ) : ℝ :=
  cauchyComparisonConst n (β + ((n : ℝ) + 1) / 2) / Real.sqrt Real.pi * Real.sqrt (2 * β)

/-- Lower bound `c ≥ (1 / √(2π)) √β` for `β ≥ n²` (**Corollary 2.4**). -/
theorem cauchyIsoperimetricConst_ge {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : (n : ℝ) ^ 2 ≤ β) :
    (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt β ≤ cauchyIsoperimetricConst n β := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hβ_pos : 0 < β := by nlinarith
  have hd : (1 / 2 : ℝ) ≤ cauchyComparisonConst n (β + ((n : ℝ) + 1) / 2) := by
    refine cauchyComparisonConst_ge_half (max_le ?_ ?_)
    · nlinarith
    · linarith
  have hsqrt2 : Real.sqrt (2 * β) = Real.sqrt 2 * Real.sqrt β :=
    Real.sqrt_mul zero_le_two β
  have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two Real.pi
  dsimp [cauchyIsoperimetricConst]
  calc
    (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt β
      = ((1 / 2 : ℝ) / Real.sqrt Real.pi) * (Real.sqrt 2 * Real.sqrt β) := by
          rw [hsqrt2pi]
          have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
          have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
          have hsp : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
          field_simp [hs2, hsp]
          linarith
    _ = ((1 / 2 : ℝ) / Real.sqrt Real.pi) * Real.sqrt (2 * β) := by rw [← hsqrt2]
    _ ≤ (cauchyComparisonConst n (β + ((n : ℝ) + 1) / 2) / Real.sqrt Real.pi) *
          Real.sqrt (2 * β) := by
          gcongr

/-- **Corollary 2.4 (`\label{corisopercauchymeasure}`, unsimplified constant)**:
For all `n ≥ 1`, `β ≥ (n + 1) / 2`, `β* = β + (n + 1) / 2`, and any Borel set `A ⊂ ℝⁿ`,
`𝔪_{n,β}⁺(A) ≥ (2 d_{n,β*} / √π) √(β* - n) · 𝔪_{n,β*}(A) (1 - 𝔪_{n,β*}(A))`. -/
theorem isoperimetric_cauchy_exact {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} (hβ : ((n : ℝ) + 1) / 2 ≤ β)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    ENNReal.ofReal
        ((2 * cauchyComparisonConst n (β + ((n : ℝ) + 1) / 2) / Real.sqrt Real.pi) *
          Real.sqrt (β + ((n : ℝ) + 1) / 2 - (n : ℝ))) *
        (cauchyMeasure n (β + ((n : ℝ) + 1) / 2) A *
          (1 - cauchyMeasure n (β + ((n : ℝ) + 1) / 2) A)) ≤
      outerPerimeter (cauchyMeasure n β) A := by
  let E := EuclideanSpace ℝ (Fin n)
  let α : ℝ := β + ((n : ℝ) + 1) / 2
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hβ_half : (n : ℝ) / 2 < β := by linarith
  have hα : (n : ℝ) + 1 ≤ α := by dsimp [α]; linarith
  have hprob_β : IsProbabilityMeasure (cauchyMeasure n β) :=
    isProbabilityMeasure_cauchyMeasure hn hβ_half
  have hprob_α : IsProbabilityMeasure (cauchyMeasure n α) :=
    isProbabilityMeasure_cauchyMeasure hn (by linarith)
  have hcl : MeasurableSet (closure A) := isClosed_closure.measurableSet
  by_cases hnull : cauchyMeasure n β (closure A \ A) = 0
  · have hcauchy_dens_pos : ∀ x : E, 0 < cauchyDensity n β x := fun x ↦
      mul_pos (inv_pos.mpr (cauchyNormalizingConst_pos hβ_half))
        (Real.rpow_pos_of_pos (by positivity) _)
    have hvol_null : volume (closure A \ A) = 0 := by
      rw [cauchyMeasure_def] at hnull
      rw [withDensity_apply _ (MeasurableSet.diff hcl hA),
        setLIntegral_eq_zero_iff' (MeasurableSet.diff hcl hA)
          (by simp_rw [cauchyDensity_def]; fun_prop)] at hnull
      exact measure_mono_null (fun x hx ↦ not_not.mpr hx) (ae_iff.mp (by
        filter_upwards [hnull] with x hx hmem
        exact (ENNReal.ofReal_pos.mpr (hcauchy_dens_pos x)).ne' (hx hmem)))
    have hnull_α : cauchyMeasure n α (closure A \ A) = 0 := by
      rw [cauchyMeasure_def]
      rw [withDensity_apply _ (MeasurableSet.diff hcl hA)]
      exact setLIntegral_measure_zero _ _ hvol_null
    have hmeas_α_eq : cauchyMeasure n α (closure A) = cauchyMeasure n α A := by
      rw [← measure_sdiff_null hnull_α, sdiff_sdiff_cancel_left subset_closure]
    have hmeas_β_eq : cauchyMeasure n β (closure A) = cauchyMeasure n β A := by
      rw [← measure_sdiff_null hnull, sdiff_sdiff_cancel_left subset_closure]
    have hperim_eq : outerPerimeter (cauchyMeasure n β) (closure A) =
        outerPerimeter (cauchyMeasure n β) A := by
      rw [outerPerimeter_def, outerPerimeter_def]
      congr 1
      ext ε
      have hth : Metric.thickening ε (closure A) = Metric.thickening ε A := by
        ext x
        simp [Metric.thickening, Metric.infEDist_closure]
      rw [hth, hmeas_β_eq]
    rw [← hmeas_α_eq, ← hperim_eq]
    have h1 := isoperimetric_cauchy_prod hn hα (A := closure A) isClosed_closure
    have hβ_sub : α - ((n : ℝ) + 1) / 2 = β := by dsimp [α]; ring
    rw [hβ_sub] at h1
    have h2 := cauchyProdMeasure_ge_mul_prod hn hα
      (MeasurableSet.prod hcl (MeasurableSet.compl hcl))
    have h3 : ((cauchyMeasure n α).prod (cauchyMeasure n α)) (closure A ×ˢ (closure A)ᶜ) =
        cauchyMeasure n α (closure A) * (1 - cauchyMeasure n α (closure A)) := by
      rw [Measure.prod_prod, prob_compl_eq_one_sub hcl]
    rw [h3] at h2
    have hsp_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hsan_pos : 0 < Real.sqrt (α - (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
    have hd_nonneg : 0 ≤ cauchyComparisonConst n α :=
      (cauchyComparisonConst_pos (by linarith)).le
    have hinv_id : ENNReal.ofReal (Real.sqrt (α - (n : ℝ)) / Real.sqrt Real.pi) *
        ENNReal.ofReal (Real.sqrt Real.pi / Real.sqrt (α - (n : ℝ))) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have h1_real : (Real.sqrt (α - (n : ℝ)) / Real.sqrt Real.pi) *
          (Real.sqrt Real.pi / Real.sqrt (α - (n : ℝ))) = 1 := by
        field_simp [hsp_pos.ne', hsan_pos.ne']
      rw [h1_real, ENNReal.ofReal_one]
    calc
      ENNReal.ofReal
          ((2 * cauchyComparisonConst n α / Real.sqrt Real.pi) *
            Real.sqrt (α - (n : ℝ))) *
          (cauchyMeasure n α (closure A) * (1 - cauchyMeasure n α (closure A)))
        = ENNReal.ofReal (Real.sqrt (α - (n : ℝ)) / Real.sqrt Real.pi) *
            (2 * (ENNReal.ofReal (cauchyComparisonConst n α) *
              (cauchyMeasure n α (closure A) * (1 - cauchyMeasure n α (closure A))))) := by
            have hconst_rew : (2 * cauchyComparisonConst n α / Real.sqrt Real.pi) *
                Real.sqrt (α - (n : ℝ)) =
                (Real.sqrt (α - (n : ℝ)) / Real.sqrt Real.pi) *
                  (2 * cauchyComparisonConst n α) := by ring
            rw [hconst_rew, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
              ENNReal.ofReal_ofNat]
            ring
      _ ≤ ENNReal.ofReal (Real.sqrt (α - (n : ℝ)) / Real.sqrt Real.pi) *
            (2 * cauchyProdMeasure n α (closure A ×ˢ (closure A)ᶜ)) := by
            gcongr
      _ ≤ ENNReal.ofReal (Real.sqrt (α - (n : ℝ)) / Real.sqrt Real.pi) *
            (ENNReal.ofReal (Real.sqrt Real.pi / Real.sqrt (α - (n : ℝ))) *
              outerPerimeter (cauchyMeasure n β) (closure A)) := by
            gcongr
      _ = outerPerimeter (cauchyMeasure n β) (closure A) := by
            rw [← mul_assoc, hinv_id, one_mul]
  · have hpos_diff : 0 < cauchyMeasure n β (closure A \ A) := pos_iff_ne_zero.mpr hnull
    have htop_perim : outerPerimeter (cauchyMeasure n β) A = ⊤ := by
      rw [outerPerimeter_def, eq_top_iff]
      have h_ge : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          cauchyMeasure n β (closure A \ A) / ENNReal.ofReal ε ≤
            (cauchyMeasure n β (Metric.thickening ε A) - cauchyMeasure n β A) /
              ENNReal.ofReal ε := by
        refine eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_
        refine ENNReal.div_le_div_right ?_ _
        have hsub_th : closure A ⊆ Metric.thickening ε A := by
          intro x hx
          rw [Metric.mem_thickening_iff]
          exact Metric.mem_closure_iff.mp hx ε hε
        rw [← measure_sdiff (Metric.self_subset_thickening hε A)
          (MeasurableSet.nullMeasurableSet hA) (measure_ne_top _ _)]
        exact measure_mono (Set.sdiff_subset_sdiff_left hsub_th)
      have hlim_top : Tendsto (fun ε : ℝ ↦
          cauchyMeasure n β (closure A \ A) / ENNReal.ofReal ε) (𝓝[>] (0 : ℝ)) (𝓝 ⊤) := by
        rw [ENNReal.tendsto_nhds_top_iff_nnreal]
        intro b
        have hc_ne_top : cauchyMeasure n β (closure A \ A) ≠ ⊤ := measure_ne_top _ _
        let c_real : ℝ := (cauchyMeasure n β (closure A \ A)).toReal
        have hc_pos : 0 < c_real := ENNReal.toReal_pos hpos_diff.ne' hc_ne_top
        let δ₀ : ℝ := c_real / ((b : ℝ) + 1)
        have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
        filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
        have hlt_real : (b : ℝ) < c_real / ε := by
          rw [lt_div_iff₀ hε.1]
          have h1 : ε * ((b : ℝ) + 1) < c_real := (lt_div_iff₀ (by positivity)).mp hε.2
          nlinarith [hε.1]
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hc_ne_top,
          ← ENNReal.ofReal_div_of_pos hε.1]
        exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hc_pos hε.1)).mpr hlt_real
      calc
        ⊤ = Filter.liminf (fun ε : ℝ ↦
              cauchyMeasure n β (closure A \ A) / ENNReal.ofReal ε) (𝓝[>] (0 : ℝ)) :=
            hlim_top.liminf_eq.symm
        _ ≤ Filter.liminf (fun ε : ℝ ↦
              (cauchyMeasure n β (Metric.thickening ε A) - cauchyMeasure n β A) /
                ENNReal.ofReal ε) (𝓝[>] (0 : ℝ)) :=
            Filter.liminf_le_liminf h_ge
    rw [htop_perim]
    exact le_top

/-- **Corollary 2.4 (`\label{corisopercauchymeasure}`, Eq. `\eqref{isopineqcauc}`)**:
For `n ≥ 1`, `β ≥ max ((n + 1) / 2) (n - 1)` (which covers all `β ≥ (n + 1) / 2` for `n ≤ 3`
and the full `β ≥ n²` regime for all `n ≥ 1`), `β* = β + (n + 1) / 2`, and any Borel set
`A ⊂ ℝⁿ`, `𝔪_{n,β}⁺(A) ≥ c · 𝔪_{n,β*}(A) (1 - 𝔪_{n,β*}(A))` with
`c = (d_{n,β*} / √π) √(2β)`. -/
theorem isoperimetric_cauchy {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} (hβ : max (((n : ℝ) + 1) / 2) ((n : ℝ) - 1) ≤ β)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    ENNReal.ofReal (cauchyIsoperimetricConst n β) *
        (cauchyMeasure n (β + ((n : ℝ) + 1) / 2) A *
          (1 - cauchyMeasure n (β + ((n : ℝ) + 1) / 2) A)) ≤
      outerPerimeter (cauchyMeasure n β) A := by
  have hβ1 : ((n : ℝ) + 1) / 2 ≤ β := (le_max_left _ _).trans hβ
  have hβ2 : (n : ℝ) - 1 ≤ β := (le_max_right _ _).trans hβ
  have h_exact := isoperimetric_cauchy_exact hn hβ1 hA
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hβ_pos : 0 < β := by linarith
  have hα_sub_n : β / 2 ≤ β + ((n : ℝ) + 1) / 2 - (n : ℝ) := by linarith
  have hd_nonneg : 0 ≤ cauchyComparisonConst n (β + ((n : ℝ) + 1) / 2) :=
    (cauchyComparisonConst_pos (by linarith)).le
  have hconst_le : cauchyIsoperimetricConst n β ≤
      (2 * cauchyComparisonConst n (β + ((n : ℝ) + 1) / 2) / Real.sqrt Real.pi) *
        Real.sqrt (β + ((n : ℝ) + 1) / 2 - (n : ℝ)) := by
    dsimp [cauchyIsoperimetricConst]
    have hsqrt_le : Real.sqrt (2 * β) ≤ 2 * Real.sqrt (β + ((n : ℝ) + 1) / 2 - (n : ℝ)) := by
      calc
        Real.sqrt (2 * β) = Real.sqrt (4 * (β / 2)) := by ring_nf
        _ = 2 * Real.sqrt (β / 2) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq zero_le_two]
        _ ≤ 2 * Real.sqrt (β + ((n : ℝ) + 1) / 2 - (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hα_sub_n) zero_le_two
    calc
      cauchyComparisonConst n (β + ((n : ℝ) + 1) / 2) / Real.sqrt Real.pi * Real.sqrt (2 * β)
        ≤ cauchyComparisonConst n (β + ((n : ℝ) + 1) / 2) / Real.sqrt Real.pi *
            (2 * Real.sqrt (β + ((n : ℝ) + 1) / 2 - (n : ℝ))) := by gcongr
      _ = (2 * cauchyComparisonConst n (β + ((n : ℝ) + 1) / 2) / Real.sqrt Real.pi) *
            Real.sqrt (β + ((n : ℝ) + 1) / 2 - (n : ℝ)) := by ring
  calc
    ENNReal.ofReal (cauchyIsoperimetricConst n β) *
        (cauchyMeasure n (β + ((n : ℝ) + 1) / 2) A *
          (1 - cauchyMeasure n (β + ((n : ℝ) + 1) / 2) A))
      ≤ ENNReal.ofReal
          ((2 * cauchyComparisonConst n (β + ((n : ℝ) + 1) / 2) / Real.sqrt Real.pi) *
            Real.sqrt (β + ((n : ℝ) + 1) / 2 - (n : ℝ))) *
          (cauchyMeasure n (β + ((n : ℝ) + 1) / 2) A *
            (1 - cauchyMeasure n (β + ((n : ℝ) + 1) / 2) A)) := by gcongr
    _ ≤ outerPerimeter (cauchyMeasure n β) A := h_exact

/-- **Corollary 2.4 (`\label{corisopercauchymeasure}`, large-`β` regime)**:
For `n ≥ 1`, `β ≥ n²`, `β* = β + (n + 1) / 2`, and any Borel set `A ⊂ ℝⁿ`,
`𝔪_{n,β}⁺(A) ≥ (1 / √(2π)) √β · 𝔪_{n,β*}(A) (1 - 𝔪_{n,β*}(A))`. -/
theorem isoperimetric_cauchy_of_sq {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} (hβ : (n : ℝ) ^ 2 ≤ β)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt β) *
        (cauchyMeasure n (β + ((n : ℝ) + 1) / 2) A *
          (1 - cauchyMeasure n (β + ((n : ℝ) + 1) / 2) A)) ≤
      outerPerimeter (cauchyMeasure n β) A := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hβ_max : max (((n : ℝ) + 1) / 2) ((n : ℝ) - 1) ≤ β := by
    refine max_le ?_ ?_ <;> nlinarith
  calc
    ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt β) *
        (cauchyMeasure n (β + ((n : ℝ) + 1) / 2) A *
          (1 - cauchyMeasure n (β + ((n : ℝ) + 1) / 2) A))
      ≤ ENNReal.ofReal (cauchyIsoperimetricConst n β) *
          (cauchyMeasure n (β + ((n : ℝ) + 1) / 2) A *
            (1 - cauchyMeasure n (β + ((n : ℝ) + 1) / 2) A)) := by
          gcongr
          exact cauchyIsoperimetricConst_ge hn hβ
    _ ≤ outerPerimeter (cauchyMeasure n β) A := isoperimetric_cauchy hn hβ_max hA

/-- Exact parameter characterization for the algebraic step `β - (n - 1) / 2 ≥ β / 2`
(`main.tex:1728`) in the proof of Corollary 2.4. -/
theorem cauchy_alpha_sub_n_ge_half_beta_iff (n : ℕ) (β : ℝ) :
    β / 2 ≤ β - ((n : ℝ) - 1) / 2 ↔ (n : ℝ) - 1 ≤ β := by
  constructor <;> intro h <;> linarith

/-- Counterexample (`n = 4, β = 5 / 2`) showing that the algebraic bound
`α - n = β - (n - 1) / 2 ≥ β / 2` (`main.tex:1728`) does not hold throughout `β ≥ (n + 1) / 2`
when `n ≥ 4` and `(n + 1) / 2 ≤ β < n - 1`. -/
theorem not_cauchy_alpha_sub_n_ge_half_beta :
    ¬ (∀ n : ℕ, 1 ≤ n → ∀ β : ℝ, ((n : ℝ) + 1) / 2 ≤ β →
      β / 2 ≤ β - ((n : ℝ) - 1) / 2) := by
  intro h
  have h4 := h 4 (by decide) (5 / 2 : ℝ) (by norm_num)
  norm_num at h4

/-- Disproof of the displayed inequality `(1 / √π) √(β / 2) > (1 / 2) √β` on `main.tex:1735`
for every `β > 0` (including `n = 1, β = 1 ≥ n²`); the bound `c ≥ (1 / √(2π)) √β` stated in
Corollary 2.4 (`main.tex:454`) holds via `cauchyIsoperimetricConst_ge` and
`isoperimetric_cauchy_of_sq`. -/
theorem not_cauchy_large_beta_const_gt_half_sqrt {β : ℝ} (hβ : 0 < β) :
    ¬ ((1 / 2 : ℝ) * Real.sqrt β < (1 / Real.sqrt Real.pi) * Real.sqrt (β / 2)) := by
  rw [not_lt]
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hrew : (1 / Real.sqrt Real.pi) * Real.sqrt (β / 2) =
      (1 / (Real.sqrt 2 * Real.sqrt Real.pi)) * Real.sqrt β := by
    rw [Real.sqrt_div hβ.le]
    field_simp [hsp.ne', hs2.ne']
  rw [hrew]
  refine mul_le_mul_of_nonneg_right ?_ hsβ.le
  rw [div_le_div_iff₀ (mul_pos hs2 hsp) zero_lt_two, one_mul, one_mul]
  have hsq : (2 : ℝ) ^ 2 < (Real.sqrt 2 * Real.sqrt Real.pi) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt Real.pi_pos.le]
    linarith [Real.pi_gt_three]
  nlinarith [mul_pos hs2 hsp]

end Papers.arxiv_2311_03506
