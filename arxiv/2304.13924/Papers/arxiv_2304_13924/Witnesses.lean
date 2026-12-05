module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Liu, Zhihai Zhang, "Solving
   Data-Driven Newsvendor Pricing Problems with Decision-Dependent Effect", arXiv:2304.13924
   (v1), https://arxiv.org/abs/2304.13924. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13924.NewsvendorModel
public import Papers.arxiv_2304_13924.NonconvexConvergence
public import Papers.arxiv_2304_13924.StronglyConvexConvergence

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additional Intended-Domain Joint Non-Vacuity Witnesses

Provides explicit, non-degenerate, unconditional joint-hypothesis witnesses for:
- `nmipFeasible` and `nmip_equiv_knnApproxObj` (`eq::NMIP-model`, `eq::weight-KNN`),
- `IsArmijoBacktrackingStep` and `converge_stationary_armijo_of_lipschitzGrad`
  (`prop::converge-stationary-armijo`, `algo::armijo`),
- `diminishing_step_liminf_le_pdf_bound` (`prop::converge-stationary`), and
- `price_adj_convergence_unified`, `dist_opt_bound`, `strconv_dist_stable`, and
  `stable_opt_distance` (`coro::price-adj-converge`, `coro::dist-opt`, `theo::strconv-dist-stable`,
  `lem::stable-opt-distance`).
-/

public section

open MeasureTheory Set Filter Finset BigOperators
open scoped InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2304_13924

private lemma prod2_dist_eq (a₁ a₂ : ℝ) :
    dist (WithLp.toLp 2 (a₁, (0 : EuclideanSpace ℝ (Fin 1))))
      (WithLp.toLp 2 (a₂, (0 : EuclideanSpace ℝ (Fin 1)))) = |a₁ - a₂| := by
  rw [WithLp.prod_dist_eq_of_L2]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma hasFDerivAt_innerSL_real_w {f : ℝ → ℝ} {g x : ℝ}
    (hf : HasDerivAt f g x) : HasFDerivAt f (innerSL ℝ g) x := by
  refine hf.hasFDerivAt.congr_fderiv ?_
  exact ContinuousLinearMap.ext fun h ↦ by simp [mul_comm]

/-- Joint non-vacuity witness for `nmipFeasible`, `isKNN`, and `nmip_equiv_knnApproxObj`
(`eq::NMIP-model`): a concrete 3-sample (`N = 3`, `k = 2`) newsvendor instance with tie-free
distances where samples `0` and `1` are the unique 2-nearest neighbors and the NMIP maximum
equals `2 * apprNewsvendorObj`. -/
theorem witness_nmip_equiv_knnApproxObj :
    let pSample : Fin 3 → ℝ := ![1, 3, 10]
    let zSample : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let dSample : Fin 3 → ℝ := ![2, 4, 1]
    let xS : Fin 3 → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) :=
      fun j ↦ WithLp.toLp 2 (pSample j, zSample j)
    let u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) := WithLp.toLp 2 (2, 0)
    (knnSet xS 2 u).card = 2 ∧
    ∃ x y : Fin 3 → ℝ,
      nmipFeasible pSample zSample dSample 2 100 2 3 0 x y ∧
      nmipObjective 1 0 2 3 x y =
        (2 : ℝ) * apprNewsvendorObj 1 0 (knnWeight xS 2 u) dSample 2 3 := by
  intro pSample zSample dSample xS u
  have hdist0 : dist (xS 0) u = 1 := by
    change dist (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))))
      (WithLp.toLp 2 ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))) = 1
    rw [prod2_dist_eq]; norm_num
  have hdist1 : dist (xS 1) u = 1 := by
    change dist (WithLp.toLp 2 ((3 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))))
      (WithLp.toLp 2 ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))) = 1
    rw [prod2_dist_eq]; norm_num
  have hdist2 : dist (xS 2) u = 8 := by
    change dist (WithLp.toLp 2 ((10 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))))
      (WithLp.toLp 2 ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))) = 8
    rw [prod2_dist_eq]; norm_num
  have hk0 : isKNN xS 2 u 0 := by
    rw [isKNN_iff]
    have hsub : (Finset.univ.filter fun j : Fin 3 ↦
        j ≠ 0 ∧ dist (xS j) u < dist (xS 0) u) = ∅ := by
      ext j
      fin_cases j <;> simp [hdist0, hdist1, hdist2]
    rw [hsub, Finset.card_empty]
    omega
  have hk1 : isKNN xS 2 u 1 := by
    rw [isKNN_iff]
    have hsub : (Finset.univ.filter fun j : Fin 3 ↦
        j ≠ 1 ∧ dist (xS j) u < dist (xS 1) u) = ∅ := by
      ext j
      fin_cases j <;> simp [hdist0, hdist1, hdist2]
    rw [hsub, Finset.card_empty]
    omega
  have hk2 : ¬ isKNN xS 2 u 2 := by
    rw [isKNN_iff]
    have hsub : (Finset.univ.filter fun j : Fin 3 ↦
        j ≠ 2 ∧ dist (xS j) u < dist (xS 2) u) = {0, 1} := by
      ext j
      fin_cases j <;> simp [hdist0, hdist1, hdist2]
    rw [hsub]
    decide
  have hset : knnSet xS 2 u = {0, 1} := by
    ext j
    rw [mem_knnSet_iff]
    fin_cases j
    · exact iff_of_true hk0 (by decide)
    · exact iff_of_true hk1 (by decide)
    · exact iff_of_false hk2 (by decide)
  have hcard : (knnSet xS 2 u).card = 2 := by
    rw [hset]
    decide
  refine ⟨hcard, ?_⟩
  refine (nmip_equiv_knnApproxObj pSample zSample dSample (0 : EuclideanSpace ℝ (Fin 1))
    (by norm_num : (0 : ℝ) ≤ 2) (by omega : 0 < 2) hcard ?_ ?_).2
  · intro i j hi hj
    have hi' : i = 0 ∨ i = 1 := by
      have hm : i ∈ knnSet xS 2 u := mem_knnSet_iff.mpr hi
      rw [hset] at hm
      simpa using hm
    have hj' : j = 2 := by
      fin_cases j
      · exact absurd hk0 hj
      · exact absurd hk1 hj
      · rfl
    subst hj'
    rcases hi' with rfl | rfl <;> norm_num [pSample, zSample]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [pSample, zSample]

/-- Joint non-vacuity witness for `IsArmijoBacktrackingStep` and
`converge_stationary_armijo_of_lipschitzGrad` (`prop::converge-stationary-armijo`): a
non-degenerate decision-dependent quadratic objective `l(x, v) = x² / 4 + 2 v` with shifted
Dirac demand `D(x) = δ_{x / 4}` (`ε = 1/4 > 0`, `L₁ = 2 > 0`, `L₂ = 1/2 > 0`, `σ = 1/2 ∈ (0, 1)`),
where Armijo backtracking accepts `η^r = 1` (`m = 0`), iterates `x^r = (1/2)^r → 0`, and
`‖𝔼_{D(0)}[∇_x l(0, v)]‖ = 0 ≤ (1/4) * 2 / (1 - 1/2)`. -/
theorem witness_converge_stationary_armijo :
    let D : ℝ → Measure ℝ := fun x ↦ Measure.dirac (x / 4)
    let l : ℝ → ℝ → ℝ := fun x v ↦ x ^ 2 / 4 + 2 * v
    let gradL : ℝ → ℝ → ℝ := fun x _ ↦ x / 2
    let x : ℕ → ℝ := fun r ↦ (1 / 2 : ℝ) ^ r
    IsEpsSensitive D (1 / 4) ∧
    (∀ y v₁ v₂, |l y v₁ - l y v₂| ≤ 2 * dist v₁ v₂) ∧
    (∀ r, IsArmijoBacktrackingStep (fun y ↦ ∫ v, l y v ∂(D y))
      (fun y ↦ ∫ v, gradL y v ∂(D y)) 1 (1 / 2) (1 / 2) (x r) 1) ∧
    ‖∫ v, gradL 0 v ∂(D 0)‖ ≤ (1 / 4 : ℝ) * 2 / (1 - 1 / 2) := by
  intro D l gradL x
  have hD : IsEpsSensitive D (1 / 4) := isEpsSensitive_dirac (by norm_num) fun x₁ x₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq, show x₁ / 4 - x₂ / 4 = (1 / 4 : ℝ) * (x₁ - x₂) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hlip : ∀ y v₁ v₂, |l y v₁ - l y v₂| ≤ 2 * dist v₁ v₂ := fun y v₁ v₂ ↦ by
    rw [Real.dist_eq, show l y v₁ - l y v₂ = 2 * (v₁ - v₂) by simp only [l]; ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have harm : ∀ r, IsArmijoBacktrackingStep (fun y ↦ ∫ v, l y v ∂(D y))
      (fun y ↦ ∫ v, gradL y v ∂(D y)) 1 (1 / 2) (1 / 2) (x r) 1 := by
    intro r
    rw [isArmijoBacktrackingStep_iff]
    refine ⟨0, by simp, ?_, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
    simp only [D, integral_dirac, l, gradL, Real.norm_eq_abs, sq_abs, one_smul]
    have hxr : 0 < x r := by dsimp [x]; positivity
    nlinarith [sq_nonneg (x r)]
  have hlim : Tendsto (x ∘ id) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hconv := converge_stationary_armijo_of_lipschitzGrad
    (α₀ := 1) (β := 1 / 2) (σ := 1 / 2) (ε := 1 / 4) (L₁ := 2) (L₂ := 1 / 2)
    (D := D) (l := l) (gradL := gradL) (x := x) (η := fun _ ↦ 1) (φ := id) (xBar := 0)
    one_pos (by norm_num) (by norm_num) (by norm_num) hD (by norm_num) (by norm_num)
    (fun _ ↦ inferInstance) hlip
    (fun y z _ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show gradL y 0 - gradL z 0 = (1 / 2 : ℝ) * (y - z) by simp only [gradL]; ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
    (fun _ _ _ ↦ by simp [gradL])
    (fun _ _ ↦ integrable_dirac (by simp))
    (fun _ _ ↦ integrable_dirac (by simp))
    (fun y z ↦ by
      simp only [D, integral_dirac, l, gradL]
      refine hasFDerivAt_innerSL_real_w ?_
      have h1 : HasDerivAt (fun w : ℝ ↦ w ^ 2 / 4) (z / 2) z := by
        convert ((hasDerivAt_pow 2 z).div_const 4) using 1
        ring
      exact h1.add_const (2 * (y / 4)))
    (fun r ↦ by
      simp only [D, integral_dirac, gradL, one_smul, x, pow_succ]
      ring)
    harm strictMono_id hlim
  exact ⟨hD, hlip, harm, hconv⟩

private lemma intervalIntegral_sin_two_pi_one :
    ∫ v in (0 : ℝ)..1, Real.sin (2 * Real.pi * v) = 0 := by
  have hd : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -(2 * Real.pi)⁻¹ * Real.cos (2 * Real.pi * t))
        (Real.sin (2 * Real.pi * v)) v := fun v _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi) * t) (2 * Real.pi) v := by
      simpa using (hasDerivAt_id v).const_mul (2 * Real.pi)
    have h2 := h1.cos.const_mul (-(2 * Real.pi)⁻¹)
    convert h2 using 1
    field_simp [Real.pi_ne_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_sin.comp (by fun_prop)).intervalIntegrable 0 1)]
  simp [Real.cos_two_pi]

private lemma sin_lipschitz_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (Real.hasDerivAt_sin t).hasDerivWithinAt)
    (fun t _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one t)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

private lemma cos_lipschitz_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (Real.hasDerivAt_cos t).hasDerivWithinAt)
    (fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_neg]
      exact Real.abs_sin_le_one t)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

/-- Joint non-vacuity witness for `diminishing_step_liminf_le_pdf_bound`
(`prop::converge-stationary`): a genuinely decision-dependent problem on `Ω = (0, 1]`
(`S_Ω = 1 > 0`, `ε = 1/2 > 0`, `L₃ = 1/2 > 0`, `L₄ = 1 > 0`, `L₅ = 1/2 > 0`) with
`pdf(x, v) = 1 + (1/2) * sin x * sin(2π v)` satisfying all hypotheses of
`diminishing_step_liminf_le_pdf_bound`. -/
theorem witness_diminishing_step_liminf :
    let ν : Measure ℝ := volume.restrict (Set.Ioc 0 1)
    let l : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let pdf : ℝ → ℝ → ℝ := fun x v ↦ 1 + (1 / 2) * Real.sin x * Real.sin (2 * Real.pi * v)
    let gradL : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let gradPdf : ℝ → ℝ → ℝ := fun x v ↦ (1 / 2) * Real.cos x * Real.sin (2 * Real.pi * v)
    let x : ℕ → ℝ := fun _ ↦ 0
    (ν Set.univ).toReal = 1 ∧
    IsEpsSensitive (fun y ↦ ν.withDensity (fun v ↦ ENNReal.ofReal (pdf y v))) (1 / 2) ∧
    (∫ v, l 0 v • gradPdf 0 v ∂ν) = 0 ∧
    ∀ δ : ℝ, 0 < δ → ∃ᶠ r : ℕ in atTop,
      ‖∫ v, pdf (x r) v • gradL (x r) v ∂ν‖ <
        1 * (1 / 2) * (ν Set.univ).toReal + δ := by
  intro ν l pdf gradL gradPdf x
  have hfin : IsFiniteMeasure ν := ⟨by
    simp only [ν, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hvol : (ν Set.univ).toReal = 1 := by
    simp [ν, Real.volume_Ioc]
  have hpdf_nn : ∀ x v, 0 ≤ pdf x v := fun x v ↦ by
    have hmul : |Real.sin x * Real.sin (2 * Real.pi * v)| ≤ 1 := by
      rw [abs_mul]
      nlinarith [Real.abs_sin_le_one x, Real.abs_sin_le_one (2 * Real.pi * v),
        abs_nonneg (Real.sin x), abs_nonneg (Real.sin (2 * Real.pi * v))]
    dsimp [pdf]
    linarith [(abs_le.mp hmul).1]
  have hpdf_one : ∀ x, ∫ v, pdf x v ∂ν = 1 := fun x ↦ by
    change ∫ v in Set.Ioc (0 : ℝ) 1,
      (1 + (1 / 2 : ℝ) * Real.sin x * Real.sin (2 * Real.pi * v)) = 1
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    have h2 : IntervalIntegrable
        (fun v : ℝ ↦ (1 / 2 : ℝ) * Real.sin x * Real.sin (2 * Real.pi * v)) volume 0 1 :=
      (continuous_const.mul (Real.continuous_sin.comp (by fun_prop))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral_sin_two_pi_one]
    simp
  have hD : IsEpsSensitive (fun x ↦ ν.withDensity (fun v ↦ ENNReal.ofReal (pdf x v))) (1 / 2) := by
    rw [isEpsSensitive_iff]
    refine ⟨by norm_num, fun x₁ x₂ ↦ ?_⟩
    have hprob : ∀ x, IsProbabilityMeasure (ν.withDensity (fun v ↦ ENNReal.ofReal (pdf x v))) :=
      fun x ↦ ⟨by
        have hcont : Continuous (pdf x) := by dsimp [pdf]; fun_prop
        have hint : Integrable (pdf x) ν :=
          hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
          ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (hpdf_nn x)),
          hpdf_one x, ENNReal.ofReal_one]⟩
    have hmom : ∀ x, TauCeti.HasFiniteMoment 1
        (ν.withDensity (fun v ↦ ENNReal.ofReal (pdf x v))) := fun x ↦ by
      have := hprob x
      exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (Metric.isBounded_Icc 0 1)
        (withDensity_absolutelyContinuous ν _
          ((ae_restrict_mem measurableSet_Ioc).mono fun _ hv ↦ Set.Ioc_subset_Icc_self hv))
    have := hprob x₁
    have := hprob x₂
    rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero (hmom x₁) (hmom x₂) 0]
    refine iSup₂_le fun f hf ↦ iSup_le fun hf0 ↦ ENNReal.ofReal_le_ofReal ?_
    have hint_eq : ∀ x, ∫ v, f v ∂(ν.withDensity (fun v ↦ ENNReal.ofReal (pdf x v))) =
        ∫ v, pdf x v * f v ∂ν := fun x ↦ by
      have hcont : Continuous (pdf x) := by dsimp [pdf]; fun_prop
      have hae : AEMeasurable (fun v ↦ ENNReal.ofReal (pdf x v)) ν :=
        (ENNReal.continuous_ofReal.comp hcont).aemeasurable
      rw [integral_withDensity_eq_integral_toReal_smul₀ hae
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      simp [ENNReal.toReal_ofReal (hpdf_nn x v), smul_eq_mul]
    have hint_f : ∀ x, Integrable (fun v ↦ pdf x v * f v) ν := fun x ↦
      ((by dsimp [pdf]; fun_prop : Continuous _).mul hf.continuous).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    rw [hint_eq x₁, hint_eq x₂, ← integral_sub (hint_f x₁) (hint_f x₂)]
    have hmono : ∫ v, (pdf x₁ v * f v - pdf x₂ v * f v) ∂ν ≤
        ∫ _v, (1 / 2 : ℝ) * dist x₁ x₂ ∂ν := by
      refine integral_mono_ae ((hint_f x₁).sub (hint_f x₂)) (integrable_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hfv : |f v| ≤ 1 := by
        have hd := hf.dist_le_mul v 0
        rw [hf0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, NNReal.coe_one, one_mul,
          abs_of_pos hv.1] at hd
        exact hd.trans hv.2
      have hpd : |pdf x₁ v - pdf x₂ v| ≤ (1 / 2 : ℝ) * dist x₁ x₂ := by
        rw [show pdf x₁ v - pdf x₂ v =
            (1 / 2 : ℝ) * ((Real.sin x₁ - Real.sin x₂) * Real.sin (2 * Real.pi * v)) by
          dsimp [pdf]; ring, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          Real.dist_eq]
        have h1 : |Real.sin x₁ - Real.sin x₂| ≤ |x₁ - x₂| := sin_lipschitz_le x₁ x₂
        have h2 : |Real.sin (2 * Real.pi * v)| ≤ 1 := Real.abs_sin_le_one _
        nlinarith [abs_nonneg (Real.sin x₁ - Real.sin x₂),
          abs_nonneg (Real.sin (2 * Real.pi * v)), abs_nonneg (x₁ - x₂)]
      have hprod : |(pdf x₁ v - pdf x₂ v) * f v| ≤ (1 / 2 : ℝ) * dist x₁ x₂ := by
        rw [abs_mul]
        exact (mul_le_mul hpd hfv (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      simpa [sub_mul] using (abs_le.mp hprod).2
    simpa [integral_const, Measure.real_def, hvol] using hmono
  have hval0 : ∀ y, (∫ v, l y v • gradPdf y v ∂ν) = 0 := fun y ↦ by
    change ∫ v in Set.Ioc (0 : ℝ) 1,
      (1 : ℝ) * ((1 / 2 : ℝ) * Real.cos y * Real.sin (2 * Real.pi * v)) = 0
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [one_mul]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_sin_two_pi_one, mul_zero]
  have hbound := diminishing_step_liminf_le_pdf_bound
    (ν := ν) (l := l) (pdf := pdf) (gradL := gradL) (gradPdf := gradPdf)
    (ε := 1 / 2) (L₁ := 0) (L₂ := 0) (L₃ := 1 / 2) (L₄ := 1) (L₅ := 1 / 2)
    (x := x) (η := fun r ↦ 1 / ((r : ℝ) + 1))
    le_rfl le_rfl (by norm_num) zero_le_one (by norm_num)
    hpdf_nn hpdf_one hD
    (fun _ ↦ aestronglyMeasurable_const)
    (fun z ↦ (by dsimp [gradPdf]; fun_prop : Continuous _).aestronglyMeasurable)
    (fun a b ↦ by
      have hz : (fun v : ℝ ↦ pdf b v • gradL a v) = 0 := funext fun _ ↦ by simp [gradL]
      rw [hz]
      exact integrable_zero _ _ _)
    (fun _ _ _ ↦ by simp [l])
    (fun _ _ _ ↦ by simp [gradL])
    (fun _ _ _ ↦ by simp [gradL])
    (fun y z v ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show gradPdf y v - gradPdf z v =
          (1 / 2 : ℝ) * ((Real.cos y - Real.cos z) * Real.sin (2 * Real.pi * v)) by
          dsimp [gradPdf]; ring,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 := cos_lipschitz_le y z
      have h2 := Real.abs_sin_le_one (2 * Real.pi * v)
      have hmul : |Real.cos y - Real.cos z| * |Real.sin (2 * Real.pi * v)| ≤ |y - z| * 1 :=
        mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
      linarith)
    (fun _ _ ↦ by simp [l])
    (fun z v ↦ by
      rw [Real.norm_eq_abs,
        show gradPdf z v = (1 / 2 : ℝ) * (Real.cos z * Real.sin (2 * Real.pi * v)) by
          dsimp [gradPdf]; ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hmul : |Real.cos z * Real.sin (2 * Real.pi * v)| ≤ 1 := by
        rw [abs_mul]
        nlinarith [Real.abs_cos_le_one z, Real.abs_sin_le_one (2 * Real.pi * v),
          abs_nonneg (Real.cos z), abs_nonneg (Real.sin (2 * Real.pi * v))]
      linarith)
    (fun y ↦ by
      simp only [gradL, smul_zero, integral_zero, zero_add]
      have hconst : (fun z : ℝ ↦ ∫ v, l z v * pdf z v ∂ν) = fun _ : ℝ ↦ (1 : ℝ) := by
        ext z
        simp [l, hpdf_one z]
      rw [hconst, hval0 y]
      simpa using hasFDerivAt_const (1 : ℝ) y)
    (fun r ↦ by positivity)
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    (by
      have hnot : ¬ Summable (fun r : ℕ ↦ (1 : ℝ) / ((r : ℝ) + 1)) := by
        intro hs
        have hharm : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
          rw [← summable_nat_add_iff 1]
          simpa [one_div, Nat.cast_add, Nat.cast_one] using hs
        exact Real.not_summable_natCast_inv hharm
      exact (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ by positivity).mp hnot)
    ⟨1, fun _ ↦ by
      simp only [l, one_mul, hpdf_one]
      exact le_rfl⟩
    (fun _ ↦ by dsimp [x]; simp [gradL])
  exact ⟨hvol, hD, hval0 0, hbound⟩

/-- Joint non-vacuity witness for unified `L₁ = max (2 * γ) 1` Corollary
`coro::price-adj-converge` (`price_adj_convergence_unified`), `dist_opt_bound` (`coro::dist-opt`),
`strconv_dist_stable` (`theo::strconv-dist-stable`), and `stable_opt_distance`
(`lem::stable-opt-distance`): concrete decision-dependent price-adjustment newsvendor model
(`s = 1`, `c = 2`, `γ = 1`, `pRef = 5`, `q = 100`, `ε = 1/2`, `D(p) = δ_{10 - p / 2}`), giving
explicit distinct global maximizer `pStar = 41 / 6` and global stable point `pPS = 8`, unified
`L₁ = max (2 * 1) 1 = 2`, `A = 1 > 0`, `B = √5`, step `η = 1 / 8 < 1 / 5 = A / B²`, gradient
approximation error `ξ = 1 / 10`, and contraction factor `C = √(29 / 32) ∈ (0, 1)`. -/
theorem witness_price_adj_convergence_unified :
    let D : ℝ → Measure ℝ := fun p ↦ Measure.dirac (10 - p / 2)
    let pPS : ℝ := 8
    let pStar : ℝ := 41 / 6
    let G : ℝ → ℝ := fun p ↦ (min (10 - p / 2) 100 - 2 * (p - 5)) + 1 / 10
    let p : ℕ → ℝ := Nat.rec 4 (fun _ pr ↦ agdAscentStep (1 / 8) (G pr) pr)
    let L₁ : ℝ := max (2 * 1) 1
    let A : ℝ := 2 * 1 - (1 / 2) * L₁
    let B : ℝ := L₁ * Real.sqrt (1 + (1 / 2) ^ 2)
    let C : ℝ := Real.sqrt (1 - 2 * (1 / 8) * A + 2 * (1 / 8) ^ 2 * B ^ 2)
    pPS ≠ pStar ∧
    IsEpsSensitive D (1 / 2) ∧
    (0 < A ∧ 0 < B ∧ (1 / 8 : ℝ) < A / B ^ 2 ∧ C < 1) ∧
    ∀ k : ℕ, |p (k + 1) - pStar| ≤
      (pStar - 1) * (1 / 2) / 1 + C ^ (k + 1) * |p 0 - pPS| +
        (1 / 10) * (1 / 8) * (1 - C ^ (k + 1)) / (1 - C) := by
  intro D pPS pStar G p L₁ A B C
  have hD : IsEpsSensitive D (1 / 2) := isEpsSensitive_dirac (by norm_num) fun p₁ p₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq,
      show (10 - p₁ / 2) - (10 - p₂ / 2) = (1 / 2 : ℝ) * (p₂ - p₁) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sub_comm]
  have hprob : ∀ p', IsProbabilityMeasure (D p') := fun _ ↦ inferInstance
  have hmom : ∀ p', TauCeti.HasFiniteMoment 1 (D p') := fun p' ↦ TauCeti.hasFiniteMoment_dirac 1 _
  have hL₁_eq : L₁ = 2 := by dsimp only [L₁]; norm_num
  have hA_eq : A = 1 := by dsimp only [A]; rw [hL₁_eq]; norm_num
  have hB_sq : B ^ 2 = 5 := by
    dsimp only [B]; rw [hL₁_eq, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hA_pos : 0 < A := by rw [hA_eq]; norm_num
  have hB_pos : 0 < B := by dsimp only [B]; rw [hL₁_eq]; positivity
  have hη_lt : (1 / 8 : ℝ) < A / B ^ 2 := by rw [hA_eq, hB_sq]; norm_num
  have hC_lt : C < 1 := by
    have hmul : (1 / 8 : ℝ) * B ^ 2 < A := (lt_div_iff₀ (sq_pos_of_pos hB_pos)).mp hη_lt
    rw [Real.sqrt_lt' one_pos]
    nlinarith
  have hmax : IsMaxOn (fun p' ↦ truePriceAdjObj 2 1 1 5 D p' 100) Set.univ pStar := by
    intro p' _
    change truePriceAdjObj 2 1 1 5 D p' 100 ≤ truePriceAdjObj 2 1 1 5 D pStar 100
    simp only [truePriceAdjObj_apply, D, integral_dirac, priceAdjProfit_apply,
      newsvendorProfit_eq_sub_posPart, pStar]
    rcases le_total (100 - (10 - p' / 2)) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (by norm_num : (0 : ℝ) ≤ 100 - (10 - (41 / 6) / 2))]
      nlinarith
    · rw [max_eq_left hge, max_eq_left (by norm_num : (0 : ℝ) ≤ 100 - (10 - (41 / 6) / 2))]
      nlinarith [sq_nonneg (p' - 41 / 6)]
  have hPS : IsMaxOn (fun p' ↦ ∫ d, priceAdjProfit 2 1 1 5 p' 100 d ∂(D pPS)) Set.univ pPS := by
    intro p' _
    change (∫ d, priceAdjProfit 2 1 1 5 p' 100 d ∂(D pPS)) ≤
      ∫ d, priceAdjProfit 2 1 1 5 pPS 100 d ∂(D pPS)
    simp only [D, integral_dirac, priceAdjProfit_apply, newsvendorProfit_apply, pPS]
    rw [min_eq_left (by norm_num : (10 - (8 : ℝ) / 2) ≤ 100),
      max_eq_left (by norm_num : (0 : ℝ) ≤ 100 - (10 - (8 : ℝ) / 2))]
    nlinarith [sq_nonneg (p' - 8)]
  have herr : ∀ p', |G p' - ∫ d, (min d 100 - 2 * 1 * (p' - 5)) ∂(D p')| ≤ 1 / 10 := fun p' ↦ by
    simp only [G, D, integral_dirac]
    norm_num
  refine ⟨by norm_num [pPS, pStar], hD, ⟨hA_pos, hB_pos, hη_lt, hC_lt⟩, fun k ↦ ?_⟩
  exact (price_adj_convergence_unified (c := 2) (s := 1) (γ := 1) (pRef := 5) (q := 100)
    (ε := 1 / 2) (η := 1 / 8) (ξ := 1 / 10) (pStar := pStar) (pPS := pPS) (G := G) (p := p)
    (k := k) (by norm_num) (by norm_num [pStar]) hD hprob hmom hA_pos (by norm_num) hη_lt herr
    (fun _ _ ↦ rfl) hmax hPS).2.2

end Papers.arxiv_2304_13924
