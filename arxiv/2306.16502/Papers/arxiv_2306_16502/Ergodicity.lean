module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil-Vasileios Vlatakis-Gkaragkounis,
   Angeliki Giannou, Yudong Chen, Qiaomin Xie, "Stochastic Methods in Variational Inequalities:
   Ergodicity, Bias and Refinements", arXiv:2306.16502 (v1), https://arxiv.org/abs/2306.16502v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16502.DriftProperties
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Quantitative Ergodicity, Weighted TV Rates, and Stationary Bias Bounds (`thm:close`)

Square-root Lyapunov weighted TV geometric ergodicity bridges, linear-growth domination, sharp
stationary second-moment bounds across the full `thm:convergence` step-size regimes, and
`thm_close_sgda` / `thm_close_seg` / `thm_close`.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_16502

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology

variable {d : ℕ}

/-! ### 1. Square-Root Lyapunov Drift, Minorization, and Weighted TV Ergodicity -/

/-- Linear-growth domination by `1 + √(lyapunovEnergy xStar x)`. -/
theorem linearGrowth_le_sqrt_lyapunovEnergy {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (xStar : EuclideanSpace ℝ (Fin d)) {Lφ : ℝ} (hLφ : 0 ≤ Lφ)
    (hbound : ∀ x, |φ x| ≤ Lφ * (1 + ‖x‖)) (x : EuclideanSpace ℝ (Fin d)) :
    |φ x| ≤ Lφ * Real.sqrt 2 * (1 + ‖xStar‖) * (1 + Real.sqrt (lyapunovEnergy xStar x)) := by
  have hx : 1 + ‖x‖ ≤ (1 + ‖xStar‖) * (1 + ‖x - xStar‖) := by
    have := (show ‖x‖ = ‖xStar + (x - xStar)‖ by abel_nf) ▸ norm_add_le xStar (x - xStar)
    nlinarith [norm_nonneg xStar, norm_nonneg (x - xStar)]
  have hsqrt : 1 + ‖x - xStar‖ ≤ Real.sqrt 2 * Real.sqrt (lyapunovEnergy xStar x) :=
    (Real.sqrt_sq (by positivity)).symm.trans_le ((Real.sqrt_le_sqrt (by
      rw [lyapunovEnergy_apply]; nlinarith [sq_nonneg (‖x - xStar‖ - 1)])).trans_eq
      (Real.sqrt_mul (by norm_num) _))
  have := (hbound x).trans (mul_le_mul_of_nonneg_left
    (hx.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))) hLφ)
  nlinarith [mul_nonneg hLφ (by positivity : (0 : ℝ) ≤ (1 + ‖xStar‖) * Real.sqrt 2)]

private lemma integrable_energy_pow_of_drift
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    {xStar : EuclideanSpace ℝ (Fin d)} {c₁ c₂ : ℝ}
    (hdrift : ∀ x, Integrable (lyapunovEnergy xStar) (κ x) ∧
      ∫ y, lyapunovEnergy xStar y ∂(κ x) ≤ c₁ * lyapunovEnergy xStar x + c₂)
    (x₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    Integrable (lyapunovEnergy xStar) ((κ ^ n) x₀) ∧
      Integrable (fun y ↦ 1 + Real.sqrt (lyapunovEnergy xStar y)) ((κ ^ n) x₀) := by
  have hm := measurable_lyapunovEnergy xStar
  have hEn : ∀ m, Integrable (lyapunovEnergy xStar) ((κ ^ m) x₀) := fun m ↦ by
    induction m with
    | zero => simpa [Kernel.one_def, Kernel.id_apply] using
        integrable_dirac' hm.stronglyMeasurable (by simp)
    | succ m ih =>
      rw [show (κ ^ (m + 1)) x₀ = κ ∘ₘ ((κ ^ m) x₀) by
        rw [pow_succ']; exact Kernel.comp_apply κ (κ ^ m) x₀]
      refine (Measure.integrable_comp_iff hm.aestronglyMeasurable).mpr
        ⟨Filter.Eventually.of_forall fun y ↦ (hdrift y).1,
        ((ih.const_mul c₁).add (integrable_const c₂)).mono'
          (hm.norm.stronglyMeasurable.integral_kernel (κ := κ)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y ↦ by
            rw [integral_congr_ae (Filter.Eventually.of_forall fun z ↦
                Real.norm_of_nonneg (lyapunovEnergy_pos xStar z).le),
              Real.norm_of_nonneg (integral_nonneg fun z ↦ (lyapunovEnergy_pos xStar z).le)]
            exact (hdrift y).2)⟩
  refine ⟨hEn n, ((integrable_const 1).add (hEn n)).mono'
    (measurable_const.add hm.sqrt).aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)⟩
  have hs := Real.sqrt_le_iff.mpr
    ⟨(lyapunovEnergy_pos xStar y).le, by nlinarith [one_le_lyapunovEnergy xStar y]⟩
  rw [Real.norm_of_nonneg (by positivity)]; dsimp only [Pi.add_apply]; linarith

/-- Finite-time integrability of `1 + √(lyapunovEnergy xStar)` along `sgdaKernel` iterates. -/
theorem sgdaKernel_pow_integrable_sqrt_energy
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgp : 0 < gamma) (hgl : gamma < mu / L ^ 2)
    (x₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    Integrable (lyapunovEnergy xStar) (((sgdaKernel V gamma νU) ^ n) x₀) ∧
      Integrable (fun y ↦ 1 + Real.sqrt (lyapunovEnergy xStar y))
        (((sgdaKernel V gamma νU) ^ n) x₀) :=
  have : IsMarkovKernel νU := (isZeroMeanBoundedVarNoise_iff.mp hνU).1
  let ⟨_, _, _, _, hd⟩ := sgdaKernel_energy_quasi_descent hV hwqsm hlg hνU hgp hgl
  integrable_energy_pow_of_drift hd x₀ n

/-- Finite-time integrability of `1 + √(lyapunovEnergy xStar)` along `segKernel` iterates. -/
theorem segKernel_pow_integrable_sqrt_energy
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell alpha sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (hgp : 0 < gamma) (hgl : gamma < 1 / (2 * mu + Real.sqrt 3 * ell))
    (x₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    Integrable (lyapunovEnergy xStar) (((segKernel V alpha gamma νU) ^ n) x₀) ∧
      Integrable (fun y ↦ 1 + Real.sqrt (lyapunovEnergy xStar y))
        (((segKernel V alpha gamma νU) ^ n) x₀) :=
  have : IsMarkovKernel νU := (isZeroMeanBoundedVarNoise_iff.mp hνU).1
  let ⟨_, _, _, _, hd⟩ := segKernel_energy_quasi_descent hwqsm hlip hνU ha0 ha1 hgp hgl
  integrable_energy_pow_of_drift hd x₀ n

private lemma sqrt_energy_weightedTVDist_of_invariant
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hdrift : ∃ c₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ c₂ > 0, ∀ x, Integrable (lyapunovEnergy xStar) (κ x) ∧
      ∫ y, lyapunovEnergy xStar y ∂(κ x) ≤ c₁ * lyapunovEnergy xStar x + c₂)
    (hmin_sub : ∀ r₀ : ℝ, 1 < r₀ →
      let C : Set (EuclideanSpace ℝ (Fin d)) := {x | lyapunovEnergy xStar x ≤ r₀}
      ∃ δ > 0, SatisfiesMinorization κ C δ ((volume C)⁻¹ • volume.restrict C))
    (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    Integrable (lyapunovEnergy xStar) π ∧
      Integrable (fun x ↦ Real.sqrt (lyapunovEnergy xStar x)) π ∧
      ∃ M > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin d)) (n : ℕ),
        weightedTVDist (fun y ↦ 1 + Real.sqrt (lyapunovEnergy xStar y)) ((κ ^ n) x) π ≤
          M * (1 + Real.sqrt (lyapunovEnergy xStar x)) * ρ ^ n := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hd⟩ := hdrift
  obtain ⟨hsqrt_d, hsc₁, hsc₂⟩ := sqrt_quasi_descent_of_quasi_descent
    (measurable_lyapunovEnergy xStar) (one_le_lyapunovEnergy xStar) hc₁ hc₂ hd
  let R : ℝ := max 2 (2 * Real.sqrt c₂ / (1 - Real.sqrt c₁) + 1)
  obtain ⟨δ, hδ, hmin⟩ := hmin_sub (R ^ 2) (by have : 2 ≤ R := le_max_left _ _; nlinarith)
  rw [show {x : EuclideanSpace ℝ (Fin d) | lyapunovEnergy xStar x ≤ R ^ 2} =
      {x : EuclideanSpace ℝ (Fin d) | Real.sqrt (lyapunovEnergy xStar x) ≤ R} from by
    ext x; simp [Real.sqrt_le_iff, show 0 ≤ R by positivity]] at hmin
  obtain ⟨-, -, -, -, -, hsm⟩ := satisfiesMinorization_iff.mp hmin
  obtain ⟨M, hM, ρ, hρ, hbound⟩ := weightedTVDist_pow_invariant_le_of_drift_minorization
    (measurable_lyapunovEnergy xStar).sqrt (fun _ ↦ Real.sqrt_nonneg _) hsc₁.1.le hsc₁.2 hsc₂.le
    (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)) hδ hsqrt_d hsm hπ
  exact ⟨(integrable_and_integral_le_of_drift_invariant (measurable_lyapunovEnergy xStar)
      (fun x ↦ (lyapunovEnergy_pos xStar x).le) hc₁.2 hc₂.le hd hπ).1,
    (integrable_and_integral_le_of_drift_invariant (measurable_lyapunovEnergy xStar).sqrt
      (fun _ ↦ Real.sqrt_nonneg _) hsc₁.2 hsc₂.le hsqrt_d hπ).1, M, hM, ρ, hρ, hbound⟩

/-- Unique invariant measure and `weightedTVDist` geometric ergodicity for `sgdaKernel`. -/
theorem sgdaKernel_sqrt_energy_weightedTVDist
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    {mu lam L sigma gamma : ℝ} {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (hgp : 0 < gamma) (hgl : gamma < mu / L ^ 2) :
    ∃ π : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧
      (sgdaKernel V gamma νU).Invariant π ∧
      (∀ π', IsProbabilityMeasure π' → (sgdaKernel V gamma νU).Invariant π' → π' = π) ∧
      Integrable (lyapunovEnergy xStar) π ∧
      Integrable (fun x ↦ Real.sqrt (lyapunovEnergy xStar x)) π ∧
      ∃ M > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin d)) (n : ℕ),
        weightedTVDist (fun y ↦ 1 + Real.sqrt (lyapunovEnergy xStar y))
          (((sgdaKernel V gamma νU) ^ n) x) π ≤
          M * (1 + Real.sqrt (lyapunovEnergy xStar x)) * ρ ^ n := by
  have : IsMarkovKernel νU := hdecomp.isMarkovKernel
  obtain ⟨π, hp, hi, hu, -⟩ := sgdaKernel_geometric_ergodic hV hwqsm hlg hνU hdecomp hgp hgl
  exact ⟨π, hp, hi, hu, sqrt_energy_weightedTVDist_of_invariant
    (sgdaKernel_energy_quasi_descent hV hwqsm hlg hνU hgp hgl)
    (fun _ hr₀ ↦ sgdaKernel_minorization_sublevel hV hlg hgp hdecomp xStar hr₀) π hi⟩

/-- Unique invariant measure and `weightedTVDist` geometric ergodicity for `segKernel`. -/
theorem segKernel_sqrt_energy_weightedTVDist
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    {mu lam ell alpha sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (ha0 : 0 < alpha) (ha1 : alpha < 1) (hgp : 0 < gamma)
    (hgl : gamma < 1 / (2 * mu + Real.sqrt 3 * ell)) :
    ∃ π : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧
      (segKernel V alpha gamma νU).Invariant π ∧
      (∀ π', IsProbabilityMeasure π' → (segKernel V alpha gamma νU).Invariant π' → π' = π) ∧
      Integrable (lyapunovEnergy xStar) π ∧
      Integrable (fun x ↦ Real.sqrt (lyapunovEnergy xStar x)) π ∧
      ∃ M > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin d)) (n : ℕ),
        weightedTVDist (fun y ↦ 1 + Real.sqrt (lyapunovEnergy xStar y))
          (((segKernel V alpha gamma νU) ^ n) x) π ≤
          M * (1 + Real.sqrt (lyapunovEnergy xStar x)) * ρ ^ n := by
  have : IsMarkovKernel νU := hdecomp.isMarkovKernel
  obtain ⟨π, hp, hi, hu, -⟩ := segKernel_geometric_ergodic hwqsm hlip hνU hdecomp ha0 ha1 hgp hgl
  exact ⟨π, hp, hi, hu, sqrt_energy_weightedTVDist_of_invariant
    (segKernel_energy_quasi_descent hwqsm hlip hνU ha0 ha1 hgp hgl)
    (fun _ hr₀ ↦ segKernel_minorization_sublevel hlip ha0 hgp hdecomp xStar hr₀) π hi⟩

/-! ### 2. Sharp Stationary Second-Moment Bounds Across Full Step-Size Intervals -/

private lemma integrable_and_integral_norm_sub_smul_sq
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hmean : Integrable (fun u ↦ u) ν ∧ ∫ u, u ∂ν = 0) (hvar : Integrable (fun u ↦ ‖u‖ ^ 2) ν)
    (a : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    Integrable (fun u ↦ ‖a - s • u‖ ^ 2) ν ∧
      ∫ u, ‖a - s • u‖ ^ 2 ∂ν = ‖a‖ ^ 2 + s ^ 2 * ∫ u, ‖u‖ ^ 2 ∂ν := by
  have h12 : Integrable (fun u ↦ ‖a‖ ^ 2 - 2 * s * inner ℝ a u) ν :=
    (integrable_const _).sub ((hmean.1.const_inner a).const_mul _)
  have h3 : Integrable (fun u ↦ s ^ 2 * ‖u‖ ^ 2) ν := hvar.const_mul _
  have heq : (fun u ↦ ‖a - s • u‖ ^ 2) =
      fun u ↦ (‖a‖ ^ 2 - 2 * s * inner ℝ a u) + s ^ 2 * ‖u‖ ^ 2 := funext fun u ↦ by
    have h := norm_sub_sq_real a (s • u)
    rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h; linarith
  refine ⟨heq ▸ h12.add h3, ?_⟩
  rw [heq, integral_add h12 h3,
    integral_sub (integrable_const _) ((hmean.1.const_inner a).const_mul _), integral_const,
    integral_const_mul, integral_const_mul, integral_inner hmean.1 a, hmean.2, inner_zero_right,
    mul_zero, sub_zero, probReal_univ, smul_eq_mul, one_mul]

/-- Sharp stationary second-moment bound for SGDA on `0 < gamma < mu / L ^ 2`. -/
theorem sgda_stationary_norm_sub_sq_le_lt
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    {mu lam L sigma gamma : ℝ} {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgp : 0 < gamma) (hgl : gamma < mu / L ^ 2)
    (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π]
    (hπ : (sgdaKernel V gamma νU).Invariant π) :
    ∫ x, ‖x - xStar‖ ^ 2 ∂π ≤
      (4 * lam + (6 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2) * gamma) / mu := by
  obtain ⟨_, _, hmean, hvar⟩ := isZeroMeanBoundedVarNoise_iff.mp hνU
  have hmu := hwqsm.mu_pos; have hL := hlg.pos
  have hgL : gamma * L ^ 2 < mu := (lt_div_iff₀ (sq_pos_of_pos hL)).mp hgl
  let K : ℝ := 2 * lam * gamma + 3 * gamma ^ 2 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + gamma ^ 2 * sigma ^ 2
  have hK0 : 0 ≤ K := by have := hwqsm.lam_nonneg; dsimp [K]; positivity
  have hsq : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - xStar‖ ^ 2) :=
    (continuous_id.sub continuous_const).norm.pow 2
  have hdrift : ∀ x, Integrable (fun y ↦ ‖y - xStar‖ ^ 2) (sgdaKernel V gamma νU x) ∧
      ∫ y, ‖y - xStar‖ ^ 2 ∂(sgdaKernel V gamma νU x) ≤
        (1 - mu * gamma / 2) * ‖x - xStar‖ ^ 2 + K := fun x ↦ by
    have hm : Measurable (sgdaStep V gamma x) :=
      (measurable_uncurry_sgdaStep hV gamma).comp (measurable_const.prodMk measurable_id)
    let a : EuclideanSpace ℝ (Fin d) := x - xStar - gamma • V x
    have hst : (fun u ↦ ‖sgdaStep V gamma x u - xStar‖ ^ 2) = fun u ↦ ‖a - gamma • u‖ ^ 2 :=
      funext fun u ↦ congrArg (fun z ↦ ‖z‖ ^ 2) (by simp only [sgdaStep_apply, a, smul_add]; abel)
    obtain ⟨hi_u, hint_u⟩ := integrable_and_integral_norm_sub_smul_sq (hmean x) (hvar x).1 a gamma
    refine ⟨(sgdaKernel_apply hV gamma νU x).symm ▸
      (integrable_map_measure hsq.aestronglyMeasurable hm.aemeasurable).mpr
        (by dsimp only [Function.comp_def]; rw [hst]; exact hi_u), ?_⟩
    rw [sgdaKernel_apply hV gamma νU x, integral_map hm.aemeasurable hsq.aestronglyMeasurable]
    change ∫ u, ‖sgdaStep V gamma x u - xStar‖ ^ 2 ∂(νU x) ≤ _; rw [hst, hint_u]
    have ha_sq : ‖a‖ ^ 2 =
        ‖x - xStar‖ ^ 2 - 2 * gamma * inner ℝ (V x) (x - xStar) + gamma ^ 2 * ‖V x‖ ^ 2 := by
      have h := norm_sub_sq_real (x - xStar) (gamma • V x)
      rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hgp.le, mul_pow,
        real_inner_comm] at h; rw [show a = (x - xStar) - gamma • V x from rfl, h]; ring
    have hV_norm : ‖V x‖ ≤ L * ((1 + ‖xStar‖) + ‖x - xStar‖) := (hlg.bound x).trans
      (mul_le_mul_of_nonneg_left (by linarith [sub_add_cancel x xStar ▸ norm_add_le _ _]) hL.le)
    have hV_sq : ‖V x‖ ^ 2 ≤ 3 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + 3 / 2 * L ^ 2 * ‖x - xStar‖ ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hV_norm 2, sq_nonneg L,
        sq_nonneg (2 * (1 + ‖xStar‖) - ‖x - xStar‖)]
    have := mul_le_mul_of_nonneg_left (hvar x).2 (sq_nonneg gamma)
    dsimp only [K]; nlinarith [ha_sq, hV_sq, mul_le_mul_of_nonneg_left hgL.le hgp.le,
      sq_nonneg ‖x - xStar‖, hwqsm.bound x, hgp, sq_nonneg gamma]
  refine (integrable_and_integral_le_of_drift_invariant hsq.measurable (fun _ ↦ sq_nonneg _)
    (by nlinarith : 1 - mu * gamma / 2 < 1) hK0 hdrift hπ).2.trans_eq ?_
  dsimp only [K]; field_simp [hmu.ne', hgp.ne']; ring

private lemma segStep_norm_sub_sq_sharp_le
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell alpha gamma : ℝ}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell) (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (hg : 0 < gamma) (hle : gamma ≤ 1 / (2 * mu + Real.sqrt 3 * ell))
    (x u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    ‖segStep V alpha gamma x u₁ u₂ - xStar‖ ^ 2 ≤
      (1 - alpha * (1 - alpha) * gamma * mu) * ‖x - xStar‖ ^ 2 + 2 * alpha * lam * gamma +
        3 * alpha * gamma ^ 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) -
        2 * alpha * gamma * inner ℝ u₂ (segHalfStep V gamma x u₁ - xStar) := by
  let v := V x + u₁; let xH := segHalfStep V gamma x u₁; let g := V xH + u₂
  have hmu := hwqsm.mu_pos; have hell := hlip.pos
  have hsum : (2 * mu + Real.sqrt 3 * ell) * gamma ≤ 1 :=
    mul_comm gamma _ ▸ (le_div_iff₀ (by positivity)).mp hle
  have hu1 : Real.sqrt 3 * ell * gamma ≤ 1 := by nlinarith [mul_pos hmu hg]
  have hcond : 0 ≤ 1 - 2 * mu * gamma - 3 * ell ^ 2 * gamma ^ 2 := by
    nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ Real.sqrt 3 * ell * gamma) hu1,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hsq3 : 3 * ell ^ 2 * gamma ^ 2 ≤ 1 := by linarith [mul_pos hmu hg]
  have hinn : inner ℝ g (x - xStar) =
      inner ℝ (V xH) (xH - xStar) + gamma * inner ℝ g v + inner ℝ u₂ (xH - xStar) := by
    rw [show x - xStar = (xH - xStar) + gamma • v by simp only [xH, segHalfStep_apply, v]; abel,
      inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, inner_add_left]; ring
  have hgv : ‖g - v‖ ^ 2 ≤ 3 * (ell ^ 2 * gamma ^ 2 * ‖v‖ ^ 2 + ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
    have hnx : ‖xH - x‖ = gamma * ‖v‖ := by
      rw [show xH - x = -(gamma • v) by simp only [xH, segHalfStep_apply, v]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hg.le]
    have := pow_le_pow_left₀ (norm_nonneg _) ((hlip.bound x xH).trans_eq (by rw [hnx])) 2
    have h3 := fact_norm_add_three_sq (V xH - V x) (-u₁) u₂; rw [norm_neg] at h3
    rw [show g - v = (V xH - V x) + (-u₁) + u₂ by dsimp [g, v]; abel]; nlinarith
  have haux : gamma ^ 2 * ‖g‖ ^ 2 ≤ 2 * gamma * inner ℝ g (x - xStar) + 2 * lam * gamma -
      2 * gamma * inner ℝ u₂ (xH - xStar) + 3 * gamma ^ 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
    have hb : -2 * gamma * inner ℝ (V xH) (xH - xStar) ≤ 2 * lam * gamma := by
      nlinarith [hwqsm.bound xH, hg, mul_nonneg (mul_nonneg hmu.le hg.le) (sq_nonneg ‖xH - xStar‖)]
    have hc : gamma ^ 2 * ‖g‖ ^ 2 - 2 * gamma * inner ℝ g (x - xStar) = -2 * gamma * inner ℝ
        (V xH) (xH - xStar) - 2 * gamma * inner ℝ u₂ (xH - xStar) +
          gamma ^ 2 * (‖g - v‖ ^ 2 - ‖v‖ ^ 2) := by
      rw [hinn]; linear_combination -gamma ^ 2 * norm_sub_sq_real g v
    nlinarith [sq_nonneg gamma, mul_nonneg (sq_nonneg gamma) (sq_nonneg ‖v‖)]
  have hdrift : -(gamma * inner ℝ g (x - xStar)) ≤
      -(mu * gamma / 2) * ‖x - xStar‖ ^ 2 + lam * gamma - gamma * inner ℝ u₂ (xH - xStar) +
      3 * gamma ^ 2 / 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
    have hlb : ‖x - xStar‖ ^ 2 / 2 - gamma ^ 2 * ‖v‖ ^ 2 ≤ ‖xH - xStar‖ ^ 2 := by
      have h1 := norm_sub_sq_real (x - xStar) (gamma • v)
      have h2 := norm_sub_sq_real (x - xStar) ((2 * gamma) • v)
      simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1 h2
      rw [show xH - xStar = (x - xStar) - gamma • v by simp only [xH, segHalfStep_apply, v]; abel]
      linarith [sq_nonneg ‖(x - xStar) - (2 * gamma) • v‖]
    have hb : -gamma * inner ℝ (V xH) (xH - xStar) ≤
        -(mu * gamma / 2) * ‖x - xStar‖ ^ 2 + mu * gamma ^ 3 * ‖v‖ ^ 2 + lam * gamma := by
      nlinarith [hwqsm.bound xH, hg, mul_nonneg hmu.le hg.le]
    have hc : -(gamma * inner ℝ g (x - xStar)) = -gamma * inner ℝ (V xH) (xH - xStar) -
        gamma * inner ℝ u₂ (xH - xStar) - gamma ^ 2 / 2 * (‖g‖ ^ 2 + ‖v‖ ^ 2 - ‖g - v‖ ^ 2) := by
      rw [hinn]; linear_combination -(gamma ^ 2 / 2) * norm_sub_sq_real g v
    nlinarith [sq_nonneg gamma, sq_nonneg ‖g‖,
      mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg gamma) zero_le_two) hcond) (sq_nonneg ‖v‖)]
  have hfull := norm_sub_sq_real (x - xStar) ((alpha * gamma) • g)
  rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (mul_pos ha0 hg).le, mul_pow,
    ← show segStep V alpha gamma x u₁ u₂ - xStar = (x - xStar) - (alpha * gamma) • g by
      simp only [segStep_apply, g, xH]; abel, real_inner_comm] at hfull
  linarith [mul_le_mul_of_nonneg_left haux (sq_nonneg alpha), mul_le_mul_of_nonneg_left hdrift
    (mul_nonneg (mul_nonneg zero_le_two ha0.le) (sub_nonneg.mpr ha1.le))]

/-- Sharp stationary second-moment bound for SEG on `0 < gamma < 1 / (2 * mu + √3 * ell)`. -/
theorem seg_stationary_norm_sub_sq_le_sharp
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell sigma alpha gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (hgp : 0 < gamma) (hgl : gamma < 1 / (2 * mu + Real.sqrt 3 * ell))
    (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π]
    (hπ : (segKernel V alpha gamma νU).Invariant π) :
    ∫ x, ‖x - xStar‖ ^ 2 ∂π ≤ (2 * lam + 6 * gamma * sigma ^ 2) / ((1 - alpha) * mu) := by
  obtain ⟨_, _, hmean, hvar⟩ := isZeroMeanBoundedVarNoise_iff.mp hνU
  have hV := hlip.measurable; have hmu := hwqsm.mu_pos; have ha1p : 0 < 1 - alpha := sub_pos.mpr ha1
  let c₁ : ℝ := 1 - alpha * (1 - alpha) * gamma * mu
  let K : ℝ := alpha * (2 * lam * gamma + 6 * gamma ^ 2 * sigma ^ 2)
  have hc1_lt : c₁ < 1 := by dsimp [c₁]; nlinarith [mul_pos (mul_pos ha0 ha1p) (mul_pos hgp hmu)]
  have hK0 : 0 ≤ K := by have := hwqsm.lam_nonneg; dsimp [K]; positivity
  have hsq : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - xStar‖ ^ 2) :=
    (continuous_id.sub continuous_const).norm.pow 2
  have htri := measurable_segStep_triple hV alpha gamma
  obtain ⟨_, _, _, _, h_qd⟩ := segKernel_energy_quasi_descent hwqsm hlip hνU ha0 ha1 hgp hgl
  have hdrift : ∀ x, Integrable (fun y ↦ ‖y - xStar‖ ^ 2) (segKernel V alpha gamma νU x) ∧
      ∫ y, ‖y - xStar‖ ^ 2 ∂(segKernel V alpha gamma νU x) ≤ c₁ * ‖x - xStar‖ ^ 2 + K := fun x ↦ by
    have hint : Integrable (fun y ↦ ‖y - xStar‖ ^ 2) (segKernel V alpha gamma νU x) :=
      (show (fun y ↦ ‖y - xStar‖ ^ 2) = fun y ↦ lyapunovEnergy xStar y - 1 from
        funext fun y ↦ by rw [lyapunovEnergy_apply]; ring) ▸ (h_qd x).1.sub (integrable_const 1)
    refine ⟨hint, ?_⟩
    let κ₁ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
      ((Kernel.id ×ₖ νU.comap (fun p ↦ segHalfStep V gamma p.1 p.2)
          (measurable_uncurry_segHalfStep hV gamma)).map
        (fun q ↦ segStep V alpha gamma q.1.1 q.1.2 q.2)).comap (Prod.mk x) measurable_prodMk_left
    have hκ₁ : ∀ u₁, κ₁ u₁ = (νU (segHalfStep V gamma x u₁)).map (segStep V alpha gamma x u₁) :=
      fun u₁ ↦ by
        simp only [κ₁, Kernel.comap_apply, Kernel.map_apply _ htri, Kernel.prod_apply,
          Kernel.id_apply]
        rw [Measure.dirac_prod, Measure.map_map htri measurable_prodMk_left]; rfl
    have hbind : segKernel V alpha gamma νU x = (νU x).bind κ₁ := (segKernel_apply hV alpha gamma
      νU x).trans (Measure.bind_congr_right (Filter.Eventually.of_forall fun u₁ ↦ (hκ₁ u₁).symm))
    have hm₂ : ∀ u₁, Measurable (segStep V alpha gamma x u₁) :=
      fun u₁ ↦ htri.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
    have hout : Integrable (fun u₁ ↦ ∫ y, ‖y - xStar‖ ^ 2 ∂(κ₁ u₁)) (νU x) :=
      ((Measure.integrable_bind_iff κ₁.measurable hsq.aestronglyMeasurable).mp
        (hbind ▸ hint)).2.congr (Filter.Eventually.of_forall fun u₁ ↦ integral_congr_ae
        (Filter.Eventually.of_forall fun y ↦ Real.norm_of_nonneg (sq_nonneg _)))
    have hinner : ∀ u₁, ∫ y, ‖y - xStar‖ ^ 2 ∂(κ₁ u₁) ≤ c₁ * ‖x - xStar‖ ^ 2 +
        2 * alpha * lam * gamma + 3 * alpha * gamma ^ 2 * (‖u₁‖ ^ 2 + sigma ^ 2) := fun u₁ ↦ by
      rw [hκ₁ u₁, integral_map (hm₂ u₁).aemeasurable hsq.aestronglyMeasurable]
      let xH := segHalfStep V gamma x u₁; let a := x - xStar - (alpha * gamma) • V xH
      have hu : Integrable (fun u₂ ↦ u₂) (νU xH) := (hmean xH).1
      have hst : (fun u₂ ↦ ‖segStep V alpha gamma x u₁ u₂ - xStar‖ ^ 2) =
          fun u₂ ↦ ‖a - (alpha * gamma) • u₂‖ ^ 2 := funext fun u₂ ↦
        congrArg (fun z ↦ ‖z‖ ^ 2) (by simp only [segStep_apply, a, xH, smul_add]; abel)
      have hmap : Integrable (fun u₂ ↦ ‖segStep V alpha gamma x u₁ u₂ - xStar‖ ^ 2) (νU xH) :=
        hst.symm ▸ (integrable_and_integral_norm_sub_smul_sq (hmean xH) (hvar xH).1 a _).1
      let B₀ : ℝ :=
        c₁ * ‖x - xStar‖ ^ 2 + 2 * alpha * lam * gamma + 3 * alpha * gamma ^ 2 * ‖u₁‖ ^ 2
      have h12 : Integrable (fun u₂ ↦ B₀ + 3 * alpha * gamma ^ 2 * ‖u₂‖ ^ 2) (νU xH) :=
        (integrable_const B₀).add ((hvar xH).1.const_mul _)
      have h3 : Integrable (fun u₂ ↦ 2 * alpha * gamma * inner ℝ u₂ (xH - xStar)) (νU xH) :=
        (hu.inner_const (xH - xStar)).const_mul _
      have h123 : Integrable (fun u₂ ↦ B₀ + 3 * alpha * gamma ^ 2 * ‖u₂‖ ^ 2 -
          2 * alpha * gamma * inner ℝ u₂ (xH - xStar)) (νU xH) := h12.sub h3
      have hle := integral_mono hmap h123 fun u₂ ↦ by
        have hs := segStep_norm_sub_sq_sharp_le hwqsm hlip ha0 ha1 hgp hgl.le x u₁ u₂
        dsimp only [B₀, c₁, xH] at *; linarith
      rw [integral_sub h12 h3, integral_add (integrable_const B₀) ((hvar xH).1.const_mul _),
        integral_const, integral_const_mul, integral_const_mul,
        show (fun u₂ ↦ inner ℝ u₂ (xH - xStar)) = fun u₂ ↦ inner ℝ (xH - xStar) u₂ from
          funext fun u₂ ↦ real_inner_comm _ _, integral_inner hu _, (hmean xH).2,
        inner_zero_right, mul_zero, sub_zero, probReal_univ, smul_eq_mul, one_mul] at hle
      dsimp [B₀] at hle
      linarith [mul_le_mul_of_nonneg_left (hvar xH).2 (by positivity : 0 ≤ 3 * alpha * gamma ^ 2)]
    let D₀ : ℝ :=
      c₁ * ‖x - xStar‖ ^ 2 + 2 * alpha * lam * gamma + 3 * alpha * gamma ^ 2 * sigma ^ 2
    have hdom : Integrable (fun u₁ ↦ D₀ + 3 * alpha * gamma ^ 2 * ‖u₁‖ ^ 2) (νU x) :=
      (integrable_const D₀).add ((hvar x).1.const_mul _)
    have hmono := integral_mono hout hdom fun u₁ ↦ by have := hinner u₁; dsimp [D₀]; linarith
    rw [integral_add (integrable_const D₀) ((hvar x).1.const_mul _), integral_const,
      integral_const_mul, probReal_univ, smul_eq_mul, one_mul] at hmono
    rw [hbind, Measure.integral_bind κ₁.measurable.aemeasurable (hbind ▸ hint)]
    dsimp [D₀, K] at *
    linarith [mul_le_mul_of_nonneg_left (hvar x).2 (by positivity : 0 ≤ 3 * alpha * gamma ^ 2)]
  refine (integrable_and_integral_le_of_drift_invariant hsq.measurable (fun _ ↦ sq_nonneg _)
    hc1_lt hK0 hdrift hπ).2.trans_eq ?_
  dsimp only [c₁, K]; field_simp [ha0.ne', ha1p.ne', hmu.ne', hgp.ne']; ring

/-! ### 3. Main Ergodicity and Bias Theorems (`thm:close`, `thm:close-app`) -/

private lemma lipschitz_abs_integral_sub_le (xStar : EuclideanSpace ℝ (Fin d))
    {π : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure π]
    (hdiff : Integrable (fun x ↦ ‖x - xStar‖ ^ 2) π) {D : ℝ} (hD : ∫ x, ‖x - xStar‖ ^ 2 ∂π ≤ D)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {Lφ : ℝ} (hLφ : 0 ≤ Lφ)
    (hLip : ∀ x y, |φ x - φ y| ≤ Lφ * ‖x - y‖) :
    Integrable φ π ∧ |∫ x, φ x ∂π - φ xStar| ≤ Lφ * Real.sqrt D := by
  have hcont : Continuous φ := (show LipschitzWith ⟨Lφ, hLφ⟩ φ from
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by rw [Real.dist_eq, dist_eq_norm]; exact hLip x y
    ).continuous
  have hnorm1 : Integrable (fun x ↦ ‖x - xStar‖) π :=
    (((integrable_const 1).add hdiff).div_const 2).mono'
      (continuous_id.sub continuous_const).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (‖x - xStar‖ - 1)])
  have hφ_int : Integrable φ π := ((integrable_const |φ xStar|).add (hnorm1.const_mul Lφ)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
      linarith [abs_sub_abs_le_abs_sub (φ x) (φ xStar), hLip x xStar])
  refine ⟨hφ_int, ?_⟩
  let m : ℝ := ∫ x, ‖x - xStar‖ ∂π
  have hm_int : Integrable (fun x ↦ 2 * m * ‖x - xStar‖) π := hnorm1.const_mul (2 * m)
  have hsub : Integrable (fun x ↦ ‖x - xStar‖ ^ 2 - 2 * m * ‖x - xStar‖) π := hdiff.sub hm_int
  have hvar : 0 ≤ ∫ x, (‖x - xStar‖ - m) ^ 2 ∂π := integral_nonneg fun _ ↦ sq_nonneg _
  rw [show (fun x ↦ (‖x - xStar‖ - m) ^ 2) = fun x ↦ ‖x - xStar‖ ^ 2 - 2 * m * ‖x - xStar‖ + m ^ 2
      from funext fun x ↦ by ring, integral_add hsub (integrable_const _),
    integral_sub hdiff hm_int, integral_const_mul, integral_const, smul_eq_mul, probReal_univ,
    one_mul] at hvar
  have hm_sq : m ^ 2 ≤ ∫ x, ‖x - xStar‖ ^ 2 ∂π := by
    change 0 ≤ ∫ x, ‖x - xStar‖ ^ 2 ∂π - 2 * m * m + m ^ 2 at hvar; linarith
  have hm_le : m ≤ Real.sqrt D :=
    (Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (hm_sq.trans hD))
  calc |∫ x, φ x ∂π - φ xStar| = |∫ x, (φ x - φ xStar) ∂π| := by
        rw [integral_sub hφ_int (integrable_const _), integral_const, smul_eq_mul, probReal_univ,
          one_mul]
    _ ≤ ∫ x, |φ x - φ xStar| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ x, Lφ * ‖x - xStar‖ ∂π :=
        integral_mono (hφ_int.sub (integrable_const _)).abs (hnorm1.const_mul Lφ) (hLip · xStar)
    _ = Lφ * m := integral_const_mul Lφ _
    _ ≤ Lφ * Real.sqrt D := mul_le_mul_of_nonneg_left hm_le hLφ

private lemma thm_close_of_moment
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    {xStar : EuclideanSpace ℝ (Fin d)} {D_ub : ℝ}
    (hE_pow : ∀ x₀ t, Integrable (fun y ↦ 1 + Real.sqrt (lyapunovEnergy xStar y)) ((κ ^ t) x₀))
    (hwtv : ∃ π : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π', IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      Integrable (lyapunovEnergy xStar) π ∧
      Integrable (fun x ↦ Real.sqrt (lyapunovEnergy xStar x)) π ∧
      ∃ M > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin d)) (n : ℕ),
        weightedTVDist (fun y ↦ 1 + Real.sqrt (lyapunovEnergy xStar y)) ((κ ^ n) x) π ≤
          M * (1 + Real.sqrt (lyapunovEnergy xStar x)) * ρ ^ n)
    (hmom : ∀ (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π],
      κ.Invariant π → ∫ x, ‖x - xStar‖ ^ 2 ∂π ≤ D_ub) :
    ∃ π : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π', IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      Integrable (fun x ↦ ‖x‖ ^ 2) π ∧ Integrable (fun x ↦ ‖x - xStar‖ ^ 2) π ∧
      (∃ D ≥ 0, D ≤ D_ub ∧ ∫ x, ‖x - xStar‖ ^ 2 ∂π ≤ D ∧
        (∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Lφ : ℝ), 0 ≤ Lφ →
          (∀ x y, |φ x - φ y| ≤ Lφ * ‖x - y‖) →
            Integrable φ π ∧ |∫ x, φ x ∂π - φ xStar| ≤ Lφ * Real.sqrt D)) ∧
      ((∃ ρ_tv ∈ Set.Ioo (0 : ℝ) 1, ∃ R_tv > 0, ∀ x₀ t,
          tvDist ((κ ^ t) x₀) π ≤ R_tv * (1 + Real.sqrt (lyapunovEnergy xStar x₀)) * ρ_tv ^ t) ∧
       (∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Lφ : ℝ), Measurable φ → 0 < Lφ →
          (∀ x, |φ x| ≤ Lφ * (1 + ‖x‖)) →
            Integrable φ π ∧ (∀ x₀ t, Integrable φ ((κ ^ t) x₀)) ∧
            ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ x₀, ∃ C > 0, ∀ t,
              |∫ y, φ y ∂((κ ^ t) x₀) - ∫ y, φ y ∂π| ≤ C * ρ ^ t)) := by
  obtain ⟨π, hp, hi, hu, hE, hsE, M, hM, ρ, hρ, hbound⟩ := hwtv
  have hdiff : Integrable (fun x ↦ ‖x - xStar‖ ^ 2) π :=
    (show (fun x ↦ ‖x - xStar‖ ^ 2) = fun x ↦ lyapunovEnergy xStar x - 1 from
      funext fun x ↦ by rw [lyapunovEnergy_apply]; ring) ▸ hE.sub (integrable_const 1)
  have hnorm2 : Integrable (fun x ↦ ‖x‖ ^ 2) π :=
    ((hdiff.const_mul 2).add (integrable_const (2 * ‖xStar‖ ^ 2))).mono'
      (continuous_norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) ((sub_add_cancel x xStar) ▸
          norm_add_le (x - xStar) xStar) 2, sq_nonneg (‖x - xStar‖ - ‖xStar‖)])
  have hWπ := (integrable_const 1).add hsE
  refine ⟨π, hp, hi, hu, hnorm2, hdiff,
    ⟨∫ x, ‖x - xStar‖ ^ 2 ∂π, integral_nonneg fun _ ↦ sq_nonneg _, hmom π hi, le_rfl,
      fun φ Lφ hLφ hLip ↦ lipschitz_abs_integral_sub_le xStar hdiff le_rfl hLφ hLip⟩,
    ⟨ρ, hρ, M, hM, fun x₀ t ↦ (tvDist_le_weightedTVDist
      (fun y ↦ le_add_of_nonneg_right (Real.sqrt_nonneg _)) (hE_pow x₀ t) hWπ).trans
      (hbound x₀ t)⟩, fun φ Lφ hφ hLφ hφb ↦ ?_⟩
  let S : ℝ := Lφ * Real.sqrt 2 * (1 + ‖xStar‖)
  have hS : 0 < S := mul_pos (mul_pos hLφ (Real.sqrt_pos.mpr (by norm_num))) (by positivity)
  have hdom := linearGrowth_le_sqrt_lyapunovEnergy xStar hLφ.le hφb
  have hint {μ} (hW : Integrable (fun y ↦ 1 + Real.sqrt (lyapunovEnergy xStar y)) μ) :
      Integrable φ μ := (hW.const_mul S).mono' hφ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hdom y)
  refine ⟨hint hWπ, fun x₀ t ↦ hint (hE_pow x₀ t), ρ, hρ, fun x₀ ↦
    ⟨S * M * (1 + Real.sqrt (lyapunovEnergy xStar x₀)),
      mul_pos (mul_pos hS hM) (by positivity), fun t ↦ ?_⟩⟩
  have hwt := (abs_integral_sub_le_weightedTVDist (hE_pow x₀ t) hWπ (hφ.const_mul S⁻¹) fun y ↦ by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hS)]; exact (inv_mul_le_iff₀ hS).mpr (hdom y)).trans
    (hbound x₀ t)
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hS)] at hwt
  exact ((inv_mul_le_iff₀ hS).mp hwt).trans_eq (by ring)

private lemma sgda_D_le_bound {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L sigma gamma : ℝ}
    (hmu : 0 < mu) :
    (4 * lam + (6 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2) * gamma) / mu ≤
      (4 + 6 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2) * (max lam gamma / mu) :=
  (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left (le_max_left lam gamma)
    (by norm_num)) (mul_le_mul_of_nonneg_left (le_max_right lam gamma) (by positivity))) hmu.le
    ).trans_eq (by ring)

private lemma seg_D_le_bound {mu lam sigma alpha gamma : ℝ} (hmu : 0 < mu) (ha1 : 0 < 1 - alpha) :
    (2 * lam + 6 * gamma * sigma ^ 2) / ((1 - alpha) * mu) ≤
      ((2 + 6 * sigma ^ 2) / (1 - alpha)) * (max lam gamma / mu) := by
  rw [div_mul_div_comm]
  exact div_le_div_of_nonneg_right (by
    nlinarith [le_max_left lam gamma, le_max_right lam gamma, sq_nonneg sigma])
    (mul_pos ha1 hmu).le

/-- **Main ergodicity and stationary bias theorem for SGDA** (`thm:close` / `thm:close-app`). -/
theorem thm_close_sgda
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (hgp : 0 < gamma) (hgl : gamma < mu / L ^ 2) :
    ∃ π : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure π ∧ (sgdaKernel V gamma νU).Invariant π ∧
      (∀ π', IsProbabilityMeasure π' → (sgdaKernel V gamma νU).Invariant π' → π' = π) ∧
      Integrable (fun x ↦ ‖x‖ ^ 2) π ∧ Integrable (fun x ↦ ‖x - xStar‖ ^ 2) π ∧
      (∃ D ≥ 0, D ≤ (4 + 6 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2) * (max lam gamma / mu) ∧
        ∫ x, ‖x - xStar‖ ^ 2 ∂π ≤ D ∧ (∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Lφ : ℝ),
          0 ≤ Lφ → (∀ x y, |φ x - φ y| ≤ Lφ * ‖x - y‖) →
            Integrable φ π ∧ |∫ x, φ x ∂π - φ xStar| ≤ Lφ * Real.sqrt D)) ∧
      ((∃ ρ_tv ∈ Set.Ioo (0 : ℝ) 1, ∃ R_tv > 0, ∀ x₀ t,
          tvDist (((sgdaKernel V gamma νU) ^ t) x₀) π ≤
            R_tv * (1 + Real.sqrt (lyapunovEnergy xStar x₀)) * ρ_tv ^ t) ∧
       (∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Lφ : ℝ),
          Measurable φ → 0 < Lφ → (∀ x, |φ x| ≤ Lφ * (1 + ‖x‖)) →
            Integrable φ π ∧ (∀ x₀ t, Integrable φ (((sgdaKernel V gamma νU) ^ t) x₀)) ∧
            ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ x₀, ∃ C > 0, ∀ t,
              |∫ y, φ y ∂(((sgdaKernel V gamma νU) ^ t) x₀) - ∫ y, φ y ∂π| ≤ C * ρ ^ t)) :=
  have : IsMarkovKernel νU := hdecomp.isMarkovKernel
  thm_close_of_moment
    (fun x₀ t ↦ (sgdaKernel_pow_integrable_sqrt_energy hV hwqsm hlg hνU hgp hgl x₀ t).2)
    (sgdaKernel_sqrt_energy_weightedTVDist hV hwqsm hlg hνU hdecomp hgp hgl)
    fun π _ hπ ↦ (sgda_stationary_norm_sub_sq_le_lt hV hwqsm hlg hνU hgp hgl π hπ).trans
      (sgda_D_le_bound hwqsm.mu_pos)

/-- **Main ergodicity and stationary bias theorem for SEG** (`thm:close` / `thm:close-app`). -/
theorem thm_close_seg
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell sigma alpha gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (ha0 : 0 < alpha) (ha1 : alpha < 1) (hgp : 0 < gamma)
    (hgl : gamma < 1 / (2 * mu + Real.sqrt 3 * ell)) :
    ∃ π : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure π ∧ (segKernel V alpha gamma νU).Invariant π ∧
      (∀ π', IsProbabilityMeasure π' → (segKernel V alpha gamma νU).Invariant π' → π' = π) ∧
      Integrable (fun x ↦ ‖x‖ ^ 2) π ∧ Integrable (fun x ↦ ‖x - xStar‖ ^ 2) π ∧
      (∃ D ≥ 0, D ≤ ((2 + 6 * sigma ^ 2) / (1 - alpha)) * (max lam gamma / mu) ∧
        ∫ x, ‖x - xStar‖ ^ 2 ∂π ≤ D ∧ (∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Lφ : ℝ),
          0 ≤ Lφ → (∀ x y, |φ x - φ y| ≤ Lφ * ‖x - y‖) →
            Integrable φ π ∧ |∫ x, φ x ∂π - φ xStar| ≤ Lφ * Real.sqrt D)) ∧
      ((∃ ρ_tv ∈ Set.Ioo (0 : ℝ) 1, ∃ R_tv > 0, ∀ x₀ t,
          tvDist (((segKernel V alpha gamma νU) ^ t) x₀) π ≤
            R_tv * (1 + Real.sqrt (lyapunovEnergy xStar x₀)) * ρ_tv ^ t) ∧
       (∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Lφ : ℝ),
          Measurable φ → 0 < Lφ → (∀ x, |φ x| ≤ Lφ * (1 + ‖x‖)) →
            Integrable φ π ∧ (∀ x₀ t, Integrable φ (((segKernel V alpha gamma νU) ^ t) x₀)) ∧
            ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ x₀, ∃ C > 0, ∀ t,
              |∫ y, φ y ∂(((segKernel V alpha gamma νU) ^ t) x₀) - ∫ y, φ y ∂π| ≤ C * ρ ^ t)) :=
  have : IsMarkovKernel νU := hdecomp.isMarkovKernel
  thm_close_of_moment
    (fun x₀ t ↦ (segKernel_pow_integrable_sqrt_energy hwqsm hlip hνU ha0 ha1 hgp hgl x₀ t).2)
    (segKernel_sqrt_energy_weightedTVDist hwqsm hlip hνU hdecomp ha0 ha1 hgp hgl)
    fun π _ hπ ↦ (seg_stationary_norm_sub_sq_le_sharp hwqsm hlip hνU ha0 ha1 hgp hgl π hπ).trans
      (seg_D_le_bound hwqsm.mu_pos (sub_pos.mpr ha1))

/-- **Unified ergodicity and stationary bias theorem** (`thm:close`, `thm:close-app`). -/
theorem thm_close
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    {mu lam sigma : ℝ} {νU κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hνU : IsZeroMeanBoundedVarNoise νU sigma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (halg :
      (∃ L gamma : ℝ, Measurable V ∧ HasLinearGrowth V L ∧
        0 < gamma ∧ gamma < mu / L ^ 2 ∧ κ = sgdaKernel V gamma νU) ∨
      (∃ ell alpha gamma : ℝ, IsLipschitzOp V ell ∧ 0 < alpha ∧ alpha < 1 ∧
        0 < gamma ∧ gamma < 1 / (2 * mu + Real.sqrt 3 * ell) ∧ κ = segKernel V alpha gamma νU)) :
    ∃ π : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π', IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      Integrable (fun x ↦ ‖x‖ ^ 2) π ∧ Integrable (fun x ↦ ‖x - xStar‖ ^ 2) π ∧
      (∃ D ≥ 0, ∫ x, ‖x - xStar‖ ^ 2 ∂π ≤ D ∧
        (∀ {L gamma : ℝ}, Measurable V → HasLinearGrowth V L → 0 < gamma →
          gamma < mu / L ^ 2 → κ = sgdaKernel V gamma νU →
            D ≤ (4 + 6 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2) * (max lam gamma / mu)) ∧
        (∀ {ell alpha gamma : ℝ}, IsLipschitzOp V ell → 0 < alpha → alpha < 1 → 0 < gamma →
          gamma < 1 / (2 * mu + Real.sqrt 3 * ell) → κ = segKernel V alpha gamma νU →
            D ≤ ((2 + 6 * sigma ^ 2) / (1 - alpha)) * (max lam gamma / mu)) ∧
        (∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Lφ : ℝ),
          0 ≤ Lφ → (∀ x y, |φ x - φ y| ≤ Lφ * ‖x - y‖) →
            Integrable φ π ∧ |∫ x, φ x ∂π - φ xStar| ≤ Lφ * Real.sqrt D)) ∧
      ((∃ ρ_tv ∈ Set.Ioo (0 : ℝ) 1, ∃ R_tv > 0, ∀ x₀ t,
          tvDist ((κ ^ t) x₀) π ≤ R_tv * (1 + Real.sqrt (lyapunovEnergy xStar x₀)) * ρ_tv ^ t) ∧
       (∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Lφ : ℝ),
          Measurable φ → 0 < Lφ → (∀ x, |φ x| ≤ Lφ * (1 + ‖x‖)) →
            Integrable φ π ∧ (∀ x₀ t, Integrable φ ((κ ^ t) x₀)) ∧
            ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ x₀, ∃ C > 0, ∀ t,
              |∫ y, φ y ∂((κ ^ t) x₀) - ∫ y, φ y ∂π| ≤ C * ρ ^ t)) := by
  rcases halg with ⟨L, gamma, hV, hlg, hgp, hgl, hκ⟩ |
      ⟨ell, alpha, gamma, hlip, ha0, ha1, hgp, hgl, hκ⟩ <;>
  · first
    | obtain ⟨π, hp, hi, hu, hnorm2, hdiff, _, hp2⟩ :=
        hκ.symm ▸ thm_close_sgda hV hwqsm hlg hνU hdecomp hgp hgl
    | obtain ⟨π, hp, hi, hu, hnorm2, hdiff, _, hp2⟩ :=
        hκ.symm ▸ thm_close_seg hwqsm hlip hνU hdecomp ha0 ha1 hgp hgl
    exact ⟨π, hp, hi, hu, hnorm2, hdiff, ⟨∫ x, ‖x - xStar‖ ^ 2 ∂π, integral_nonneg fun _ ↦
      sq_nonneg _, le_rfl,
      fun hV' hlg' hgp' hgl' hκ' ↦ (sgda_stationary_norm_sub_sq_le_lt hV' hwqsm hlg' hνU hgp' hgl'
        _ (hκ' ▸ hi)).trans (sgda_D_le_bound hwqsm.mu_pos),
      fun hlip' ha0' ha1' hgp' hgl' hκ' ↦ (seg_stationary_norm_sub_sq_le_sharp hwqsm hlip' hνU ha0'
        ha1' hgp' hgl' _ (hκ' ▸ hi)).trans (seg_D_le_bound hwqsm.mu_pos (sub_pos.mpr ha1')),
      fun φ Lφ hLφ hLip ↦ lipschitz_abs_integral_sub_le xStar hdiff le_rfl hLφ hLip⟩, hp2⟩

end Papers.arxiv_2306_16502
