module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijun Ning, Zhongquan Tan, "The asymptotic
   relation between the first crossing point and the last exit time of Gaussian order statistics
   sequences", arXiv:2303.01088, https://arxiv.org/abs/2303.01088. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01088.VeryStrongTruncation
import PaperLib.Probability.Gaussian.PolyaKernel
import PaperLib.Probability.Gaussian.BivariateComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Convex-Decomposition Upper Bound for Very Strongly Dependent Gaussian Sequences

This file formalizes the Paley–Zygmund second-moment upper bound on truncated window events for
Theorem 2.3 of Ning and Tan, *"The asymptotic relation between the first crossing point and the
last exit time of Gaussian order statistics sequences"* (`arXiv:2303.01088v1`). All results use
standard Lean axioms.

## Main results

* `theorem_2_3_upper_bound`: asymptotic upper bound for Theorem 2.3 via Pólya convex
  decomposition and the Paley–Zygmund second-moment method.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2303_01088

public section

/-! ### Paley–Zygmund Second-Moment Bound and Theorem 2.3 Upper Bound -/

private theorem tendsto_log_inv_atTop_nhdsGT :
    Tendsto (fun β : ℝ ↦ Real.log β⁻¹) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

private theorem sum_inv_sqrt_Ico_le (m : ℕ) :
    ∑ d ∈ Finset.Ico 1 m, (Real.sqrt d)⁻¹ ≤ 2 * Real.sqrt m := by
  have hIcc : ∀ n : ℕ, ∑ d ∈ Finset.Icc 1 n, (Real.sqrt d)⁻¹ ≤ 2 * Real.sqrt n := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by ext d; simp; omega,
        Finset.sum_insert (by simp)]
      have hsq1 : 0 < Real.sqrt (k + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
      have hprod : Real.sqrt k * Real.sqrt (k + 1 : ℕ) ≤ (k : ℝ) + 1 / 2 := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_le_left (by positivity)]
        push_cast; nlinarith
      have hdiv : (2 * Real.sqrt k * Real.sqrt (k + 1 : ℕ) + 1) / Real.sqrt (k + 1 : ℕ) ≤
          2 * Real.sqrt (k + 1 : ℕ) := by
        rw [div_le_iff₀ hsq1, mul_assoc (2 : ℝ) (Real.sqrt (k + 1 : ℕ)),
          Real.mul_self_sqrt (Nat.cast_nonneg _)]
        push_cast at hprod ⊢; linarith
      rw [add_div, one_div, mul_div_cancel_right₀ _ hsq1.ne'] at hdiv; linarith
  exact (Finset.sum_le_sum_of_subset_of_nonneg (fun _ h ↦ Finset.mem_Icc.mpr
    ⟨(Finset.mem_Ico.mp h).1, (Finset.mem_Ico.mp h).2.le⟩) (fun _ _ _ ↦ by positivity)).trans
    (hIcc m)

private theorem log_mul_rpow_le {t η : ℝ} (ht : 1 ≤ t) (hη : η ≤ 1 / 4) :
    Real.log t * t ^ η ≤ 4 * Real.sqrt t := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hlog : Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos (1 / 4 : ℝ))
    rw [Real.log_rpow ht_pos] at h1; linarith
  refine (mul_le_mul hlog (Real.rpow_le_rpow_of_exponent_le ht hη)
    (Real.rpow_nonneg ht_pos.le η) (by positivity)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add ht_pos, show (1 / 4 : ℝ) + (1 / 4 : ℝ) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow]

private theorem gaussianQ_ge_of_one_le {U : ℝ} (hU : 1 ≤ U) :
    (2 * Real.sqrt (2 * Real.pi) * U)⁻¹ * Real.exp (-U ^ 2 / 2) ≤ gaussianQ U := by
  have hU0 : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have h2U : (2 * U)⁻¹ ≤ U / (U ^ 2 + 1) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [show (2 * Real.sqrt (2 * Real.pi) * U)⁻¹ * Real.exp (-U ^ 2 / 2) =
    (2 * U)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-U ^ 2 / 2)) by
      field_simp [hU0.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']]
  exact mul_le_mul_of_nonneg_right (h2U.trans (div_add_one_lt_millsRatio U).le) (by positivity)

private theorem bivariate_sub_mul_div_sq_le {U ϱ δ : ℝ} (hU : 1 ≤ U)
    (hϱ0 : 0 ≤ ϱ) (hϱδ : ϱ ≤ δ) (hδ1 : δ < 1) :
    ((bivariateStdNormal ϱ).real (Set.Ioi U ×ˢ Set.Ioi U) - (gaussianQ U) ^ 2) /
      (gaussianQ U) ^ 2 ≤
      (4 / Real.sqrt (1 - δ ^ 2)) * (ϱ * U ^ 2) * Real.exp (ϱ * U ^ 2 / (1 + ϱ)) := by
  have hϱ1 : ϱ < 1 := lt_of_le_of_lt hϱδ hδ1; have hU0 : 0 < U := by linarith
  have hnum := bivariateStdNormal_Ioi_sub_mul_le U U hϱ0 hϱ1; rw [← sq] at hnum
  have hQsq : (8 * Real.pi * U ^ 2)⁻¹ * Real.exp (-U ^ 2) ≤ (gaussianQ U) ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (gaussianQ_ge_of_one_le hU) 2)
    rw [mul_pow, inv_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
      show (2 : ℝ) ^ 2 * (2 * Real.pi) * U ^ 2 = 8 * Real.pi * U ^ 2 by ring,
      show ((2 : ℕ) : ℝ) * (-U ^ 2 / 2) = -U ^ 2 by norm_num; ring]
  have h1mδ : 0 < 1 - δ ^ 2 := by nlinarith
  have hsqrt_le : Real.sqrt (1 - δ ^ 2) ≤ Real.sqrt (1 - ϱ ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  refine (div_le_div₀ (by positivity) hnum (by positivity) hQsq).trans ?_
  have hexp_eq : Real.exp (-(U ^ 2 + U ^ 2) / (2 * (1 + ϱ))) / Real.exp (-U ^ 2) =
      Real.exp (ϱ * U ^ 2 / (1 + ϱ)) := by
    rw [← Real.exp_sub]; congr 1; field_simp [show 1 + ϱ ≠ 0 by linarith]; ring
  rw [show (ϱ / (2 * Real.pi * Real.sqrt (1 - ϱ ^ 2)) *
        Real.exp (-(U ^ 2 + U ^ 2) / (2 * (1 + ϱ)))) /
        ((8 * Real.pi * U ^ 2)⁻¹ * Real.exp (-U ^ 2)) =
      (4 / Real.sqrt (1 - ϱ ^ 2)) * (ϱ * U ^ 2) * Real.exp (ϱ * U ^ 2 / (1 + ϱ)) by
    rw [← hexp_eq]
    field_simp [(Real.sqrt_pos.mpr (by nlinarith : 0 < 1 - ϱ ^ 2)).ne', Real.pi_ne_zero,
      (Real.exp_pos _).ne', hU0.ne']; ring]
  gcongr

private theorem bivariate_div_gaussianQ_le {U ϱ δ : ℝ} (hU : 1 ≤ U)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hϱ0 : 0 ≤ ϱ) (hϱδ : ϱ ≤ δ) :
    (bivariateStdNormal ϱ).real (Set.Ioi U ×ˢ Set.Ioi U) / gaussianQ U ≤
      (2 * Real.sqrt (2 * Real.pi) * bivariateTailConst δ) *
        Real.exp (-((1 - δ) / (2 * (1 + δ))) * U ^ 2) := by
  have hU0 : 0 < U := by linarith
  have hC_nn : 0 ≤ bivariateTailConst δ := (bivariateTailConst_pos hδ0 hδ1).le
  have hexp_mono :
      Real.exp (-(U ^ 2 + U ^ 2) / (2 * (1 + |ϱ|))) ≤ Real.exp (-U ^ 2 / (1 + δ)) := by
    apply Real.exp_le_exp.mpr; rw [abs_of_nonneg hϱ0]
    have h1 : -(U ^ 2 + U ^ 2) / (2 * (1 + ϱ)) = -(U ^ 2 / (1 + ϱ)) := by
      field_simp [show 1 + ϱ ≠ 0 by linarith]; ring
    have h2 : -U ^ 2 / (1 + δ) = -(U ^ 2 / (1 + δ)) := neg_div _ _
    linarith [div_le_div_of_nonneg_left (sq_nonneg U) (by linarith) (by linarith : 1 + ϱ ≤ 1 + δ)]
  have hnum' := (bivariateStdNormal_Ioi_le_of_le U U hδ0 hδ1
    (by rw [abs_of_nonneg hϱ0]; exact hϱδ) hU0 hU0).trans
    (mul_le_mul_of_nonneg_left hexp_mono (div_nonneg hC_nn (mul_nonneg hU0.le hU0.le)))
  refine (div_le_div₀ (mul_nonneg (div_nonneg hC_nn (mul_nonneg hU0.le hU0.le))
    (Real.exp_nonneg _)) hnum' (by positivity) (gaussianQ_ge_of_one_le hU)).trans ?_
  have hexp_ratio : Real.exp (-U ^ 2 / (1 + δ)) / Real.exp (-U ^ 2 / 2) =
      Real.exp (-((1 - δ) / (2 * (1 + δ))) * U ^ 2) := by
    rw [← Real.exp_sub]; congr 1; field_simp [show 1 + δ ≠ 0 by linarith]; ring
  rw [show (bivariateTailConst δ / (U * U) * Real.exp (-U ^ 2 / (1 + δ))) /
      ((2 * Real.sqrt (2 * Real.pi) * U)⁻¹ * Real.exp (-U ^ 2 / 2)) =
      (2 * Real.sqrt (2 * Real.pi) * bivariateTailConst δ) * U⁻¹ *
        Real.exp (-((1 - δ) / (2 * (1 + δ))) * U ^ 2) by
    rw [← hexp_ratio]
    field_simp [hU0.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
      (Real.exp_pos _).ne']]
  simpa only [mul_one] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (inv_le_one_of_one_le₀ hU) (mul_nonneg (by positivity) hC_nn)) (Real.exp_nonneg _)

private theorem paley_zygmund_block_le {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : ℤ → Ω' → ℝ} {ϱ : ℕ → ℝ}
    {m₁ : ℕ} (hm₁ : 1 ≤ m₁) (hZ_meas : ∀ i : ℤ, Measurable (Z i))
    (hZ_law : ∀ i : ℤ, HasLaw (Z i) (gaussianReal 0 1) P')
    (hpair : ∀ i j : ℤ, P'.map (fun ω ↦ (Z i ω, Z j ω)) = bivariateStdNormal (ϱ (i - j).natAbs))
    (hϱ0 : ∀ d ∈ Finset.Ico 1 m₁, 0 ≤ ϱ d) (hϱ1 : ∀ d ∈ Finset.Ico 1 m₁, ϱ d < 1) (U : ℝ) :
    P'.real {ω | ∀ k : Fin m₁, Z (k : ℤ) ω ≤ U} ≤
      ((m₁ : ℝ) * gaussianQ U)⁻¹ + (2 / ((m₁ : ℝ) * (gaussianQ U) ^ 2)) *
        ∑ d ∈ Finset.Ico 1 m₁,
          ((bivariateStdNormal (ϱ d)).real (Set.Ioi U ×ˢ Set.Ioi U) - (gaussianQ U) ^ 2) := by
  let p := gaussianQ U; have hp : 0 < p := gaussianQ_pos U
  have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁
  let μ := (m₁ : ℝ) * p; have hμ : 0 < μ := mul_pos hm1_pos hp
  let E : Fin m₁ → Set Ω' := fun k ↦ {ω | U < Z (k : ℤ) ω}
  have hE_meas : ∀ k : Fin m₁, MeasurableSet (E k) := fun k ↦
    measurableSet_lt measurable_const (hZ_meas (k : ℤ))
  have hE_prob : ∀ k : Fin m₁, P'.real (E k) = p := fun k ↦
    measureReal_Ioi_of_hasLaw_stdNormal (hZ_meas (k : ℤ)) (hZ_law (k : ℤ)) U
  let N : Ω' → ℝ := fun ω ↦ ∑ k : Fin m₁, (E k).indicator (fun _ ↦ (1 : ℝ)) ω
  have hN_int : Integrable N P' :=
    integrable_finsetSum _ fun k _ ↦ (integrable_const (1 : ℝ)).indicator (hE_meas k)
  have hN_mean : ∫ ω, N ω ∂P' = μ := by
    have hterm : ∀ k : Fin m₁, ∫ a, (E k).indicator (fun _ ↦ (1 : ℝ)) a ∂P' = p := fun k ↦ by
      rw [integral_indicator_const (1 : ℝ) (hE_meas k), smul_eq_mul, mul_one, hE_prob k]
    simp only [N]
    rw [integral_finsetSum _ fun k _ ↦ (integrable_const (1 : ℝ)).indicator (hE_meas k)]
    simp [hterm, μ]
  have hN_sq_eq : (fun ω ↦ (N ω) ^ 2) =
      fun ω ↦ ∑ j : Fin m₁, ∑ k : Fin m₁, (E j ∩ E k).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; dsimp only [N]; rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hj : ω ∈ E j <;> by_cases hk : ω ∈ E k <;> simp [hj, hk]
  have hN_sq_int : Integrable (fun ω ↦ (N ω) ^ 2) P' := by
    rw [hN_sq_eq]; exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      (integrable_const (1 : ℝ)).indicator ((hE_meas j).inter (hE_meas k))
  have hN_sq_mean : ∫ ω, (N ω) ^ 2 ∂P' = ∑ j : Fin m₁, ∑ k : Fin m₁, P'.real (E j ∩ E k) := by
    rw [hN_sq_eq, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      (integrable_const (1 : ℝ)).indicator ((hE_meas j).inter (hE_meas k))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦
      (integrable_const (1 : ℝ)).indicator ((hE_meas j).inter (hE_meas k))]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_indicator_const (1 : ℝ) ((hE_meas j).inter (hE_meas k)), smul_eq_mul, mul_one]
  let S : Set Ω' := {ω | ∀ k : Fin m₁, Z (k : ℤ) ω ≤ U}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ k : Fin m₁, {ω | Z (k : ℤ) ω ≤ U} by ext ω; simp [S]]
    exact MeasurableSet.iInter fun k ↦ measurableSet_le (hZ_meas (k : ℤ)) measurable_const
  have hcheb : μ ^ 2 * P'.real S ≤ ∫ ω, (N ω) ^ 2 ∂P' - μ ^ 2 := by
    have h1 := hN_sq_int.sub (hN_int.const_mul (2 * μ))
    have hsq_eq : (fun ω ↦ (N ω - μ) ^ 2) = fun ω ↦ ((N ω) ^ 2 - 2 * μ * N ω) + μ ^ 2 := by
      ext ω; ring
    have h2 : Integrable (fun ω ↦ (N ω - μ) ^ 2) P' := by
      rw [hsq_eq]; exact h1.add (integrable_const _)
    have hle := integral_mono ((integrable_const (μ ^ 2)).indicator hS_meas) h2 fun ω ↦ by
      by_cases hω : ω ∈ S
      · rw [Set.indicator_of_mem hω, show N ω = 0 from Finset.sum_eq_zero fun k _ ↦
          Set.indicator_of_notMem (not_lt.mpr (hω k)) _]; ring_nf; exact le_rfl
      · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _
    have h1' : Integrable (fun ω ↦ (N ω) ^ 2 - 2 * μ * N ω) P' := h1
    have hint_rhs : ∫ ω, (N ω - μ) ^ 2 ∂P' = ∫ ω, (N ω) ^ 2 ∂P' - μ ^ 2 := by
      rw [hsq_eq, integral_add h1' (integrable_const _),
        integral_sub hN_sq_int (hN_int.const_mul (2 * μ)), integral_const_mul, hN_mean,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring
    rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm, hint_rhs] at hle
    exact hle
  let g : ℕ → ℝ := fun d ↦ (bivariateStdNormal (ϱ d)).real (Set.Ioi U ×ˢ Set.Ioi U) - p ^ 2
  have hg_nn : ∀ d ∈ Finset.Ico 1 m₁, 0 ≤ g d := fun d hd ↦ by
    have hI := bivariateStdNormal_Ioi_sub_mul_eq_integral U U
      (by rw [abs_of_nonneg (hϱ0 d hd)]; exact hϱ1 d hd)
    rw [← sq] at hI; dsimp only [g, p]; rw [hI]
    exact intervalIntegral.integral_nonneg (hϱ0 d hd)
      fun t _ ↦ bivariateStdGaussianPDF_nonneg U U t
  have hvar_le : ∫ ω, (N ω) ^ 2 ∂P' - μ ^ 2 ≤
      (m₁ : ℝ) * p + 2 * (m₁ : ℝ) * ∑ d ∈ Finset.Ico 1 m₁, g d := by
    rw [hN_sq_mean, show μ ^ 2 = ∑ _j : Fin m₁, ∑ _k : Fin m₁, p ^ 2 by simp [μ, mul_pow]; ring,
      ← Finset.sum_sub_distrib]
    calc
      ∑ j : Fin m₁, (∑ k : Fin m₁, P'.real (E j ∩ E k) - ∑ _k : Fin m₁, p ^ 2)
          ≤ ∑ _j : Fin m₁, (p + 2 * ∑ d ∈ Finset.Ico 1 m₁, g d) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            have hdiag : P'.real (E j ∩ E j) - p ^ 2 ≤ p := by
              rw [Set.inter_self, hE_prob j]; nlinarith
            have hpair_term : ∀ k ∈ Finset.univ.erase j,
                P'.real (E j ∩ E k) - p ^ 2 = g ((j : ℤ) - (k : ℤ)).natAbs := fun k _ ↦ by
              rw [show E j ∩ E k =
                  (fun ω ↦ (Z (j : ℤ) ω, Z (k : ℤ) ω)) ⁻¹' (Set.Ioi U ×ˢ Set.Ioi U) by
                  ext ω; simp [E],
                measureReal_def, ← Measure.map_apply
                  ((hZ_meas (j : ℤ)).prodMk (hZ_meas (k : ℤ)))
                  (measurableSet_Ioi.prod measurableSet_Ioi),
                hpair]; rfl
            rw [Finset.sum_congr rfl hpair_term]
            have hside : ∀ (T : Finset (Fin m₁)) (φ : Fin m₁ → ℕ), Set.InjOn φ T →
                (∀ k ∈ T, φ k ∈ Finset.Ico 1 m₁ ∧ ((j : ℤ) - (k : ℤ)).natAbs = φ k) →
                ∑ k ∈ T, g ((j : ℤ) - (k : ℤ)).natAbs ≤ ∑ d ∈ Finset.Ico 1 m₁, g d :=
              fun T φ hinj hφ ↦ by
                rw [Finset.sum_congr rfl fun k hk ↦ congrArg g (hφ k hk).2, ← Finset.sum_image hinj]
                exact Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ by
                  rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩; exact (hφ k hk).1)
                  (fun d hd _ ↦ hg_nn d hd)
            let Slt := (Finset.univ.erase j).filter (fun k : Fin m₁ ↦ k.1 < j.1)
            let Sgt := (Finset.univ.erase j).filter (fun k : Fin m₁ ↦ j.1 < k.1)
            rw [show Finset.univ.erase j = Slt ∪ Sgt by
              ext k; simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
                Finset.mem_univ, and_true]
              exact ⟨fun hne ↦ (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).imp (⟨hne, ·⟩) (⟨hne, ·⟩),
                fun h ↦ h.elim And.left And.left⟩,
              Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
            have h1 := hside Slt (fun k ↦ j.1 - k.1) (fun a ha b hb hab ↦ by
              have := (Finset.mem_filter.mp ha).2
              have := (Finset.mem_filter.mp hb).2; dsimp only at hab; exact Fin.ext (by omega))
              (fun k hk ↦ ⟨Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hk).2; omega,
                by have := (Finset.mem_filter.mp hk).2; omega⟩,
                by have := (Finset.mem_filter.mp hk).2; omega⟩)
            have h2 := hside Sgt (fun k ↦ k.1 - j.1) (fun a ha b hb hab ↦ by
              have := (Finset.mem_filter.mp ha).2
              have := (Finset.mem_filter.mp hb).2; dsimp only at hab; exact Fin.ext (by omega))
              (fun k hk ↦ ⟨Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hk).2; omega,
                by have := (Finset.mem_filter.mp hk).2; omega⟩,
                by have := (Finset.mem_filter.mp hk).2; omega⟩)
            linarith
      _ = (m₁ : ℝ) * p + 2 * (m₁ : ℝ) * ∑ d ∈ Finset.Ico 1 m₁, g d := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine ((le_div_iff₀' (sq_pos_of_pos hμ)).mpr (hcheb.trans hvar_le)).trans_eq ?_
  dsimp only [μ, p, g]; field_simp [hm1_pos.ne', (gaussianQ_pos U).ne']

private theorem normB_sub_le {β ρ ρ' : ℝ} (hβ : 0 < β) (hL4 : 4 ≤ Real.log β⁻¹)
    (hρ0 : 0 < ρ) (hρρ' : ρ ≤ ρ') (hρ'half : ρ' < 1 / 2)
    (hsq1 : (normA 1 1 (β / Real.sqrt (1 - ρ))) ^ 2 =
      (2 / (1 : ℝ)) * (Real.log (β / Real.sqrt (1 - ρ))⁻¹ -
        (((1 : ℝ) + 1) / 2) * Real.log ((2 / (1 : ℝ)) * Real.log (β / Real.sqrt (1 - ρ))⁻¹) +
        Real.log ((Nat.choose 1 1 : ℝ) * (1 : ℝ)⁻¹ * (2 * Real.pi) ^ (-(1 : ℝ) / 2))))
    (hsq2 : (normA 1 1 (β / Real.sqrt (1 - ρ'))) ^ 2 =
      (2 / (1 : ℝ)) * (Real.log (β / Real.sqrt (1 - ρ'))⁻¹ -
        (((1 : ℝ) + 1) / 2) * Real.log ((2 / (1 : ℝ)) * Real.log (β / Real.sqrt (1 - ρ'))⁻¹) +
        Real.log ((Nat.choose 1 1 : ℝ) * (1 : ℝ)⁻¹ * (2 * Real.pi) ^ (-(1 : ℝ) / 2))))
    (hB'_ge : Real.sqrt (Real.log β⁻¹) ≤ normB 1 1 β ρ') :
    normB 1 1 β ρ - normB 1 1 β ρ' ≤ 3 * (ρ' - ρ) * Real.sqrt (Real.log β⁻¹) := by
  set L := Real.log β⁻¹; set L1 := Real.log (β / Real.sqrt (1 - ρ))⁻¹
  set L2 := Real.log (β / Real.sqrt (1 - ρ'))⁻¹
  set c₀ := Real.log ((2 * Real.pi) ^ (-(1 : ℝ) / 2))
  have hL_pos : 0 < L := by linarith
  have h1mρ : 0 < 1 - ρ := by linarith
  have h1mρ' : 0 < 1 - ρ' := by linarith
  have ⟨hL1_eq, _, hL1_le⟩ := log_inv_div_sqrt_bounds hβ hL4 hρ0.le (by linarith)
  have ⟨hL2_eq, hL2_ge, _⟩ := log_inv_div_sqrt_bounds hβ hL4 (by linarith) hρ'half
  have hL2_le_L1 : L2 ≤ L1 := by
    dsimp only [L1, L2]; rw [hL1_eq, hL2_eq]
    linarith [Real.log_le_log h1mρ' (by linarith : 1 - ρ' ≤ 1 - ρ)]
  have hL1_sub_L2 : L1 - L2 ≤ (ρ' - ρ) / (2 * (1 - ρ')) := by
    dsimp only [L1, L2]; rw [hL1_eq, hL2_eq]
    have hdiv := (Real.log_div h1mρ.ne' h1mρ'.ne').symm
    have hle := Real.log_le_sub_one_of_pos (div_pos h1mρ h1mρ')
    have hsub : (1 - ρ) / (1 - ρ') - 1 = (ρ' - ρ) / (1 - ρ') := by
      field_simp [h1mρ'.ne']; ring
    have hhalf : (1 / 2 : ℝ) * ((ρ' - ρ) / (1 - ρ')) = (ρ' - ρ) / (2 * (1 - ρ')) := by
      field_simp [h1mρ'.ne']
    linarith
  have hc₀_le : c₀ ≤ 0 := by
    dsimp only [c₀]; rw [Real.log_rpow (by positivity)]
    nlinarith [Real.log_nonneg (show 1 ≤ 2 * Real.pi by linarith [Real.two_le_pi])]
  have hB1_sq : (normB 1 1 β ρ) ^ 2 = (1 - ρ) * (2 * (L1 - Real.log (2 * L1) + c₀)) := by
    rw [normB_apply, mul_pow, Real.sq_sqrt h1mρ.le, hsq1]
    simp only [Nat.choose_self, Nat.cast_one, inv_one, one_mul, div_one]
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, one_mul]
  have hB2_sq : (normB 1 1 β ρ') ^ 2 = (1 - ρ') * (2 * (L2 - Real.log (2 * L2) + c₀)) := by
    rw [normB_apply, mul_pow, Real.sq_sqrt h1mρ'.le, hsq2]
    simp only [Nat.choose_self, Nat.cast_one, inv_one, one_mul, div_one]
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, one_mul]
  have hdiff_sq : (normB 1 1 β ρ) ^ 2 - (normB 1 1 β ρ') ^ 2 ≤ 3 * (ρ' - ρ) * L := by
    rw [hB1_sq, hB2_sq]
    have hlog2L1_nn : 0 ≤ Real.log (2 * L1) := Real.log_nonneg (by linarith)
    have hlog_mono : Real.log (2 * L2) ≤ Real.log (2 * L1) :=
      Real.log_le_log (by linarith) (by linarith)
    have hterm2 : 2 * (1 - ρ') * (L1 - L2) ≤ ρ' - ρ := by
      have := mul_le_mul_of_nonneg_left hL1_sub_L2 (show 0 ≤ 2 * (1 - ρ') by linarith)
      rwa [mul_div_cancel₀ _ (by linarith : 2 * (1 - ρ') ≠ 0)] at this
    rw [show (1 - ρ) * (2 * (L1 - Real.log (2 * L1) + c₀)) -
        (1 - ρ') * (2 * (L2 - Real.log (2 * L2) + c₀)) =
        2 * (ρ' - ρ) * (L1 - Real.log (2 * L1) + c₀) + 2 * (1 - ρ') * (L1 - L2) -
          2 * (1 - ρ') * (Real.log (2 * L1) - Real.log (2 * L2)) by ring]
    nlinarith
  have hB1_nn : 0 ≤ normB 1 1 β ρ := by rw [normB_apply, normA_def]; positivity
  have hsum_pos : 0 < normB 1 1 β ρ + normB 1 1 β ρ' :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr hL_pos) (by linarith)
  have hdiff_div : normB 1 1 β ρ - normB 1 1 β ρ' ≤
      (3 * (ρ' - ρ) * L) / (normB 1 1 β ρ + normB 1 1 β ρ') := by
    rw [le_div_iff₀ hsum_pos]
    linarith [show (normB 1 1 β ρ - normB 1 1 β ρ') * (normB 1 1 β ρ + normB 1 1 β ρ') =
      (normB 1 1 β ρ) ^ 2 - (normB 1 1 β ρ') ^ 2 by ring]
  refine hdiff_div.trans ?_
  rw [div_le_iff₀ hsum_pos, show 3 * (ρ' - ρ) * L =
      3 * (ρ' - ρ) * Real.sqrt L * Real.sqrt L by
    rw [mul_assoc (3 * (ρ' - ρ)), Real.mul_self_sqrt hL_pos.le]]
  gcongr; linarith

private noncomputable def subBlockLen (β : ℝ) : ℕ := ⌊β⁻¹ / Real.sqrt (2 * Real.log β⁻¹)⌋₊

private theorem tendsto_log_div_id_atTop : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

private theorem tendsto_inv_div_sqrt_two_log :
    Tendsto (fun β : ℝ ↦ β⁻¹ / Real.sqrt (2 * Real.log β⁻¹)) (𝓝[>] 0) atTop := by
  have h2 : Tendsto (fun t : ℝ ↦ 2 * (Real.log t / t)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_div_id_atTop
  have hlim : Tendsto (fun t : ℝ ↦ Real.sqrt (2 * (Real.log t / t))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h2
  have hsqrt_div : Tendsto (fun t : ℝ ↦ Real.sqrt (2 * Real.log t) / t) atTop (𝓝 0) :=
    squeeze_zero' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht; positivity)
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
          rw [show Real.sqrt (2 * Real.log t) / t = Real.sqrt (2 * Real.log t / t ^ 2) by
            rw [Real.sqrt_div (mul_nonneg two_pos.le (Real.log_nonneg ht)),
              Real.sqrt_sq (by linarith)]]
          apply Real.sqrt_le_sqrt; rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Real.log_nonneg ht) (by linarith) (by nlinarith))
            two_pos.le)
      hlim
  rw [tendsto_atTop]; intro M
  have hM : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  filter_upwards [self_mem_nhdsWithin, tendsto_log_inv_atTop_nhdsGT.eventually_gt_atTop 0,
    (hsqrt_div.comp tendsto_inv_nhdsGT_zero).eventually (Iio_mem_nhds (inv_pos.mpr hM))]
    with β (hβ : 0 < β) hL hlt
  have hpos_val : 0 < Real.sqrt (2 * Real.log β⁻¹) / β⁻¹ :=
    div_pos (Real.sqrt_pos.mpr (mul_pos two_pos hL)) (inv_pos.mpr hβ)
  have hinv := (inv_lt_inv₀ (inv_pos.mpr hM) hpos_val).mpr hlt
  rw [inv_inv, inv_div] at hinv; exact le_trans (le_max_left M 1) hinv.le

private theorem tendsto_subBlockLen_atTop : Tendsto subBlockLen (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]; intro N
  filter_upwards [tendsto_inv_div_sqrt_two_log.eventually_ge_atTop (N : ℝ)] with β hβ
  exact Nat.le_floor hβ

private theorem eventually_subBlockLen_bounds :
    ∀ᶠ β in 𝓝[>] (0 : ℝ),
      subBlockLen β ≤ ⌊β⁻¹⌋₊ ∧ (1 / 2 : ℝ) * Real.log β⁻¹ ≤ Real.log (subBlockLen β : ℝ) := by
  have h2 : Tendsto (fun t : ℝ ↦ 2 * (Real.log t / t)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_div_id_atTop
  have hsqrt2 : Tendsto (fun t : ℝ ↦ Real.sqrt (2 * (Real.log t / t))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h2
  have hlim : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt (2 * (Real.log t / t))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hsqrt2
  have hrat : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt (2 * Real.log t) / Real.sqrt t) atTop (𝓝 0) :=
    hlim.congr' <| by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      rw [← mul_div_assoc, Real.sqrt_div (mul_nonneg two_pos.le (Real.log_nonneg ht.le)),
        mul_div_assoc]
  filter_upwards [self_mem_nhdsWithin, tendsto_inv_div_sqrt_two_log.eventually_ge_atTop 2,
    tendsto_log_inv_atTop_nhdsGT.eventually_ge_atTop 1,
    (hrat.comp tendsto_inv_nhdsGT_zero).eventually (Iio_mem_nhds zero_lt_one)]
    with β (hβ : 0 < β) h2 hL hlt
  refine ⟨Nat.floor_mono (div_le_self (inv_nonneg.mpr hβ.le)
    (by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith)), ?_⟩
  have hfl : β⁻¹ / Real.sqrt (2 * Real.log β⁻¹) / 2 ≤ (subBlockLen β : ℝ) := by
    have := Nat.lt_floor_add_one (β⁻¹ / Real.sqrt (2 * Real.log β⁻¹))
    dsimp only [subBlockLen]; linarith
  have hs_pos : 0 < Real.sqrt β⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr hβ)
  have h2s : 2 * Real.sqrt (2 * Real.log β⁻¹) ≤ Real.sqrt β⁻¹ := by
    linarith [(div_lt_one hs_pos).mp hlt]
  have hge : Real.sqrt β⁻¹ ≤ (subBlockLen β : ℝ) := le_trans (by
    rw [div_div, le_div_iff₀ (by positivity)]
    have hprod : Real.sqrt β⁻¹ * (Real.sqrt (2 * Real.log β⁻¹) * 2) ≤
        Real.sqrt β⁻¹ * Real.sqrt β⁻¹ := by
      nlinarith
    rwa [Real.mul_self_sqrt (inv_nonneg.mpr hβ.le)] at hprod) hfl
  have hlog := Real.log_le_log hs_pos hge
  rw [Real.log_sqrt (inv_nonneg.mpr hβ.le)] at hlog; linarith

private theorem tendsto_gDiff_zero :
    Tendsto (fun β : ℝ ↦ 2 * Real.log (2 * Real.sqrt (2 * Real.log β⁻¹)) / Real.log β⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
  have hL2 : Tendsto (fun β : ℝ ↦ 2 * Real.sqrt (2 * Real.log β⁻¹)) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop two_pos (Real.tendsto_sqrt_atTop.comp
      (Tendsto.const_mul_atTop two_pos tendsto_log_inv_atTop_nhdsGT))
  have h16 : Tendsto (fun β : ℝ ↦
      16 * (Real.log (2 * Real.sqrt (2 * Real.log β⁻¹)) /
        (2 * Real.sqrt (2 * Real.log β⁻¹)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (16 : ℝ))).mul (tendsto_log_div_id_atTop.comp hL2)
  refine squeeze_zero' ?_ ?_ h16
  · filter_upwards [tendsto_log_inv_atTop_nhdsGT.eventually_ge_atTop 1] with β hL
    have : 1 ≤ Real.sqrt (2 * Real.log β⁻¹) := by
      rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
    exact div_nonneg (mul_nonneg two_pos.le (Real.log_nonneg (by linarith))) (by linarith)
  · filter_upwards [tendsto_log_inv_atTop_nhdsGT.eventually_ge_atTop 1] with β hL
    have : 1 ≤ Real.sqrt (2 * Real.log β⁻¹) := by
      rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
    have : Real.sqrt (2 * Real.log β⁻¹) ≤ 2 * Real.log β⁻¹ := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    rw [show 16 * (Real.log (2 * Real.sqrt (2 * Real.log β⁻¹)) /
          (2 * Real.sqrt (2 * Real.log β⁻¹))) =
        (2 * Real.log (2 * Real.sqrt (2 * Real.log β⁻¹))) *
          (8 / (2 * Real.sqrt (2 * Real.log β⁻¹))) by ring, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg two_pos.le (Real.log_nonneg (by linarith)))
    rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by linarith)]; linarith

private theorem eventually_rho_subBlockLen_sub_le {r : ℕ → ℝ}
    (hconv : IsConvexSeq r) (hr0 : Tendsto r atTop (𝓝 0))
    (hmono : ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → r m * Real.log m ≤ r n * Real.log n) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ),
      0 ≤ r (subBlockLen β) - rhoFloor r β ∧
      r (subBlockLen β) - rhoFloor r β ≤
        rhoFloor r β * (2 * Real.log (2 * Real.sqrt (2 * Real.log β⁻¹)) / Real.log β⁻¹) := by
  rcases hmono with ⟨N_mono, hmono⟩
  filter_upwards [self_mem_nhdsWithin, eventually_subBlockLen_bounds,
    tendsto_subBlockLen_atTop.eventually_ge_atTop (max N_mono 2),
    tendsto_inv_div_sqrt_two_log.eventually_ge_atTop 2,
    tendsto_log_inv_atTop_nhdsGT.eventually_ge_atTop 4]
    with β (hβ : 0 < β) ⟨hle, hlog_m1⟩ hm1N h2 hL4
  have hρ_le_ρ' : rhoFloor r β ≤ r (subBlockLen β) := by
    rw [rhoFloor_apply]; exact hconv.antitone_of_tendsto_zero hr0 hle
  refine ⟨by linarith, ?_⟩
  have hm1_pos : (0 : ℝ) < (subBlockLen β : ℝ) := by
    have := le_trans (le_max_right N_mono 2) hm1N; exact_mod_cast (by omega : 0 < subBlockLen β)
  have hm_pos : (0 : ℝ) < (⌊β⁻¹⌋₊ : ℝ) := lt_of_lt_of_le hm1_pos (by exact_mod_cast hle)
  have hm1_ge : β⁻¹ / (2 * Real.sqrt (2 * Real.log β⁻¹)) ≤ (subBlockLen β : ℝ) := by
    have := Nat.lt_floor_add_one (β⁻¹ / Real.sqrt (2 * Real.log β⁻¹)); dsimp only [subBlockLen]
    rw [show β⁻¹ / (2 * Real.sqrt (2 * Real.log β⁻¹)) =
      (β⁻¹ / Real.sqrt (2 * Real.log β⁻¹)) / 2 by ring]; linarith
  have hrat_le : (⌊β⁻¹⌋₊ : ℝ) / (subBlockLen β : ℝ) ≤ 2 * Real.sqrt (2 * Real.log β⁻¹) := by
    rw [div_le_iff₀ hm1_pos]
    have hmul := mul_le_mul_of_nonneg_right hm1_ge
      (show 0 ≤ 2 * Real.sqrt (2 * Real.log β⁻¹) by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul; linarith [Nat.floor_le (inv_nonneg.mpr hβ.le)]
  have hm_mono := hmono (subBlockLen β) ⌊β⁻¹⌋₊ (le_trans (le_max_left N_mono 2) hm1N) hle
  have hdiff_mul : (r (subBlockLen β) - rhoFloor r β) * Real.log (subBlockLen β : ℝ) ≤
      rhoFloor r β * Real.log ((⌊β⁻¹⌋₊ : ℝ) / (subBlockLen β : ℝ)) := by
    rw [Real.log_div hm_pos.ne' hm1_pos.ne']; simp only [rhoFloor_apply]; linarith
  have hstep1 := (mul_le_mul_of_nonneg_left hlog_m1 (by linarith)).trans (hdiff_mul.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hm_pos hm1_pos) hrat_le)
      (by rw [rhoFloor_apply]; exact hconv.nonneg_of_tendsto_zero hr0 _)))
  convert (le_div_iff₀ (show 0 < (1 / 2 : ℝ) * Real.log β⁻¹ by linarith)).mpr hstep1 using 1; ring

private theorem eventually_threshold_W_bound {r : ℕ → ℝ}
    (hconv : IsConvexSeq r) (hr0 : Tendsto r atTop (𝓝 0))
    (hlog_top : Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop)
    (hmono : ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → r m * Real.log m ≤ r n * Real.log n)
    (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ),
      β * ((⌈uStrongSeq r β z⌉₊ : ℝ) + (subBlockLen β : ℝ)) ≤
        normB 1 1 β (r (subBlockLen β)) + Real.sqrt (r (subBlockLen β)) * (z + ε / 2) := by
  let ρ' : ℝ → ℝ := fun β ↦ r (subBlockLen β)
  have hρ0 := tendsto_rhoFloor_zero hr0; have hρ'0 := hr0.comp tendsto_subBlockLen_atTop
  have hρ_pos := eventually_rhoFloor_pos hlog_top
  have hρ_log_top := tendsto_rhoFloor_mul_log_atTop hconv hr0 hlog_top
  have hρ'_sub_le := eventually_rho_subBlockLen_sub_le hconv hr0 hmono
  have hterm_normB : Tendsto (fun β : ℝ ↦ 3 * Real.sqrt (ρ' β) *
      (2 * Real.log (2 * Real.sqrt (2 * Real.log β⁻¹)) / Real.sqrt (Real.log β⁻¹)))
      (𝓝[>] 0) (𝓝 0) := by
    have hL2 : Tendsto (fun β : ℝ ↦ 2 * Real.sqrt (2 * Real.log β⁻¹)) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop two_pos (Real.tendsto_sqrt_atTop.comp
        (Tendsto.const_mul_atTop two_pos tendsto_log_inv_atTop_nhdsGT))
    have hfrac : Tendsto (fun β : ℝ ↦ 2 * Real.log (2 * Real.sqrt (2 * Real.log β⁻¹)) /
        Real.sqrt (Real.log β⁻¹)) (𝓝[>] 0) (𝓝 0) := by
      have h4 : Tendsto (fun β : ℝ ↦ 4 * Real.sqrt 2 *
          (Real.log (2 * Real.sqrt (2 * Real.log β⁻¹)) /
            (2 * Real.sqrt (2 * Real.log β⁻¹)))) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 4 * Real.sqrt 2)).mul
          (tendsto_log_div_id_atTop.comp hL2)
      refine h4.congr' ?_
      filter_upwards [tendsto_log_inv_atTop_nhdsGT.eventually_gt_atTop 0] with β hL
      rw [Real.sqrt_mul two_pos.le]
      field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hL).ne']; ring
    simpa [Function.comp_def] using ((tendsto_const_nhds (x := (3 : ℝ))).mul
      ((Real.continuous_sqrt.tendsto 0).comp hρ'0)).mul hfrac
  have hsqrt_rat : Tendsto (fun β : ℝ ↦ (Real.sqrt (rhoFloor r β / ρ' β) - 1) * z)
      (𝓝[>] 0) (𝓝 0) := by
    have hden1 : Tendsto (fun β : ℝ ↦
        1 + 2 * Real.log (2 * Real.sqrt (2 * Real.log β⁻¹)) / Real.log β⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_gDiff_zero
    have hrat : Tendsto (fun β : ℝ ↦ rhoFloor r β / ρ' β) (𝓝[>] 0) (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa only [inv_one] using hden1.inv₀ one_ne_zero)
        tendsto_const_nhds
        (by filter_upwards [hρ_pos, hρ'_sub_le,
              tendsto_gDiff_zero.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))]
              with β hρp ⟨_, _⟩ hg1
            have hρ'p : 0 < ρ' β := by linarith
            rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hρ'p]; linarith)
        (by filter_upwards [hρ_pos, hρ'_sub_le] with β hρp ⟨_, _⟩
            have hρ'p : 0 < ρ' β := by linarith
            exact (div_le_one hρ'p).mpr (by linarith))
    simpa [Function.comp_def] using (((Real.continuous_sqrt.tendsto 1).comp hrat).sub
      (tendsto_const_nhds (x := (1 : ℝ)))).mul (tendsto_const_nhds (x := z))
  have hrem1 : Tendsto (fun β : ℝ ↦ (Real.sqrt (2 * (rhoFloor r β * Real.log β⁻¹)))⁻¹)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (Tendsto.const_mul_atTop two_pos hρ_log_top))
  have hrem2 : Tendsto (fun β : ℝ ↦ β / Real.sqrt (rhoFloor r β)) (𝓝[>] 0) (𝓝 0) := by
    have hβL : Tendsto (fun β : ℝ ↦ β * Real.sqrt (Real.log β⁻¹)) (𝓝[>] 0) (𝓝 0) := by
      have hdiv := (tendsto_beta_mul_normA_zero (d := 1) (r := 1) le_rfl le_rfl).div
        (tendsto_normA_div_sqrt_log (d := 1) (r := 1) le_rfl le_rfl) one_ne_zero
      rw [zero_div] at hdiv
      have hdiv2 : Tendsto (fun β : ℝ ↦ (β * normA 1 1 β /
          (normA 1 1 β / Real.sqrt ((2 / (1 : ℝ)) * Real.log β⁻¹))) / Real.sqrt 2)
          (𝓝[>] 0) (𝓝 0) := by
        simpa using hdiv.div_const (Real.sqrt 2)
      refine hdiv2.congr' ?_
      filter_upwards [(tendsto_normA_atTop (d := 1) (r := 1) le_rfl le_rfl).eventually_gt_atTop 0,
        tendsto_log_inv_atTop_nhdsGT.eventually_gt_atTop 0] with β hApos hL
      rw [show (2 / (1 : ℝ)) * Real.log β⁻¹ = 2 * Real.log β⁻¹ by ring, Real.sqrt_mul two_pos.le]
      field_simp [hApos.ne', (Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hL).ne']
    have hmul : Tendsto (fun β : ℝ ↦
        β * Real.sqrt (Real.log β⁻¹) * (Real.sqrt (rhoFloor r β * Real.log β⁻¹))⁻¹)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hβL.mul (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hρ_log_top))
    refine hmul.congr' ?_
    filter_upwards [hρ_pos, tendsto_log_inv_atTop_nhdsGT.eventually_gt_atTop 0] with β hρp hL
    rw [Real.sqrt_mul hρp.le, mul_inv, mul_comm (Real.sqrt (rhoFloor r β))⁻¹, mul_assoc β,
      mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hL).ne', div_eq_mul_inv]
  have hsum_zero : Tendsto (fun β : ℝ ↦
      3 * Real.sqrt (ρ' β) *
        (2 * Real.log (2 * Real.sqrt (2 * Real.log β⁻¹)) / Real.sqrt (Real.log β⁻¹)) +
      (Real.sqrt (rhoFloor r β / ρ' β) - 1) * z + β / Real.sqrt (rhoFloor r β) +
      (Real.sqrt (2 * (rhoFloor r β * Real.log β⁻¹)))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hterm_normB.add hsqrt_rat).add hrem2).add hrem1
  filter_upwards [self_mem_nhdsWithin, hρ_pos, hρ'_sub_le,
    hρ'0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    tendsto_log_inv_atTop_nhdsGT.eventually_ge_atTop 4,
    (tendsto_div_sqrt_one_sub hρ0).eventually
      (eventually_normA_sq_eq (d := 1) (r := 1) le_rfl le_rfl),
    (tendsto_div_sqrt_one_sub hρ'0).eventually
      (eventually_normA_sq_eq (d := 1) (r := 1) le_rfl le_rfl),
    eventually_sqrt_log_le_of_div_sqrt_two_log (tendsto_normB_div_sqrt_two_log hρ'0),
    (tendsto_beta_mul_uStrongSeq_atTop hr0 z).eventually_gt_atTop 0,
    hsum_zero.eventually (Iic_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))]
    with β (hβ : 0 < β) hρp ⟨hρ_le_ρ', hρ_sub⟩ hρ'half hL4 hsq1 hsq2 hB'_ge hβu_pos hsum_le
  set L := Real.log β⁻¹; have hL_pos : 0 < L := by linarith
  have hρ'p : 0 < ρ' β := by linarith
  have hsρ' : 0 < Real.sqrt (ρ' β) := Real.sqrt_pos.mpr hρ'p
  have hsρ : 0 < Real.sqrt (rhoFloor r β) := Real.sqrt_pos.mpr hρp
  have hceil_lt := Nat.ceil_lt_add_one (pos_of_mul_pos_right hβu_pos hβ.le).le
  have hβm1 : β * (subBlockLen β : ℝ) ≤ (Real.sqrt (2 * L))⁻¹ :=
    (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hβ.le).trans_eq
      (by dsimp only [subBlockLen, L]; field_simp [hβ.ne'])
  have hβu_eq : β * uStrongSeq r β z =
      normB 1 1 β (rhoFloor r β) + Real.sqrt (rhoFloor r β) * z := by
    simp only [uStrongSeq_apply, normUStrongFull_apply, Nat.cast_one, inv_one, mul_one]
    field_simp [hβ.ne']
  have hB_diff : normB 1 1 β (rhoFloor r β) - normB 1 1 β (ρ' β) ≤
      3 * (ρ' β - rhoFloor r β) * Real.sqrt L := by
    have hle_comp : rhoFloor r β ≤ (r ∘ subBlockLen) β := by
      dsimp only [Function.comp_apply]; linarith
    simpa only [Function.comp_apply] using normB_sub_le hβ hL4 hρp hle_comp hρ'half
      (by simpa using hsq1) (by simpa using hsq2) hB'_ge
  have hB_div : (normB 1 1 β (rhoFloor r β) - normB 1 1 β (ρ' β)) / Real.sqrt (ρ' β) ≤
      3 * Real.sqrt (ρ' β) * (2 * Real.log (2 * Real.sqrt (2 * L)) / Real.sqrt L) := by
    rw [div_le_iff₀ hsρ']
    have hg_nn : 0 ≤ 2 * Real.log (2 * Real.sqrt (2 * L)) / L := by
      have : 1 ≤ Real.sqrt (2 * L) := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
      exact div_nonneg (mul_nonneg two_pos.le (Real.log_nonneg (by linarith))) hL_pos.le
    have h1 : 3 * (ρ' β - rhoFloor r β) * Real.sqrt L ≤
        3 * (ρ' β * (2 * Real.log (2 * Real.sqrt (2 * L)) / L)) * Real.sqrt L := by
      have hmono_rho : rhoFloor r β ≤ ρ' β := by linarith
      have := hρ_sub.trans (mul_le_mul_of_nonneg_right hmono_rho hg_nn)
      nlinarith [Real.sqrt_nonneg L]
    have heq : 3 * (ρ' β * (2 * Real.log (2 * Real.sqrt (2 * L)) / L)) * Real.sqrt L =
        3 * Real.sqrt (ρ' β) * (2 * Real.log (2 * Real.sqrt (2 * L)) / Real.sqrt L) *
          Real.sqrt (ρ' β) := by
      field_simp [(Real.sqrt_pos.mpr hL_pos).ne']
      rw [Real.sq_sqrt hL_pos.le, Real.sq_sqrt hρ'p.le]; ring
    linarith
  have hz_eq : (Real.sqrt (rhoFloor r β) - Real.sqrt (ρ' β)) * z / Real.sqrt (ρ' β) =
      (Real.sqrt (rhoFloor r β / ρ' β) - 1) * z := by
    rw [Real.sqrt_div hρp.le]; field_simp [hsρ'.ne']
  have hβ_div : β / Real.sqrt (ρ' β) ≤ β / Real.sqrt (rhoFloor r β) :=
    div_le_div_of_nonneg_left hβ.le hsρ (Real.sqrt_le_sqrt (by linarith))
  have hL_div :
      (Real.sqrt (2 * L))⁻¹ / Real.sqrt (ρ' β) ≤ (Real.sqrt (2 * (rhoFloor r β * L)))⁻¹ := by
    rw [div_eq_mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity)]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by nlinarith))
  have hnum_le : β * ((⌈uStrongSeq r β z⌉₊ : ℝ) + (subBlockLen β : ℝ)) -
      (normB 1 1 β (ρ' β) + Real.sqrt (ρ' β) * z) ≤
      (normB 1 1 β (rhoFloor r β) - normB 1 1 β (ρ' β)) +
        (Real.sqrt (rhoFloor r β) - Real.sqrt (ρ' β)) * z + β + (Real.sqrt (2 * L))⁻¹ := by
    have : β * ((⌈uStrongSeq r β z⌉₊ : ℝ) + (subBlockLen β : ℝ)) ≤
        β * uStrongSeq r β z + β + (Real.sqrt (2 * L))⁻¹ := by nlinarith
    rw [hβu_eq] at this; linarith
  have hdiv_le := div_le_div_of_nonneg_right hnum_le hsρ'.le
  rw [add_div, add_div, add_div, hz_eq] at hdiv_le
  have hmul := (div_le_iff₀ hsρ').mp (show
    (β * ((⌈uStrongSeq r β z⌉₊ : ℝ) + (subBlockLen β : ℝ)) -
      (normB 1 1 β (ρ' β) + Real.sqrt (ρ' β) * z)) / Real.sqrt (ρ' β) ≤ ε / 2 by linarith)
  linarith

private theorem tendsto_uSub_div_sqrt_two_log {r : ℕ → ℝ} (hr0 : Tendsto r atTop (𝓝 0)) (ε : ℝ) :
    let ρ' : ℝ → ℝ := fun β ↦ r (subBlockLen β)
    let s₁ : ℝ → ℝ := fun β ↦ (Real.sqrt (ρ' β) / Real.sqrt (1 - ρ' β)) * (ε / 2)
    Tendsto s₁ (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun β : ℝ ↦ (normA 1 1 (β / Real.sqrt (1 - ρ' β)) - s₁ β) /
      Real.sqrt (2 * Real.log β⁻¹)) (𝓝[>] 0) (𝓝 1) := by
  intro ρ' s₁
  have hρ'0 : Tendsto ρ' (𝓝[>] 0) (𝓝 0) := hr0.comp tendsto_subBlockLen_atTop
  have hs1 : Tendsto s₁ (𝓝[>] 0) (𝓝 0) := by
    have hnum : Tendsto (fun β : ℝ ↦ Real.sqrt (ρ' β)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hρ'0
    have h1m : Tendsto (fun β : ℝ ↦ 1 - ρ' β) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hρ'0
    have hden : Tendsto (fun β : ℝ ↦ Real.sqrt (1 - ρ' β)) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h1m
    simpa [s₁] using (hnum.div hden one_ne_zero).mul (tendsto_const_nhds (x := ε / 2))
  refine ⟨hs1, ?_⟩
  simpa [sub_div] using (tendsto_normA_div_sqrt_two_log_scaled hρ'0).sub
    (hs1.div_atTop (Real.tendsto_sqrt_atTop.comp
      (Tendsto.const_mul_atTop two_pos tendsto_log_inv_atTop_nhdsGT)))

private theorem tendsto_subBlockLen_mul_gaussianQ_atTop {r : ℕ → ℝ}
    (hconv : IsConvexSeq r) (hr0 : Tendsto r atTop (𝓝 0))
    (hlog_top : Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun β : ℝ ↦ (subBlockLen β : ℝ) * gaussianQ
      (normA 1 1 (β / Real.sqrt (1 - r (subBlockLen β))) -
        (Real.sqrt (r (subBlockLen β)) / Real.sqrt (1 - r (subBlockLen β))) * (ε / 2)))
      (𝓝[>] 0) atTop := by
  let ρ' : ℝ → ℝ := fun β ↦ r (subBlockLen β)
  let a₁ : ℝ → ℝ := fun β ↦ normA 1 1 (β / Real.sqrt (1 - ρ' β))
  let s₁ : ℝ → ℝ := fun β ↦ (Real.sqrt (ρ' β) / Real.sqrt (1 - ρ' β)) * (ε / 2)
  let U : ℝ → ℝ := fun β ↦ a₁ β - s₁ β
  have hanti := hconv.antitone_of_tendsto_zero hr0
  have hρ'0 : Tendsto ρ' (𝓝[>] 0) (𝓝 0) := hr0.comp tendsto_subBlockLen_atTop
  obtain ⟨hs1_zero, hU_div⟩ := tendsto_uSub_div_sqrt_two_log hr0 ε
  have ha1_mul_s1_top : Tendsto (fun β : ℝ ↦ a₁ β * s₁ β) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ (Tendsto.const_mul_atTop (by positivity)
      (Real.tendsto_sqrt_atTop.comp (tendsto_rhoFloor_mul_log_atTop hconv hr0 hlog_top)) :
      Tendsto (fun β : ℝ ↦ (ε / 2) * Real.sqrt (rhoFloor r β * Real.log β⁻¹)) (𝓝[>] 0) atTop)
    filter_upwards [eventually_rhoFloor_pos hlog_top, eventually_subBlockLen_bounds,
      hρ'0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_sqrt_log_le_of_div_sqrt_two_log (tendsto_normA_div_sqrt_two_log_scaled hρ'0)]
      with β hρp ⟨hm1_le, _⟩ hρ'half ha1_ge
    have hρ_le : rhoFloor r β ≤ ρ' β := by rw [rhoFloor_apply]; exact hanti hm1_le
    have hs_ge : Real.sqrt (rhoFloor r β) * (ε / 2) ≤ s₁ β := by
      have h1 : Real.sqrt (rhoFloor r β) ≤ Real.sqrt (ρ' β) := Real.sqrt_le_sqrt hρ_le
      have h2 : Real.sqrt (1 - ρ' β) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
      have h3 : Real.sqrt (ρ' β) ≤ Real.sqrt (ρ' β) / Real.sqrt (1 - ρ' β) :=
        (le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr
          (by nlinarith [Real.sqrt_nonneg (ρ' β)])
      dsimp only [s₁]; nlinarith
    rw [Real.sqrt_mul hρp.le]
    nlinarith [mul_le_mul ha1_ge hs_ge (by positivity) (le_trans (Real.sqrt_nonneg _) ha1_ge)]
  have hs1_sq : Tendsto (fun β : ℝ ↦ -((s₁ β) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hs1_zero.pow 2).div_const 2).neg
  have hexp_arg : Tendsto (fun β : ℝ ↦ a₁ β * s₁ β - (s₁ β) ^ 2 / 2) (𝓝[>] 0) atTop := by
    simpa [sub_eq_add_neg] using ha1_mul_s1_top.atTop_add hs1_sq
  have hexp_top : Tendsto (fun β : ℝ ↦
      (1 / 16 : ℝ) * Real.exp (a₁ β * s₁ β - (s₁ β) ^ 2 / 2)) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_exp_atTop.comp hexp_arg)
  refine tendsto_atTop_mono' _ ?_ hexp_top
  filter_upwards [self_mem_nhdsWithin, tendsto_inv_div_sqrt_two_log.eventually_ge_atTop 2,
    eventually_rhoFloor_pos hlog_top, eventually_subBlockLen_bounds,
    hρ'0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    tendsto_log_inv_atTop_nhdsGT.eventually_ge_atTop 4,
    hU_div.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
    (tendsto_div_sqrt_one_sub hρ'0).eventually eventually_normA_one_one_exp_neg_sq_div_two]
    with β (hβ : 0 < β) h2 hρp ⟨hm1_le, _⟩ hρ'half hL4 ⟨hU_lo, hU_hi⟩ hexpA'
  set L : ℝ := Real.log β⁻¹
  have hL_pos : 0 < L := by linarith
  have hρ'p : 0 < ρ' β := lt_of_lt_of_le hρp (by rw [rhoFloor_apply]; exact hanti hm1_le)
  have hs1mρ' : 0 < Real.sqrt (1 - ρ' β) := Real.sqrt_pos.mpr (by linarith)
  change 1 / 2 < U β / Real.sqrt (2 * L) at hU_lo
  change U β / Real.sqrt (2 * L) < 2 at hU_hi
  have hU_ge1 : 1 ≤ U β := by
    have hs2L : 2 ≤ Real.sqrt (2 * L) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    linarith [(lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp hU_lo]
  have hU_le : U β ≤ 2 * Real.sqrt (2 * L) := by
    linarith [(div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp hU_hi]
  have hm1_ge : β⁻¹ / (2 * Real.sqrt (2 * L)) ≤ (subBlockLen β : ℝ) := by
    have := Nat.lt_floor_add_one (β⁻¹ / Real.sqrt (2 * Real.log β⁻¹))
    dsimp only [subBlockLen, L] at this h2 ⊢
    rw [show β⁻¹ / (2 * Real.sqrt (2 * Real.log β⁻¹)) =
      (β⁻¹ / Real.sqrt (2 * Real.log β⁻¹)) / 2 by ring]; linarith
  have hlog1_ge := (log_inv_div_sqrt_bounds hβ hL4 hρ'p.le hρ'half).2.1
  have hexp_U : Real.exp (-(U β) ^ 2 / 2) =
      Real.exp (-(a₁ β) ^ 2 / 2) * Real.exp (a₁ β * s₁ β - (s₁ β) ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; dsimp only [U]; ring
  refine le_trans ?_ (mul_le_mul hm1_ge (gaussianQ_ge_of_one_le hU_ge1)
    (by positivity) (by positivity))
  rw [hexp_U, hexpA', show (β⁻¹ / (2 * Real.sqrt (2 * L))) *
      ((2 * Real.sqrt (2 * Real.pi) * U β)⁻¹ *
        ((β / Real.sqrt (1 - ρ' β)) * (2 * Real.log (β / Real.sqrt (1 - ρ' β))⁻¹) *
          Real.sqrt (2 * Real.pi) * Real.exp (a₁ β * s₁ β - (s₁ β) ^ 2 / 2))) =
      (Real.log (β / Real.sqrt (1 - ρ' β))⁻¹ /
        (2 * Real.sqrt (2 * L) * U β * Real.sqrt (1 - ρ' β))) *
        Real.exp (a₁ β * s₁ β - (s₁ β) ^ 2 / 2) by
    field_simp [hβ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * L)).ne', hs1mρ'.ne', (by linarith : U β ≠ 0)]]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  have hs_le1 : Real.sqrt (1 - ρ' β) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have h1 : 2 * Real.sqrt (2 * L) * U β ≤ 4 * (Real.sqrt (2 * L) * Real.sqrt (2 * L)) := by
    nlinarith [Real.sqrt_nonneg (2 * L)]
  rw [Real.mul_self_sqrt (by linarith)] at h1; nlinarith

private theorem paley_zygmund_sum_le {r : ℕ → ℝ} (hconv : IsConvexSeq r)
    (hr0 : Tendsto r atTop (𝓝 0))
    {N_mono : ℕ} (hmono : ∀ m n : ℕ, N_mono ≤ m → m ≤ n → r m * Real.log m ≤ r n * Real.log n)
    {β δ U : ℝ} {m₁ : ℕ} (hβ : 0 < β) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hm₁_2 : 2 ≤ m₁) (hm₁_inv : (m₁ : ℝ) ≤ β⁻¹)
    (hL_pos : 0 < Real.log β⁻¹) (hlog_m1 : (1 / 2 : ℝ) * Real.log β⁻¹ ≤ Real.log (m₁ : ℝ))
    (hρ'p : 0 < r m₁) (hρ'half : r m₁ < 1 / 2)
    (hϱ_bounds : ∀ d ∈ Finset.Ico 1 m₁,
      0 ≤ convexTruncCorr r m₁ d ∧ convexTruncCorr r m₁ d ≤ δ)
    (hk0N : N_mono ≤ ⌊(m₁ : ℝ) ^ ((1 - δ) / (2 * (1 + δ)))⌋₊)
    (hm1p1 : 1 ≤ (m₁ : ℝ) * gaussianQ U)
    (hU_ge1 : 1 ≤ U) (hU_sq_ge : (3 / 2 : ℝ) * Real.log β⁻¹ ≤ U ^ 2)
    (hU_sq_le : U ^ 2 ≤ 2 * Real.log β⁻¹)
    (hη_le : 4 * r m₁ / (((1 - δ) / (2 * (1 + δ))) * (1 - r m₁)) ≤ 1 / 4) :
    (2 / ((m₁ : ℝ) * (gaussianQ U) ^ 2)) *
      ∑ d ∈ Finset.Ico 1 m₁,
        ((bivariateStdNormal (convexTruncCorr r m₁ d)).real (Set.Ioi U ×ˢ Set.Ioi U) -
          (gaussianQ U) ^ 2) ≤
      (4 * Real.sqrt (2 * Real.pi) * bivariateTailConst δ) *
        β ^ (((1 - δ) / (2 * (1 + δ))) / 2) +
      (64 / Real.sqrt (1 - δ ^ 2)) *
        (4 * r m₁ / (((1 - δ) / (2 * (1 + δ))) * (1 - r m₁))) := by
  set α : ℝ := (1 - δ) / (2 * (1 + δ)); have hα_pos : 0 < α := by positivity
  set η : ℝ := 4 * r m₁ / (α * (1 - r m₁))
  have hη_nn : 0 ≤ η := div_nonneg (by positivity) (mul_nonneg hα_pos.le (by linarith))
  set k₀ : ℕ := ⌊(m₁ : ℝ) ^ α⌋₊; set ϱ' : ℕ → ℝ := convexTruncCorr r m₁
  set g : ℕ → ℝ := fun d ↦
    (bivariateStdNormal (ϱ' d)).real (Set.Ioi U ×ˢ Set.Ioi U) - (gaussianQ U) ^ 2
  have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
  have h1mδ2 : 0 < 1 - δ ^ 2 := by nlinarith
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 m₁) (· ≤ k₀) g, mul_add]
  refine add_le_add ?_ ?_
  · rw [show (2 / ((m₁ : ℝ) * (gaussianQ U) ^ 2)) *
        (∑ d ∈ (Finset.Ico 1 m₁).filter (· ≤ k₀), g d) =
        2 * ((m₁ : ℝ) * gaussianQ U)⁻¹ *
          ∑ d ∈ (Finset.Ico 1 m₁).filter (· ≤ k₀), g d / gaussianQ U by
      rw [← Finset.sum_div]; field_simp [hm1_pos.ne', (gaussianQ_pos U).ne']]
    have hC_nn : 0 ≤ 2 * Real.sqrt (2 * Real.pi) * bivariateTailConst δ :=
      mul_nonneg (by positivity) (bivariateTailConst_pos hδ0 hδ1).le
    have hterm : ∀ d ∈ (Finset.Ico 1 m₁).filter (· ≤ k₀),
        g d / gaussianQ U ≤
          (2 * Real.sqrt (2 * Real.pi) * bivariateTailConst δ) * Real.exp (-α * U ^ 2) :=
      fun d hd ↦ le_trans (div_le_div_of_nonneg_right
          (by dsimp only [g]; nlinarith [sq_nonneg (gaussianQ U)]) (gaussianQ_nonneg _))
        (bivariate_div_gaussianQ_le hU_ge1 hδ0 hδ1
          (hϱ_bounds d (Finset.mem_filter.mp hd).1).1 (hϱ_bounds d (Finset.mem_filter.mp hd).1).2)
    have hcard : (((Finset.Ico 1 m₁).filter (· ≤ k₀)).card : ℝ) ≤ (β⁻¹) ^ α := by
      have hsub : ((Finset.Ico 1 m₁).filter (· ≤ k₀)).card ≤ k₀ := by
        simpa using Finset.card_le_card (show (Finset.Ico 1 m₁).filter (· ≤ k₀) ⊆ Finset.Icc 1 k₀
          from fun d hd ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1).1,
            (Finset.mem_filter.mp hd).2⟩)
      exact le_trans (by exact_mod_cast hsub) (le_trans (Nat.floor_le (by positivity))
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hm₁_inv hα_pos.le))
    have hexp_le : Real.exp (-α * U ^ 2) ≤ (β⁻¹) ^ (-(3 / 2 : ℝ) * α) := by
      rw [Real.rpow_def_of_pos (inv_pos.mpr hβ)]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hsum_nn : 0 ≤ ∑ d ∈ (Finset.Ico 1 m₁).filter (· ≤ k₀), g d / gaussianQ U := by
      refine Finset.sum_nonneg fun d hd ↦ div_nonneg ?_ (gaussianQ_nonneg _)
      have hd_ico := (Finset.mem_filter.mp hd).1; have h0 := (hϱ_bounds d hd_ico).1
      have hI := bivariateStdNormal_Ioi_sub_mul_eq_integral U U
        (by rw [abs_of_nonneg h0]; exact lt_of_le_of_lt (hϱ_bounds d hd_ico).2 hδ1)
      rw [← sq] at hI; dsimp only [g]; rw [hI]
      exact intervalIntegral.integral_nonneg h0 fun t _ ↦ bivariateStdGaussianPDF_nonneg _ _ t
    have hsum_le : ∑ d ∈ (Finset.Ico 1 m₁).filter (· ≤ k₀), g d / gaussianQ U ≤
        (β⁻¹) ^ α * ((2 * Real.sqrt (2 * Real.pi) * bivariateTailConst δ) *
          (β⁻¹) ^ (-(3 / 2 : ℝ) * α)) :=
      (Finset.sum_le_sum hterm).trans <| by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul hcard (mul_le_mul_of_nonneg_left hexp_le hC_nn)
          (by positivity) (by positivity)
    have hfront : 2 * ((m₁ : ℝ) * gaussianQ U)⁻¹ ≤ 2 * 1 := by
      linarith [inv_le_one_of_one_le₀ hm1p1]
    refine (mul_le_mul hfront hsum_le hsum_nn (by norm_num)).trans_eq ?_
    rw [show 2 * 1 * ((β⁻¹) ^ α * ((2 * Real.sqrt (2 * Real.pi) * bivariateTailConst δ) *
          (β⁻¹) ^ (-(3 / 2 : ℝ) * α))) =
        (4 * Real.sqrt (2 * Real.pi) * bivariateTailConst δ) *
          ((β⁻¹) ^ α * (β⁻¹) ^ (-(3 / 2 : ℝ) * α)) by ring,
      ← Real.rpow_add (inv_pos.mpr hβ), show α + -(3 / 2 : ℝ) * α = -(α / 2) by ring,
      Real.inv_rpow hβ.le, Real.rpow_neg hβ.le, inv_inv]
  · rw [show (2 / ((m₁ : ℝ) * (gaussianQ U) ^ 2)) *
        (∑ d ∈ (Finset.Ico 1 m₁).filter (fun d ↦ ¬ d ≤ k₀), g d) =
        (2 / (m₁ : ℝ)) *
          ∑ d ∈ (Finset.Ico 1 m₁).filter (fun d ↦ ¬ d ≤ k₀), g d / (gaussianQ U) ^ 2 by
      rw [← Finset.sum_div]; field_simp [hm1_pos.ne', (gaussianQ_pos U).ne']]
    have hterm : ∀ d ∈ (Finset.Ico 1 m₁).filter (fun d ↦ ¬ d ≤ k₀),
        g d / (gaussianQ U) ^ 2 ≤
          (16 / Real.sqrt (1 - δ ^ 2)) * η * Real.sqrt (m₁ : ℝ) * (Real.sqrt d)⁻¹ := by
      intro d hd
      have hd_ico := (Finset.mem_filter.mp hd).1
      have hd_gt : k₀ < d := Nat.lt_of_not_le (Finset.mem_filter.mp hd).2
      have hd_lt : d < m₁ := (Finset.mem_Ico.mp hd_ico).2
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hrat1 : 1 ≤ (m₁ : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr (by exact_mod_cast hd_lt.le)
      have hlog_d_ge : α * Real.log (m₁ : ℝ) ≤ Real.log (d : ℝ) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hm1_pos α)
          (by have := Nat.lt_floor_add_one ((m₁ : ℝ) ^ α)
              have : (k₀ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd_gt
              linarith : (m₁ : ℝ) ^ α ≤ d)
        rwa [Real.log_rpow hm1_pos] at h1
      have hlog_d_pos : 0 < Real.log (d : ℝ) :=
        lt_of_lt_of_le (mul_pos hα_pos (by linarith)) hlog_d_ge
      have hdm_mono := hmono d m₁ (by omega) hd_lt.le
      have hϱ_mul_U : ϱ' d * U ^ 2 ≤ η * Real.log ((m₁ : ℝ) / (d : ℝ)) := by
        have h1 : r d - r m₁ ≤ r m₁ * Real.log ((m₁ : ℝ) / (d : ℝ)) / Real.log (d : ℝ) :=
          (le_div_iff₀ hlog_d_pos).mpr (by rw [Real.log_div hm1_pos.ne' hd_pos.ne']; linarith)
        have h2 : Real.log ((m₁ : ℝ) / (d : ℝ)) / Real.log (d : ℝ) ≤
            Real.log ((m₁ : ℝ) / (d : ℝ)) / (α * Real.log (m₁ : ℝ)) :=
          div_le_div_of_nonneg_left (Real.log_nonneg hrat1)
            (mul_pos hα_pos (by linarith)) hlog_d_ge
        have h12 : r d - r m₁ ≤
            r m₁ * (Real.log ((m₁ : ℝ) / (d : ℝ)) / (α * Real.log (m₁ : ℝ))) := by
          calc
            r d - r m₁ ≤ r m₁ * (Real.log ((m₁ : ℝ) / (d : ℝ)) / Real.log (d : ℝ)) := by
              simpa [mul_div_assoc] using h1
            _ ≤ r m₁ * (Real.log ((m₁ : ℝ) / (d : ℝ)) / (α * Real.log (m₁ : ℝ))) :=
              mul_le_mul_of_nonneg_left h2 hρ'p.le
        have hϱ_le : ϱ' d ≤
            (r m₁ / (α * (1 - r m₁))) *
              (Real.log ((m₁ : ℝ) / (d : ℝ)) / Real.log (m₁ : ℝ)) := by
          rw [show ϱ' d = (r d - r m₁) / (1 - r m₁) from
            convexTruncCorr_eq_of_le hconv hr0 (by linarith) hd_lt.le]
          refine (div_le_div_of_nonneg_right h12 (by linarith)).trans_eq ?_
          field_simp [hα_pos.ne', (show 1 - r m₁ ≠ 0 by linarith),
            (show Real.log (m₁ : ℝ) ≠ 0 by linarith)]
        have hU_div : U ^ 2 / Real.log (m₁ : ℝ) ≤ 4 :=
          (div_le_iff₀ (by linarith)).mpr (by linarith)
        have hc_nn : 0 ≤ r m₁ / (α * (1 - r m₁)) :=
          div_nonneg hρ'p.le (mul_nonneg hα_pos.le (by linarith))
        have hstep := mul_le_mul_of_nonneg_right hϱ_le (sq_nonneg U)
        have hstep2 := mul_le_mul_of_nonneg_left hU_div
          (mul_nonneg hc_nn (Real.log_nonneg hrat1))
        have heq1 : ((r m₁ / (α * (1 - r m₁))) *
            (Real.log ((m₁ : ℝ) / (d : ℝ)) / Real.log (m₁ : ℝ))) * U ^ 2 =
            (r m₁ / (α * (1 - r m₁))) * Real.log ((m₁ : ℝ) / (d : ℝ)) *
              (U ^ 2 / Real.log (m₁ : ℝ)) := by ring
        have heq2 : (r m₁ / (α * (1 - r m₁))) * Real.log ((m₁ : ℝ) / (d : ℝ)) * 4 =
            η * Real.log ((m₁ : ℝ) / (d : ℝ)) := by dsimp only [η]; ring
        linarith
      have hexp_le : Real.exp (ϱ' d * U ^ 2 / (1 + ϱ' d)) ≤ ((m₁ : ℝ) / (d : ℝ)) ^ η := by
        rw [Real.rpow_def_of_pos (div_pos hm1_pos hd_pos), mul_comm (Real.log _)]
        exact Real.exp_le_exp.mpr (le_trans (div_le_self (mul_nonneg (hϱ_bounds d hd_ico).1
          (sq_nonneg _)) (by linarith [(hϱ_bounds d hd_ico).1])) hϱ_mul_U)
      refine (bivariate_sub_mul_div_sq_le hU_ge1 (hϱ_bounds d hd_ico).1
        (hϱ_bounds d hd_ico).2 hδ1).trans ?_
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hϱ_mul_U (by positivity)) hexp_le
        (Real.exp_nonneg _) (mul_nonneg (by positivity)
          (mul_nonneg hη_nn (Real.log_nonneg hrat1)))).trans ?_
      rw [show (4 / Real.sqrt (1 - δ ^ 2)) * (η * Real.log ((m₁ : ℝ) / (d : ℝ))) *
          ((m₁ : ℝ) / (d : ℝ)) ^ η =
        (4 / Real.sqrt (1 - δ ^ 2)) * η *
          (Real.log ((m₁ : ℝ) / (d : ℝ)) * ((m₁ : ℝ) / (d : ℝ)) ^ η) by ring]
      refine (mul_le_mul_of_nonneg_left (log_mul_rpow_le hrat1 hη_le) (by positivity)).trans_eq ?_
      rw [Real.sqrt_div hm1_pos.le, div_eq_mul_inv]; ring
    have hsum_filt : ∑ d ∈ (Finset.Ico 1 m₁).filter (fun d ↦ ¬ d ≤ k₀), (Real.sqrt d)⁻¹ ≤
        2 * Real.sqrt (m₁ : ℝ) :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ by positivity)) (sum_inv_sqrt_Ico_le m₁)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)).trans ?_
    rw [← Finset.mul_sum, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hsum_filt (by positivity)).trans_eq ?_
    rw [show (2 / (m₁ : ℝ)) * ((16 / Real.sqrt (1 - δ ^ 2)) * η * Real.sqrt (m₁ : ℝ)) *
          (2 * Real.sqrt (m₁ : ℝ)) = (64 / Real.sqrt (1 - δ ^ 2)) * η *
            ((Real.sqrt (m₁ : ℝ) * Real.sqrt (m₁ : ℝ)) / (m₁ : ℝ)) by ring,
      Real.mul_self_sqrt hm1_pos.le, div_self hm1_pos.ne', mul_one]

private theorem theorem_2_3_upper_bound_pos {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsStationaryStdGaussianSeq X P r)
    (hconv : IsConvexSeq r) (hr0 : Tendsto r atTop (𝓝 0))
    (hlog_top : Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop)
    (hmono : ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → r m * Real.log m ≤ r n * Real.log n)
    (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ),
      P.real (posFloorWindowEvent β (uStrongSeq r β z) X) ≤
        cdf (gaussianReal 0 1) (z + ε) + ε := by
  have : IsProbabilityMeasure P := hX.isProb
  have hanti : Antitone r := hconv.antitone_of_tendsto_zero hr0
  obtain ⟨δ, hδ0, hδ1, hδ_bound⟩ :=
    exists_sup_abs_corr_lt_one hX.isCovarianceKernel hX.corr_zero hr0
  rcases hmono with ⟨N_mono, hmono⟩
  set α : ℝ := (1 - δ) / (2 * (1 + δ)); have hα_pos : 0 < α := by positivity
  let ρ' : ℝ → ℝ := fun β ↦ r (subBlockLen β)
  let a₁ : ℝ → ℝ := fun β ↦ normA 1 1 (β / Real.sqrt (1 - ρ' β))
  let s₁ : ℝ → ℝ := fun β ↦ (Real.sqrt (ρ' β) / Real.sqrt (1 - ρ' β)) * (ε / 2)
  let U : ℝ → ℝ := fun β ↦ a₁ β - s₁ β
  let η : ℝ → ℝ := fun β ↦ 4 * ρ' β / (α * (1 - ρ' β))
  have hρ'0 : Tendsto ρ' (𝓝[>] 0) (𝓝 0) := hr0.comp tendsto_subBlockLen_atTop
  have hη_zero : Tendsto η (𝓝[>] 0) (𝓝 0) := by
    have hnum : Tendsto (fun β : ℝ ↦ 4 * ρ' β) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul hρ'0
    have h1m : Tendsto (fun β : ℝ ↦ 1 - ρ' β) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hρ'0
    have hden : Tendsto (fun β : ℝ ↦ α * (1 - ρ' β)) (𝓝[>] 0) (𝓝 α) := by
      simpa using (tendsto_const_nhds (x := α)).mul h1m
    have hdiv := hnum.div hden hα_pos.ne'
    rwa [zero_div] at hdiv
  have hU_div := (tendsto_uSub_div_sqrt_two_log hr0 ε).2
  have hm1_p_top := tendsto_subBlockLen_mul_gaussianQ_atTop hconv hr0 hlog_top hε
  have htotal_zero : Tendsto (fun β : ℝ ↦
      ((subBlockLen β : ℝ) * gaussianQ (U β))⁻¹ +
      (4 * Real.sqrt (2 * Real.pi) * bivariateTailConst δ) * β ^ (α / 2) +
      (64 / Real.sqrt (1 - δ ^ 2)) * η β) (𝓝[>] 0) (𝓝 0) := by
    have hrpow : Tendsto (fun β : ℝ ↦ β ^ (α / 2)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ α / 2)).tendsto 0
      rw [Real.zero_rpow (by positivity)] at h; exact h.mono_left nhdsWithin_le_nhds
    simpa using ((tendsto_inv_atTop_zero.comp hm1_p_top).add
      (tendsto_const_nhds.mul hrpow)).add (tendsto_const_nhds.mul hη_zero)
  have hk0_top : Tendsto (fun β : ℝ ↦ ⌊(subBlockLen β : ℝ) ^ α⌋₊) (𝓝[>] 0) atTop := by
    rw [tendsto_atTop]; intro N
    filter_upwards [((tendsto_rpow_atTop hα_pos).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_subBlockLen_atTop)).eventually_ge_atTop (N : ℝ)]
      with β hβ; exact Nat.le_floor hβ
  filter_upwards [self_mem_nhdsWithin,
    eventually_threshold_W_bound hconv hr0 hlog_top ⟨N_mono, hmono⟩ z hε,
    eventually_subBlockLen_bounds, eventually_rhoFloor_pos hlog_top,
    hρ'0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    tendsto_log_inv_atTop_nhdsGT.eventually_ge_atTop 4,
    tendsto_subBlockLen_atTop.eventually_ge_atTop 2, hk0_top.eventually_ge_atTop N_mono,
    hm1_p_top.eventually_ge_atTop 1,
    hU_div.eventually (Ioi_mem_nhds (show (Real.sqrt (3 / 4 : ℝ) : ℝ) < 1 by
      rw [Real.sqrt_lt' one_pos]; norm_num)),
    (tendsto_div_sqrt_one_sub hρ'0).eventually
      (eventually_normA_sq_eq (d := 1) (r := 1) le_rfl le_rfl),
    (tendsto_beta_mul_uStrongSeq_atTop hr0 z).eventually_gt_atTop 0,
    hη_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    htotal_zero.eventually (Iic_mem_nhds hε)]
    with β (hβ : 0 < β) hW ⟨hm1_le, hlog_m1⟩ hρp hρ'half hL4 hm1_2 hk0N
      hm1p1 hU_lo hsq_a1 hβu_pos hη_le htot_le
  have hρ'p : 0 < ρ' β := lt_of_lt_of_le hρp (by rw [rhoFloor_apply]; exact hanti hm1_le)
  have hρ'1 : ρ' β < 1 := by linarith
  have hs1mρ' : 0 < Real.sqrt (1 - ρ' β) := Real.sqrt_pos.mpr (by linarith)
  have hu_pos : 0 < uStrongSeq r β z := pos_of_mul_pos_right hβu_pos hβ.le
  set j₀ : ℕ := ⌈uStrongSeq r β z⌉₊
  set W : ℝ := normB 1 1 β (ρ' β) + Real.sqrt (ρ' β) * (z + ε / 2)
  have hwin_sub : posFloorWindowEvent β (uStrongSeq r β z) X ⊆
      {ω | ∀ k : Fin (subBlockLen β), X ((j₀ : ℤ) + (k : ℤ)) ω ≤ W} := by
    intro ω hω k
    rw [mem_posFloorWindowEvent_iff] at hω
    have hj_ge : uStrongSeq r β z ≤ ((((j₀ : ℤ) + (k : ℤ) : ℤ) : ℝ)) := by
      have := Nat.le_ceil (uStrongSeq r β z)
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k.1]
    have hj_lt : ((((j₀ : ℤ) + (k : ℤ) : ℤ) : ℝ)) < uStrongSeq r β z + (⌊β⁻¹⌋₊ : ℝ) := by
      have := Nat.ceil_lt_add_one hu_pos.le
      have : (k.1 : ℝ) + 1 ≤ (subBlockLen β : ℝ) := by exact_mod_cast k.2
      have : (subBlockLen β : ℝ) ≤ (⌊β⁻¹⌋₊ : ℝ) := by exact_mod_cast hm1_le
      push_cast; linarith
    have hk_le : (k.1 : ℝ) ≤ (subBlockLen β : ℝ) := by exact_mod_cast k.2.le
    have hstep : β * (((j₀ : ℤ) + (k : ℤ) : ℤ) : ℝ) ≤
        β * ((j₀ : ℝ) + (subBlockLen β : ℝ)) := by
      push_cast; nlinarith
    exact le_trans (hω ((j₀ : ℤ) + (k : ℤ)) hj_ge hj_lt) (le_trans hstep hW)
  obtain ⟨Ω', _, P', Z, V, hP', hZ_meas, hV_meas, hV_law, hZ_law, hpair, hmap⟩ :=
    exists_convex_decomp_block hX hconv hr0 hρ'1 (j₀ : ℤ)
  have hP_eq : P.real {ω | ∀ k : Fin (subBlockLen β), X ((j₀ : ℤ) + (k : ℤ)) ω ≤ W} =
      P'.real {ω | ∀ k : Fin (subBlockLen β),
        Real.sqrt (1 - ρ' β) * Z (k : ℤ) ω + Real.sqrt (ρ' β) * V ω ≤ W} := by
    have hS : MeasurableSet {v : Fin (subBlockLen β) → ℝ | ∀ k, v k ≤ W} := by
      rw [show {v : Fin (subBlockLen β) → ℝ | ∀ k, v k ≤ W} =
            ⋂ k : Fin (subBlockLen β), {v | v k ≤ W} by ext v; simp]
      exact MeasurableSet.iInter fun k ↦ measurableSet_le (measurable_pi_apply k) measurable_const
    have hf : Measurable (fun ω (k : Fin (subBlockLen β)) ↦ X ((j₀ : ℤ) + (k : ℤ)) ω) :=
      measurable_pi_iff.mpr fun k ↦ hX.measurable _
    have hg : Measurable (fun ω (k : Fin (subBlockLen β)) ↦
        Real.sqrt (1 - ρ' β) * Z (k : ℤ) ω + Real.sqrt (ρ' β) * V ω) :=
      measurable_pi_iff.mpr fun k ↦ ((hZ_meas (k : ℤ)).const_mul _).add (hV_meas.const_mul _)
    change P.real ((fun ω (k : Fin (subBlockLen β)) ↦ X ((j₀ : ℤ) + (k : ℤ)) ω) ⁻¹'
        {v | ∀ k, v k ≤ W}) =
      P'.real ((fun ω (k : Fin (subBlockLen β)) ↦
          Real.sqrt (1 - ρ' β) * Z (k : ℤ) ω + Real.sqrt (ρ' β) * V ω) ⁻¹'
        {v | ∀ k, v k ≤ W})
    rw [measureReal_def, measureReal_def, ← Measure.map_apply hf hS, hmap, Measure.map_apply hg hS]
  have hsplit : {ω | ∀ k : Fin (subBlockLen β),
        Real.sqrt (1 - ρ' β) * Z (k : ℤ) ω + Real.sqrt (ρ' β) * V ω ≤ W} ⊆
      {ω | V ω ≤ z + ε} ∪ {ω | ∀ k : Fin (subBlockLen β), Z (k : ℤ) ω ≤ U β} := by
    intro ω hω
    by_cases hV : V ω ≤ z + ε
    · exact Or.inl hV
    · right; push Not at hV; intro k
      have hk := hω k
      have hV_le : Real.sqrt (ρ' β) * (z + ε) ≤ Real.sqrt (ρ' β) * V ω :=
        mul_le_mul_of_nonneg_left hV.le (Real.sqrt_nonneg _)
      have hU_eq : Real.sqrt (1 - ρ' β) * U β = W - Real.sqrt (ρ' β) * (z + ε) := by
        dsimp only [U, a₁, s₁, W]; rw [normB_apply, mul_sub]; field_simp [hs1mρ'.ne']; ring
      exact le_of_mul_le_mul_left (by linarith) hs1mρ'
  have hϱ_bounds : ∀ d ∈ Finset.Ico 1 (subBlockLen β),
      0 ≤ convexTruncCorr r (subBlockLen β) d ∧ convexTruncCorr r (subBlockLen β) d ≤ δ :=
    fun d hd ↦ by
      rw [convexTruncCorr_eq_of_le hconv hr0 hρ'1 (Finset.mem_Ico.mp hd).2.le]
      have hrd_ge : ρ' β ≤ r d := hanti (Finset.mem_Ico.mp hd).2.le
      have hrd_le_δ : r d ≤ δ := (le_abs_self (r d)).trans (hδ_bound d (Finset.mem_Ico.mp hd).1)
      refine ⟨div_nonneg (by linarith) (by linarith), le_trans ?_ hrd_le_δ⟩
      rw [div_le_iff₀ (by linarith)]; nlinarith
  change Real.sqrt (3 / 4 : ℝ) < U β / Real.sqrt (2 * Real.log β⁻¹) at hU_lo
  have hU_lo_mul :=
    (lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.log β⁻¹))).mp hU_lo
  have hU_ge1 : 1 ≤ U β := by
    have : 1 ≤ Real.sqrt (3 / 4 : ℝ) * Real.sqrt (2 * Real.log β⁻¹) := by
      rw [← Real.sqrt_mul (by norm_num), Real.le_sqrt zero_le_one (by positivity)]; linarith
    linarith
  have hU_sq_ge : (3 / 2 : ℝ) * Real.log β⁻¹ ≤ (U β) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hU_lo_mul.le 2
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)] at hsq; linarith
  have hU_sq_le : (U β) ^ 2 ≤ 2 * Real.log β⁻¹ := by
    have hU_le_a1 : U β ≤ a₁ β := by
      dsimp only [U]; linarith [show 0 ≤ s₁ β by dsimp only [s₁]; positivity]
    have ⟨_, hL1_ge, hL1_le⟩ := log_inv_div_sqrt_bounds hβ hL4 hρ'p.le hρ'half
    have ha1_sq_le : (a₁ β) ^ 2 ≤ 2 * Real.log β⁻¹ := by
      dsimp only [a₁]; rw [hsq_a1]
      simp only [Nat.choose_self, Nat.cast_one, inv_one, one_mul, div_one]
      rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, one_mul]
      have hlog_nn : 0 ≤ Real.log (2 * Real.log (β / Real.sqrt (1 - ρ' β))⁻¹) :=
        Real.log_nonneg (by linarith)
      have hc0 : Real.log ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ≤ 0 := by
        rw [Real.log_rpow (by positivity)]
        nlinarith [Real.log_nonneg (show 1 ≤ 2 * Real.pi by linarith [Real.two_le_pi])]
      linarith
    exact le_trans (pow_le_pow_left₀ (by linarith) hU_le_a1 2) ha1_sq_le
  have hPZ := paley_zygmund_block_le (by omega : 1 ≤ subBlockLen β) hZ_meas hZ_law hpair
    (fun d hd ↦ (hϱ_bounds d hd).1) (fun d hd ↦ lt_of_le_of_lt (hϱ_bounds d hd).2 hδ1) (U β)
  have hPZ_sum := paley_zygmund_sum_le hconv hr0 hmono hβ hδ0 hδ1 hm1_2
    (le_trans (by exact_mod_cast hm1_le) (Nat.floor_le (inv_nonneg.mpr hβ.le)))
    (by linarith) hlog_m1 hρ'p hρ'half hϱ_bounds hk0N hm1p1 hU_ge1 hU_sq_ge hU_sq_le hη_le
  have hZ_le_eps : P'.real {ω | ∀ k : Fin (subBlockLen β), Z (k : ℤ) ω ≤ U β} ≤ ε := by linarith
  have h1 := (measureReal_mono hwin_sub (measure_ne_top P _)).trans_eq hP_eq
  have h2 := (measureReal_mono hsplit (measure_ne_top P' _)).trans (measureReal_union_le _ _)
  rw [measureReal_Iic_of_hasLaw_stdNormal hV_meas hV_law] at h2; linarith

/-- **Theorem 2.3 (asymptotic upper bound)**: under the convexity, decay, and monotonicity
hypotheses of Theorem 2.3, for every `x y : ℝ` and `ε > 0`, eventually as `β → 0⁺`,
`P(negFloorWindowEvent β (u_β(x)) X ∩ posFloorWindowEvent β (u_β(y)) X) ≤ Φ(min x y + ε) + ε`. -/
theorem theorem_2_3_upper_bound {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsStationaryStdGaussianSeq X P r)
    (hconv : IsConvexSeq r) (hr0 : Tendsto r atTop (𝓝 0))
    (hlog_top : Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop)
    (hmono : ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → r m * Real.log m ≤ r n * Real.log n)
    (x y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ),
      P.real (negFloorWindowEvent β (uStrongSeq r β x) X ∩
        posFloorWindowEvent β (uStrongSeq r β y) X) ≤
        cdf (gaussianReal 0 1) (min x y + ε) + ε := by
  have : IsProbabilityMeasure P := hX.isProb
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy]
    filter_upwards [theorem_2_3_upper_bound_pos (isStationaryStdGaussianSeq_neg hX) hconv hr0
      hlog_top hmono x hε] with β hβ
    refine (measureReal_mono Set.inter_subset_left (measure_ne_top P _)).trans ?_
    rwa [negFloorWindowEvent_eq_posFloorWindowEvent_neg]
  · rw [min_eq_right hyx]
    filter_upwards [theorem_2_3_upper_bound_pos hX hconv hr0 hlog_top hmono y hε] with β hβ
    exact (measureReal_mono Set.inter_subset_right (measure_ne_top P _)).trans hβ

end

end Papers.arxiv_2303_01088
