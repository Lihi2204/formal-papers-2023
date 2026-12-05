module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Peter Oswald, "Convergence
   analysis of online algorithms for vector-valued kernel regression", arXiv:2309.07779 (v5),
   https://arxiv.org/abs/2309.07779v5. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07779.DivergenceAndExamples
public import Papers.arxiv_2309_07779.MainConvergence
public import Papers.arxiv_2309_07779.SpecialCaseCONSLower

import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# CONS Convergence Theory: Risk Equivalence, Theorem 2 Disproof and Repair, and Witnesses

This module completes Section 4.4 of `arXiv:2309.07779v5` (*Convergence analysis
of online algorithms for vector-valued kernel regression*, Michael Griebel & Peter Oswald),
building on `SpecialCaseCONSLower` (which provides canonical CONS measures/process and Theorem 3):

1. **$L^2_\rho(\mathbb{N}, \mathbb{R}) \simeq V_{P_\rho}^{-1}$ and risk identity**: exact
   equivalence between `‖f_v‖_{L^2_\rho}` and `‖v‖_{V_{P_\rho}^{-1}}`, and minimization formula
   `lsqRisk = ‖v - u‖_{V_{P_\rho}^{-1}}^2 + σ^2`.
2. **Theorem 2 — disproof of `t = max(...)` and sharp
   repair with `t = min(...)`**:
   - `theorem2_max_step_exponent_false` and `theorem2_max_step_exponent_universal_false`:
     rigorous refutation of the preprint's `t = max ((s+1)/(s+2)) ((sBar+3)/(sBar+4))` choice on
     `lp (fun _ : ℕ ↦ ℝ) 2` with a fixed strictly positive decreasing probability measure `ρ`.
   - `convergence_theorem2_cons` and `convergence_theorem2_cons_L2`: proof of the exact
     `(m + 1)^{-min((s-sBar)/(s+2), 2/(sBar+4))}` upper bound (`C = 8`) under the corrected choice
     `t = min ((s+1)/(s+2)) ((sBar+3)/(sBar+4))`, together with the `sBar = -1` (`L^2_ρ`)
     specialization (`t = min ((s+1)/(s+2)) (2/3)`).
3. **Infinite-dimensional non-vacuity witnesses on `lp (fun _ : ℕ ↦ ℝ) 2`**:
   - `theorem1_nonvacuous_infinite_dim` (Theorem 1),
   - `theorem2_and_theorem3_nonvacuous_infinite_dim` (repaired Theorem 2 and Theorem 3),
   - `divergence_nonvacuous_infinite_dim` (Section 4.3 divergence when `g ∉ Set.range P_ρ`).

## Source correspondence

Corresponds to `CA_LearningPaper_Revision_Accepted_final.tex` lines 1107–1185.

## Formalization notes

At `CA_LearningPaper_Revision_Accepted_final.tex` line 1130 (Theorem 2), the
preprint specifies `t = max ((s + 1) / (s + 2)) ((sBar + 3) / (sBar + 4))`. Whenever
`s < sBar + 2` (for instance `sBar = 0`, `s = 1`, where `t = 3 / 4`), the bias decay exponent is
`(t - 1) * (s - sBar) = -1 / 4 > -1 / 3`, refuting `\label{OnlineCONS}` even for a fixed `ρ` and
fixed `u ∈ V_{P_ρ}^s` (`theorem2_max_step_exponent_false`). Replacing `max` with `min` restores
Theorem 2 (`convergence_theorem2_cons`) with universal constant `C = 8` for all `s > sBar`.
-/

public section

namespace Papers.arxiv_2309_07779

open Filter MeasureTheory ProbabilityTheory TopologicalSpace Topology
open scoped ENNReal RealInnerProductSpace lp

local instance instSeparableSpaceLpTwo : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
  lp.separableSpace (by norm_num)

section L2ScaleAndRiskIdentification

variable {V Ω₀ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [SeparableSpace V]

/-- Identification `‖f_v‖_{L^2_\rho(\mathbb{N}, \mathbb{R})}^2 = \|v\|_{V_{P_\rho}^{-1}}^2`
(`CA_LearningPaper_Revision_Accepted_final.tex` line 1115). -/
theorem l2_norm_evalFeature_eq_spectralScaleNorm_neg_one (b : HilbertBasis ℕ ℝ V)
    (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (hρ : ∀ i : ℕ, 0 < ρ.real {i}) (v : V) :
    ∫ i : ℕ, (b.repr v i) ^ 2 ∂ρ =
      ((covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
        (isBoundedFeature_consFeatureMap b)).spectralScaleNorm (-1) v) ^ 2 := by
  have h1 : ∫ i : ℕ, (b.repr v i) ^ 2 ∂ρ =
      ∫ i : ℕ, ‖(consFeatureMap b i).adjoint v‖ ^ 2 ∂ρ := by
    refine integral_congr_ae (ae_of_all ρ fun i ↦ ?_)
    dsimp only
    rw [consFeatureMap_adjoint, Real.norm_eq_abs, sq_abs]
  rw [h1, ← inner_covOp_self (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
    (isBoundedFeature_consFeatureMap b)]
  rw [spectralScaleNorm_consFeatureMap_sq_eq_tsum b ρ
    (isWeaklyMeasurableFeature_consFeatureMap b) (isBoundedFeature_consFeatureMap b) hρ (-1) v]
  have has := ContinuousLinearMap.hasSum_inner_self_of_hilbertBasis
    (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
      (isBoundedFeature_consFeatureMap b)) b
    (covOp_consFeatureMap_basis b ρ (isWeaklyMeasurableFeature_consFeatureMap b)
      (isBoundedFeature_consFeatureMap b)) v
  rw [← has.tsum_eq]
  exact tsum_congr fun i ↦ by rw [neg_neg, Real.rpow_one]

/-- Least-squares risk formula `J(v) = ‖v - u‖_{V_{P_\rho}^{-1}}^2 + σ^2` with unique
minimizer `u` (`CA_LearningPaper_Revision_Accepted_final.tex` lines 1117–1120). -/
theorem lsqRisk_consSamples_eq [MeasurableSpace Ω₀] (b : HilbertBasis ℕ ℝ V) (u : V)
    {P : Measure Ω₀} [IsProbabilityMeasure P] {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    (hρ : ∀ i : ℕ, 0 < ρ.real {i})
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ} {σ : ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hidx_law : ∀ k, HasLaw (samplesIdx k) ρ P)
    (hnoise_meas : ∀ k, Measurable (samplesNoise k))
    (hnoise_mem : ∀ k, MemLp (samplesNoise k) 2 P)
    (hnoise_mean : ∀ k, ∫ ω₀, samplesNoise k ω₀ ∂P = 0)
    (hnoise_var : ∀ k, ∫ ω₀, (samplesNoise k ω₀) ^ 2 ∂P = σ ^ 2)
    (hidx_noise_indep : ∀ k, IndepFun (samplesIdx k) (samplesNoise k) P) (v : V) :
    let μ := P.map (consSamples b u samplesIdx samplesNoise 0)
    lsqRisk (consFeatureMap b) μ v =
      ((covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
        (isBoundedFeature_consFeatureMap b)).spectralScaleNorm (-1) (v - u)) ^ 2 + σ ^ 2 := by
  intro μ
  have hy2 := integrable_consSamples_snd_sq b u (hidx_meas 0) (hnoise_meas 0) (hnoise_mem 0)
  have hu := covOp_consSamples_eq_meanFeatureOutput b u (hidx_meas 0) (hidx_law 0)
    (hnoise_meas 0) (hnoise_mem 0) (hnoise_mean 0) (hidx_noise_indep 0)
    (isWeaklyMeasurableFeature_consFeatureMap b) (isBoundedFeature_consFeatureMap b)
  have hr := lsqRisk_eq_add_covOp_sub (isWeaklyMeasurableFeature_consFeatureMap b)
    (isBoundedFeature_consFeatureMap b) hy2 hu v
  have hnv := noiseVar_consSamples b u (hidx_meas 0) (hnoise_meas 0) (hnoise_var 0)
  have hcov : ⟪covOp (consFeatureMap b) μ.fst (isWeaklyMeasurableFeature_consFeatureMap b)
      (isBoundedFeature_consFeatureMap b) (v - u), v - u⟫ =
      ((covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
        (isBoundedFeature_consFeatureMap b)).spectralScaleNorm (-1) (v - u)) ^ 2 := by
    rw [covOp_consSamples_fst b u (hidx_meas 0) (hidx_law 0) (hnoise_meas 0), inner_covOp_self]
    have heq : ∫ i : ℕ, ‖(consFeatureMap b i).adjoint (v - u)‖ ^ 2 ∂ρ =
        ∫ i : ℕ, (b.repr (v - u) i) ^ 2 ∂ρ :=
      integral_congr_ae (ae_of_all ρ fun i ↦ by
        dsimp only; rw [consFeatureMap_adjoint, Real.norm_eq_abs, sq_abs])
    rw [heq, l2_norm_evalFeature_eq_spectralScaleNorm_neg_one b ρ hρ (v - u)]
  rw [hr, lsqRisk_eq_noiseVar, hnv, hcov, add_comm]

end L2ScaleAndRiskIdentification

section Theorem2DisproofAndRepair

private lemma sum_range_prodPi_mul_sumProdPi_le {A t a : ℝ} (hA0 : 0 < A) (hA1 : A ≤ 1 / 2)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (ht0 : 0 < t) (ht1 : t < 1) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), prodPi A t a k m * sumProdPi A t a k ≤
      (min (2 * (A * a)⁻¹ * ((m : ℝ) + 1) ^ t) ((m : ℝ) + 1)) ^ 2 := by
  have hAa : A * a ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith : A ≤ 1) ha0.le).trans
    (by linarith)
  set B : ℝ := min (2 * (A * a)⁻¹ * ((m : ℝ) + 1) ^ t) ((m : ℝ) + 1)
  have hSk_le : ∀ k ∈ Finset.range (m + 1), sumProdPi A t a k ≤ B := fun k hk ↦ by
    have hkm : (k : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) 1
    obtain ⟨h1, h2⟩ := sumProdPi_le hA0 hA1 ha0 ha1 ht0 ht1 k
    refine le_min (h1.trans ?_) (h2.trans hkm)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hkm ht0.le) (by positivity)
  have hSm_le : sumProdPi A t a m ≤ B := hSk_le m (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hB_nn : 0 ≤ B := le_min (by positivity) (by positivity)
  calc ∑ k ∈ Finset.range (m + 1), prodPi A t a k m * sumProdPi A t a k
      ≤ ∑ k ∈ Finset.range (m + 1), prodPi A t a k m * B :=
        Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_left (hSk_le k hk) (prodPi_nonneg hA0.le ht0.le ha0.le hAa k m)
    _ = sumProdPi A t a m * B := by rw [← Finset.sum_mul, sumProdPi_def]
    _ ≤ B * B := mul_le_mul_of_nonneg_right hSm_le hB_nn
    _ = B ^ 2 := (sq B).symm

private lemma mode_bias_bound_cons {A t a sBar s : ℝ} (hA0 : 0 < A) (hA1 : A ≤ 1 / 2)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (ht0 : 0 < t) (ht1 : t < 1) (hs : sBar < s) (m : ℕ)
    (hpow1 : ((m : ℝ) + 1) ^ (-(1 - t) * (s - sBar)) ≤
      ((m : ℝ) + 1) ^ (-min ((s - sBar) / (s + 2)) (2 / (sBar + 4))))
    (hpow2 : s - sBar ≤ 2 →
      ((m : ℝ) + 1) ^ ((t - 1) * (s - sBar)) ≤
        ((m : ℝ) + 1) ^ (-min ((s - sBar) / (s + 2)) (2 / (sBar + 4))))
    (hpow3 : 2 ≤ s - sBar →
      ((m : ℝ) + 1) ^ (2 * (t - 1)) ≤
        ((m : ℝ) + 1) ^ (-min ((s - sBar) / (s + 2)) (2 / (sBar + 4)))) :
    a ^ (-sBar) * ((m : ℝ) + 1) ^ (-2 : ℤ) *
        (2 * ∑ k ∈ Finset.range (m + 1), prodPi A t a k m * sumProdPi A t a k) ≤
      8 * ((m : ℝ) + 1) ^ (-min ((s - sBar) / (s + 2)) (2 / (sBar + 4))) *
        A ^ (sBar - s) * a ^ (-s) := by
  set M : ℝ := (m : ℝ) + 1
  set γ : ℝ := min ((s - sBar) / (s + 2)) (2 / (sBar + 4))
  set x : ℝ := A * a
  have hM : 0 < M := by positivity
  have hx0 : 0 < x := mul_pos hA0 ha0
  have hx1 : x ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith : A ≤ 1) ha0.le).trans (by linarith)
  have hsum := sum_range_prodPi_mul_sumProdPi_le hA0 hA1 ha0 ha1 ht0 ht1 m
  have ha_id : a ^ (-sBar) = A ^ (sBar - s) * x ^ (s - sBar) * a ^ (-s) := by
    rw [Real.mul_rpow hA0.le ha0.le, ← mul_assoc, ← Real.rpow_add hA0,
      show sBar - s + (s - sBar) = 0 by ring, Real.rpow_zero, one_mul,
      ← Real.rpow_add ha0, show s - sBar + -s = -sBar by ring]
  have hM_inv2 : M ^ (-2 : ℤ) = (M ^ 2)⁻¹ := by norm_num [zpow_neg]
  have hmin_bound : M ^ (-2 : ℤ) * (2 * ∑ k ∈ Finset.range (m + 1),
      prodPi A t a k m * sumProdPi A t a k) ≤ 8 * M ^ (-γ) * x ^ (sBar - s) := by
    by_cases hI : x ≤ M ^ (t - 1)
    · have hB : (min (2 * x⁻¹ * M ^ t) M) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (le_min (by positivity) hM.le) (min_le_right _ _) 2
      have h1 : M ^ (-2 : ℤ) * (2 * ∑ k ∈ Finset.range (m + 1),
          prodPi A t a k m * sumProdPi A t a k) ≤ 2 := by
        calc M ^ (-2 : ℤ) * (2 * ∑ k ∈ Finset.range (m + 1),
              prodPi A t a k m * sumProdPi A t a k)
            ≤ (M ^ 2)⁻¹ * (2 * (min (2 * x⁻¹ * M ^ t) M) ^ 2) := by rw [hM_inv2]; gcongr
          _ ≤ (M ^ 2)⁻¹ * (2 * M ^ 2) := by gcongr
          _ = 2 := by field_simp [hM.ne']
      have h2 : (1 : ℝ) ≤ M ^ (-γ) * x ^ (sBar - s) := by
        have hxp : x ^ (s - sBar) ≤ (M ^ (t - 1)) ^ (s - sBar) :=
          Real.rpow_le_rpow hx0.le hI (sub_pos.mpr hs).le
        rw [← Real.rpow_mul hM.le, show (t - 1) * (s - sBar) = -(1 - t) * (s - sBar) by ring]
          at hxp
        calc (1 : ℝ) = x ^ (s - sBar) * x ^ (sBar - s) := by
              rw [← Real.rpow_add hx0, show (s - sBar) + (sBar - s) = 0 by ring, Real.rpow_zero]
          _ ≤ M ^ (-γ) * x ^ (sBar - s) :=
              mul_le_mul_of_nonneg_right (hxp.trans hpow1) (Real.rpow_nonneg hx0.le (sBar - s))
      linarith
    · push Not at hI
      have hB : (min (2 * x⁻¹ * M ^ t) M) ^ 2 ≤ 4 * x ^ (-2 : ℝ) * M ^ (2 * t) := by
        have hle := pow_le_pow_left₀ (le_min (by positivity) hM.le)
          (min_le_left (2 * x⁻¹ * M ^ t) M) 2
        refine hle.trans_eq ?_
        rw [mul_pow, mul_pow, inv_pow, ← Real.rpow_natCast x 2, ← Real.rpow_neg hx0.le,
          ← Real.rpow_natCast (M ^ t) 2, ← Real.rpow_mul hM.le]
        push_cast; ring_nf
      have h1 : M ^ (-2 : ℤ) * (2 * ∑ k ∈ Finset.range (m + 1),
          prodPi A t a k m * sumProdPi A t a k) ≤ 8 * M ^ (2 * (t - 1)) * x ^ (-2 : ℝ) := by
        have hMpow : (M ^ 2)⁻¹ * M ^ (2 * t) = M ^ (2 * (t - 1)) := by
          rw [← Real.rpow_natCast M 2, ← Real.rpow_neg hM.le, ← Real.rpow_add hM]
          push_cast; congr 1; ring
        calc M ^ (-2 : ℤ) * (2 * ∑ k ∈ Finset.range (m + 1),
              prodPi A t a k m * sumProdPi A t a k)
            ≤ (M ^ 2)⁻¹ * (2 * (min (2 * x⁻¹ * M ^ t) M) ^ 2) := by rw [hM_inv2]; gcongr
          _ ≤ (M ^ 2)⁻¹ * (2 * (4 * x ^ (-2 : ℝ) * M ^ (2 * t))) := by gcongr
          _ = 8 * ((M ^ 2)⁻¹ * M ^ (2 * t)) * x ^ (-2 : ℝ) := by ring
          _ = 8 * M ^ (2 * (t - 1)) * x ^ (-2 : ℝ) := by rw [hMpow]
      have h2 : M ^ (2 * (t - 1)) * x ^ (-2 : ℝ) ≤ M ^ (-γ) * x ^ (sBar - s) := by
        have hx_split : x ^ (-2 : ℝ) = x ^ (s - sBar - 2) * x ^ (sBar - s) := by
          rw [← Real.rpow_add hx0]; congr 1; ring
        rw [hx_split]
        by_cases h2 : s - sBar ≤ 2
        · have hx_le : x ^ (s - sBar - 2) ≤ (M ^ (t - 1)) ^ (s - sBar - 2) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hM _) hI.le (by linarith)
          rw [← Real.rpow_mul hM.le] at hx_le
          calc M ^ (2 * (t - 1)) * (x ^ (s - sBar - 2) * x ^ (sBar - s))
              ≤ M ^ (2 * (t - 1)) * (M ^ ((t - 1) * (s - sBar - 2)) * x ^ (sBar - s)) := by
                gcongr
            _ = (M ^ (2 * (t - 1)) * M ^ ((t - 1) * (s - sBar - 2))) * x ^ (sBar - s) := by ring
            _ = M ^ ((t - 1) * (s - sBar)) * x ^ (sBar - s) := by
                rw [← Real.rpow_add hM]; congr 2; ring
            _ ≤ M ^ (-γ) * x ^ (sBar - s) :=
                mul_le_mul_of_nonneg_right (hpow2 h2) (Real.rpow_nonneg hx0.le _)
        · push Not at h2
          have hx_le : x ^ (s - sBar - 2) ≤ 1 := Real.rpow_le_one hx0.le hx1 (by linarith)
          calc M ^ (2 * (t - 1)) * (x ^ (s - sBar - 2) * x ^ (sBar - s))
              ≤ M ^ (2 * (t - 1)) * (1 * x ^ (sBar - s)) := by gcongr
            _ = M ^ (2 * (t - 1)) * x ^ (sBar - s) := by ring
            _ ≤ M ^ (-γ) * x ^ (sBar - s) :=
                mul_le_mul_of_nonneg_right (hpow3 h2.le) (Real.rpow_nonneg hx0.le _)
      linarith
  have hmul := mul_le_mul_of_nonneg_left hmin_bound
    (mul_nonneg (Real.rpow_nonneg hA0.le (sBar - s))
      (mul_nonneg (Real.rpow_nonneg hx0.le (s - sBar)) (Real.rpow_nonneg ha0.le (-s))))
  have hrhs_eq : A ^ (sBar - s) * x ^ (s - sBar) * a ^ (-s) * (8 * M ^ (-γ) * x ^ (sBar - s)) =
      8 * M ^ (-γ) * A ^ (sBar - s) * a ^ (-s) := by
    calc A ^ (sBar - s) * x ^ (s - sBar) * a ^ (-s) * (8 * M ^ (-γ) * x ^ (sBar - s))
        = 8 * M ^ (-γ) * A ^ (sBar - s) * (x ^ (s - sBar) * x ^ (sBar - s)) * a ^ (-s) := by ring
      _ = 8 * M ^ (-γ) * A ^ (sBar - s) * a ^ (-s) := by
          rw [← Real.rpow_add hx0, show (s - sBar) + (sBar - s) = 0 by ring, Real.rpow_zero,
            mul_one]
  calc a ^ (-sBar) * M ^ (-2 : ℤ) * (2 * ∑ k ∈ Finset.range (m + 1),
          prodPi A t a k m * sumProdPi A t a k)
      = (A ^ (sBar - s) * x ^ (s - sBar) * a ^ (-s)) *
          (M ^ (-2 : ℤ) * (2 * ∑ k ∈ Finset.range (m + 1),
            prodPi A t a k m * sumProdPi A t a k)) := by rw [ha_id]; ring
    _ ≤ (A ^ (sBar - s) * x ^ (s - sBar) * a ^ (-s)) * (8 * M ^ (-γ) * x ^ (sBar - s)) := by
        simpa only [mul_assoc] using hmul
    _ = 8 * M ^ (-γ) * A ^ (sBar - s) * a ^ (-s) := hrhs_eq

private lemma mode_var_bound_cons {A t a sBar s σ : ℝ} (hA0 : 0 < A) (hA1 : A ≤ 1 / 2)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (ht0 : 0 < t) (ht1 : t < 1)
    (_hsBar_lo : -1 ≤ sBar) (hsBar_hi : sBar ≤ 0) (m : ℕ)
    (hpow : ((m : ℝ) + 1) ^ ((1 - t) * (sBar + 2) - 1) ≤
      ((m : ℝ) + 1) ^ (-min ((s - sBar) / (s + 2)) (2 / (sBar + 4)))) :
    a ^ (-sBar) * ((m : ℝ) + 1) ^ (-2 : ℤ) *
        (a * σ ^ 2 * ∑ k ∈ Finset.range m,
          ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t a (k + 1) m) ≤
      ((m : ℝ) + 1) ^ (-min ((s - sBar) / (s + 2)) (2 / (sBar + 4))) *
        A ^ (2 + sBar) * σ ^ 2 * a := by
  set M : ℝ := (m : ℝ) + 1
  set γ : ℝ := min ((s - sBar) / (s + 2)) (2 / (sBar + 4))
  have hM : 0 < M := by positivity
  have hM_inv2 : M ^ (-2 : ℤ) = M ^ (-2 : ℝ) := by norm_num
  have hcore : a ^ (-sBar) * M ^ (-2 : ℤ) *
      ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t a (k + 1) m ≤
      M ^ (-γ) * A ^ (2 + sBar) := by
    by_cases hI : A * a ≤ M ^ (t - 1)
    · have ha_le : a ≤ A⁻¹ * M ^ (t - 1) := by
        calc a = A⁻¹ * (A * a) := by field_simp [hA0.ne']
          _ ≤ A⁻¹ * M ^ (t - 1) := mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hA0.le)
      have ha_pow : a ^ (-sBar) ≤ (A⁻¹ * M ^ (t - 1)) ^ (-sBar) :=
        Real.rpow_le_rpow ha0.le ha_le (neg_nonneg.mpr hsBar_hi)
      rw [Real.mul_rpow (inv_nonneg.mpr hA0.le) (Real.rpow_nonneg hM.le _),
        Real.inv_rpow hA0.le, ← Real.rpow_neg hA0.le, neg_neg, ← Real.rpow_mul hM.le] at ha_pow
      have hsum := sum_stepParam_sq_prodPi_le_small hA0.le (by linarith) ht0.le ht1.le ha0.le ha1 m
      have hA_sq : A ^ sBar * A ^ 2 = A ^ (2 + sBar) := by
        rw [← Real.rpow_natCast A 2, ← Real.rpow_add hA0]; push_cast; ring_nf
      have hM_exp : M ^ (-2 : ℤ) * M ^ ((t - 1) * (-sBar)) * M ^ (3 - 2 * t) =
          M ^ ((1 - t) * (sBar + 2) - 1) := by
        rw [hM_inv2, ← Real.rpow_add hM, ← Real.rpow_add hM]; congr 1; ring
      calc a ^ (-sBar) * M ^ (-2 : ℤ) * ∑ k ∈ Finset.range m,
            ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t a (k + 1) m
          ≤ (A ^ sBar * M ^ ((t - 1) * (-sBar))) * M ^ (-2 : ℤ) * (A ^ 2 * M ^ (3 - 2 * t)) := by
            gcongr; exact Finset.sum_nonneg fun k _ ↦ by
              refine mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
              exact prodPi_nonneg hA0.le ht0.le ha0.le
                ((mul_le_mul_of_nonneg_right (by linarith : A ≤ 1) ha0.le).trans (by linarith)) _ _
        _ = (A ^ sBar * A ^ 2) * (M ^ (-2 : ℤ) * M ^ ((t - 1) * (-sBar)) * M ^ (3 - 2 * t)) := by
            ring
        _ = A ^ (2 + sBar) * M ^ ((1 - t) * (sBar + 2) - 1) := by rw [hA_sq, hM_exp]
        _ ≤ A ^ (2 + sBar) * M ^ (-γ) := by gcongr
        _ = M ^ (-γ) * A ^ (2 + sBar) := mul_comm _ _
    · push Not at hI
      have ha_ge : A⁻¹ * M ^ (t - 1) ≤ a := by
        calc A⁻¹ * M ^ (t - 1) ≤ A⁻¹ * (A * a) := mul_le_mul_of_nonneg_left hI.le (by positivity)
          _ = a := by field_simp [hA0.ne']
      have ha_pow : a ^ (-sBar - 1) ≤ (A⁻¹ * M ^ (t - 1)) ^ (-sBar - 1) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hA0) (Real.rpow_pos_of_pos hM _))
          ha_ge (by linarith)
      rw [Real.mul_rpow (inv_nonneg.mpr hA0.le) (Real.rpow_nonneg hM.le _),
        Real.inv_rpow hA0.le, ← Real.rpow_neg hA0.le, ← Real.rpow_mul hM.le] at ha_pow
      have hsum := sum_stepParam_sq_prodPi_le_large hA0.le (by linarith) ht0.le ht1.le ha0 ha1 m
      have hA_exp : A ^ (-(-sBar - 1)) * A = A ^ (2 + sBar) := by
        conv_lhs => rhs; rw [← Real.rpow_one A]
        rw [← Real.rpow_add hA0]; congr 1; ring
      have hM_exp : M ^ (-2 : ℤ) * M ^ ((t - 1) * (-sBar - 1)) * M ^ (2 - t) =
          M ^ ((1 - t) * (sBar + 2) - 1) := by
        rw [hM_inv2, ← Real.rpow_add hM, ← Real.rpow_add hM]; congr 1; ring
      have ha_split : a ^ (-sBar) * a⁻¹ = a ^ (-sBar - 1) := by
        rw [← Real.rpow_neg_one a, ← Real.rpow_add ha0, sub_eq_add_neg]
      calc a ^ (-sBar) * M ^ (-2 : ℤ) * ∑ k ∈ Finset.range m,
            ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t a (k + 1) m
          ≤ a ^ (-sBar) * M ^ (-2 : ℤ) * (A * a⁻¹ * M ^ (2 - t)) := by gcongr
        _ = (a ^ (-sBar) * a⁻¹) * M ^ (-2 : ℤ) * A * M ^ (2 - t) := by ring
        _ = a ^ (-sBar - 1) * M ^ (-2 : ℤ) * A * M ^ (2 - t) := by rw [ha_split]
        _ ≤ (A ^ (-(-sBar - 1)) * M ^ ((t - 1) * (-sBar - 1))) * M ^ (-2 : ℤ) * A *
              M ^ (2 - t) := by gcongr
        _ = (A ^ (-(-sBar - 1)) * A) *
              (M ^ (-2 : ℤ) * M ^ ((t - 1) * (-sBar - 1)) * M ^ (2 - t)) := by ring
        _ = A ^ (2 + sBar) * M ^ ((1 - t) * (sBar + 2) - 1) := by rw [hA_exp, hM_exp]
        _ ≤ A ^ (2 + sBar) * M ^ (-γ) := by gcongr
        _ = M ^ (-γ) * A ^ (2 + sBar) := mul_comm _ _
  calc a ^ (-sBar) * M ^ (-2 : ℤ) * (a * σ ^ 2 * ∑ k ∈ Finset.range m,
          ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t a (k + 1) m)
      = (a ^ (-sBar) * M ^ (-2 : ℤ) * ∑ k ∈ Finset.range m,
          ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t a (k + 1) m) *
          (σ ^ 2 * a) := by ring
    _ ≤ (M ^ (-γ) * A ^ (2 + sBar)) * (σ ^ 2 * a) := by gcongr
    _ = M ^ (-γ) * A ^ (2 + sBar) * σ ^ 2 * a := by ring

private lemma min_step_exponent_props {sBar s : ℝ} (hsBar_lo : -1 ≤ sBar) (hs : sBar < s) :
    let t := min ((s + 1) / (s + 2)) ((sBar + 3) / (sBar + 4))
    let γ := min ((s - sBar) / (s + 2)) (2 / (sBar + 4))
    0 < t ∧ t < 1 ∧ -(1 - t) * (s - sBar) ≤ -γ ∧
      (s - sBar ≤ 2 → (t - 1) * (s - sBar) ≤ -γ) ∧
      (2 ≤ s - sBar → 2 * (t - 1) ≤ -γ) ∧
      (1 - t) * (sBar + 2) - 1 ≤ -γ := by
  intro t γ
  have hs2 : 0 < s + 2 := by linarith
  have hsb2 : 0 < sBar + 2 := by linarith
  have hsb4 : 0 < sBar + 4 := by linarith
  have ht0 : 0 < t := lt_min (div_pos (by linarith) hs2) (div_pos (by linarith) hsb4)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) ((div_lt_one hs2).mpr (by linarith))
  have hdiff_t : (sBar + 3) / (sBar + 4) - (s + 1) / (s + 2) =
      (sBar + 2 - s) / ((sBar + 4) * (s + 2)) := by
    field_simp [hsb4.ne', hs2.ne']; ring
  have hdiff_γ : 2 / (sBar + 4) - (s - sBar) / (s + 2) =
      (sBar + 2) * (sBar + 2 - s) / ((sBar + 4) * (s + 2)) := by
    field_simp [hsb4.ne', hs2.ne']; ring
  rcases le_total s (sBar + 2) with hle | hge
  · have ht_eq : t = (s + 1) / (s + 2) := min_eq_left (by
      rw [← sub_nonneg, hdiff_t]; exact div_nonneg (by linarith) (mul_pos hsb4 hs2).le)
    have hγ_eq : γ = (s - sBar) / (s + 2) := min_eq_left (by
      rw [← sub_nonneg, hdiff_γ]
      exact div_nonneg (mul_nonneg hsb2.le (by linarith)) (mul_pos hsb4 hs2).le)
    have h1t : 1 - t = 1 / (s + 2) := by rw [ht_eq]; field_simp [hs2.ne']; ring
    have he1 : -(1 - t) * (s - sBar) = -γ := by rw [h1t, hγ_eq]; ring
    have he2 : (t - 1) * (s - sBar) = -γ := by linarith [he1]
    have he3 : 2 ≤ s - sBar → 2 * (t - 1) ≤ -γ := fun hs2_ge ↦ by
      have hs_eq : s = sBar + 2 := by linarith
      rw [show 2 * (t - 1) = -(2 * (1 - t)) by ring, h1t, hγ_eq, hs_eq]
      ring_nf; exact le_rfl
    have he4 : (1 - t) * (sBar + 2) - 1 = -γ := by
      rw [h1t, hγ_eq]; field_simp [hs2.ne']; ring
    exact ⟨ht0, ht1, he1.le, fun _ ↦ he2.le, he3, he4.le⟩
  · have ht_eq : t = (sBar + 3) / (sBar + 4) := min_eq_right (by
      rw [← sub_nonpos, hdiff_t]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hsb4 hs2).le)
    have hγ_eq : γ = 2 / (sBar + 4) := min_eq_right (by
      rw [← sub_nonpos, hdiff_γ]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hsb2.le (by linarith))
        (mul_pos hsb4 hs2).le)
    have h1t : 1 - t = 1 / (sBar + 4) := by rw [ht_eq]; field_simp [hsb4.ne']; ring
    have he1 : -(1 - t) * (s - sBar) ≤ -γ := by
      rw [h1t, hγ_eq]
      have : 2 ≤ s - sBar := by linarith
      calc -(1 / (sBar + 4)) * (s - sBar) ≤ -(1 / (sBar + 4)) * 2 :=
            mul_le_mul_of_nonpos_left this (neg_nonpos.mpr (by positivity))
        _ = -(2 / (sBar + 4)) := by ring
    have he2 : s - sBar ≤ 2 → (t - 1) * (s - sBar) ≤ -γ := fun hs2_le ↦ by
      have hs_eq : s = sBar + 2 := by linarith
      rw [show (t - 1) * (s - sBar) = -((1 - t) * (s - sBar)) by ring, h1t, hγ_eq, hs_eq]
      ring_nf; exact le_rfl
    have he3 : 2 * (t - 1) = -γ := by
      rw [show 2 * (t - 1) = -(2 * (1 - t)) by ring, h1t, hγ_eq]; ring
    have he4 : (1 - t) * (sBar + 2) - 1 = -γ := by
      rw [h1t, hγ_eq]; field_simp [hsb4.ne']; ring
    exact ⟨ht0, ht1, he1, he2, fun _ ↦ he3.le, he4.le⟩

/-- **Repaired Theorem 2**: replacing `max` with
`t = min ((s + 1) / (s + 2)) ((sBar + 3) / (sBar + 4))` yields the convergence bound with universal
constant `C = 8` for all `-1 ≤ sBar ≤ 0 ≤ s` (`sBar < s`), `0 < A ≤ 1 / 2`, and `m : ℕ`
(automatically capturing saturation at `s = sBar + 2`). -/
theorem convergence_theorem2_cons {V Ω₀ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [SeparableSpace V] [MeasurableSpace Ω₀] (b : HilbertBasis ℕ ℝ V)
    {P : Measure Ω₀} [IsProbabilityMeasure P] {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    (hρ : ∀ i : ℕ, 0 < ρ.real {i})
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ} {σ : ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hidx_law : ∀ k, HasLaw (samplesIdx k) ρ P)
    (hnoise_meas : ∀ k, Measurable (samplesNoise k))
    (hnoise_mem : ∀ k, MemLp (samplesNoise k) 2 P)
    (hnoise_mean : ∀ k, ∫ ω₀, samplesNoise k ω₀ ∂P = 0)
    (hnoise_var : ∀ k, ∫ ω₀, (samplesNoise k ω₀) ^ 2 ∂P = σ ^ 2)
    (hpair_indep : iIndepFun (fun k ω₀ ↦ (samplesIdx k ω₀, samplesNoise k ω₀)) P)
    (hidx_noise_indep : ∀ k, IndepFun (samplesIdx k) (samplesNoise k) P)
    {sBar s A : ℝ} (hsBar_lo : -1 ≤ sBar) (hsBar_hi : sBar ≤ 0) (_hs0 : 0 ≤ s) (hs_lt : sBar < s)
    (hA0 : 0 < A) (hA1 : A ≤ 1 / 2)
    {u : V} (hu : (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
      (isBoundedFeature_consFeatureMap b)).MemSpectralScale s u)
    (m : ℕ) :
    let t := min ((s + 1) / (s + 2)) ((sBar + 3) / (sBar + 4))
    ∫ ω₀, ((covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
        (isBoundedFeature_consFeatureMap b)).spectralScaleNorm sBar
        (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
          (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m)) ^ 2 ∂P ≤
      8 * ((m : ℝ) + 1) ^ (-min ((s - sBar) / (s + 2)) (2 / (sBar + 4))) *
        (A ^ (sBar - s) * ((covOp (consFeatureMap b) ρ
          (isWeaklyMeasurableFeature_consFeatureMap b)
          (isBoundedFeature_consFeatureMap b)).spectralScaleNorm s u) ^ 2 +
          A ^ (2 + sBar) * σ ^ 2) := by
  intro t
  set Pρ := covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
    (isBoundedFeature_consFeatureMap b)
  set γ := min ((s - sBar) / (s + 2)) (2 / (sBar + 4))
  set M : ℝ := (m : ℝ) + 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨ht0, ht1, hp1, hp2, hp3, hp4⟩ := min_step_exponent_props hsBar_lo hs_lt
  have htsum := integral_spectralScaleNorm_sq_eq_tsum b A t u
    (isWeaklyMeasurableFeature_consFeatureMap b) (isBoundedFeature_consFeatureMap b) hρ hsBar_hi
    hidx_meas hnoise_meas hnoise_mem m
  have hsum_lhs := summable_integral_coord_onlineErr_sq b A t u (ρ := ρ) hsBar_hi hidx_meas
    hnoise_meas hnoise_mem m
  have hbias_sum : Summable fun i : ℕ ↦ (ρ.real {i}) ^ (-s) * (b.repr u i) ^ 2 := by
    have hm := (memSpectralScale_consFeatureMap_iff b ρ
      (isWeaklyMeasurableFeature_consFeatureMap b) (isBoundedFeature_consFeatureMap b) hρ s u).mp
      hu
    rw [b.memHilbertScale_def] at hm
    refine hm.congr fun i ↦ ?_
    rw [Real.inv_rpow (hρ i).le, ← Real.rpow_neg (hρ i).le, show -(2 * (s / 2)) = -s by ring]
  have hbias_tsum : ∑' i : ℕ, (ρ.real {i}) ^ (-s) * (b.repr u i) ^ 2 =
      (Pρ.spectralScaleNorm s u) ^ 2 :=
    (spectralScaleNorm_consFeatureMap_sq_eq_tsum b ρ (isWeaklyMeasurableFeature_consFeatureMap b)
      (isBoundedFeature_consFeatureMap b) hρ s u).symm
  obtain ⟨hρ_sum, hρ_tsum⟩ := summable_measureReal_singleton ρ
  let f1 : ℕ → ℝ := fun i ↦
    8 * M ^ (-γ) * A ^ (sBar - s) * ((ρ.real {i}) ^ (-s) * (b.repr u i) ^ 2)
  let f2 : ℕ → ℝ := fun i ↦ 8 * M ^ (-γ) * A ^ (2 + sBar) * σ ^ 2 * ρ.real {i}
  have hf1_sum : Summable f1 := hbias_sum.mul_left _
  have hf2_sum : Summable f2 := hρ_sum.mul_left _
  have hmode : ∀ i : ℕ, (ρ.real {i}) ^ (-sBar) *
      ∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
        (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2 ∂P ≤ f1 i + f2 i := by
    intro i
    have hρi_pos : 0 < ρ.real {i} := hρ i
    have hρi_le : ρ.real {i} ≤ 1 := by
      calc ρ.real {i} ≤ ρ.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [measureReal_def]
    have hsq_le := integral_coord_onlineErr_sq_le b hA0.le (by linarith : A ≤ 1) ht0.le σ u
      hidx_meas hidx_law hnoise_meas hnoise_mem hnoise_mean hnoise_var hpair_indep
      hidx_noise_indep i m
    have h1 := mul_le_mul_of_nonneg_left hsq_le (Real.rpow_nonneg hρi_pos.le (-sBar))
    have hb := mode_bias_bound_cons hA0 hA1 hρi_pos hρi_le ht0 ht1 hs_lt m
      (Real.rpow_le_rpow_of_exponent_le hM1 hp1)
      (fun h ↦ Real.rpow_le_rpow_of_exponent_le hM1 (hp2 h))
      (fun h ↦ Real.rpow_le_rpow_of_exponent_le hM1 (hp3 h))
    have hv := mode_var_bound_cons (s := s) (σ := σ) hA0 hA1 hρi_pos hρi_le ht0 ht1 hsBar_lo
      hsBar_hi m (Real.rpow_le_rpow_of_exponent_le hM1 hp4)
    have h8 : M ^ (-γ) * A ^ (2 + sBar) * σ ^ 2 * ρ.real {i} ≤ f2 i := by
      dsimp only [f2]
      have hnn : 0 ≤ M ^ (-γ) * A ^ (2 + sBar) * σ ^ 2 * ρ.real {i} :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg hA0.le _)) (sq_nonneg _)) hρi_pos.le
      linarith [hnn]
    have hsplit : (ρ.real {i}) ^ (-sBar) * (M ^ (-2 : ℤ) * (2 * (b.repr u i) ^ 2 *
          ∑ k ∈ Finset.range (m + 1),
            prodPi A t (ρ.real {i}) k m * sumProdPi A t (ρ.real {i}) k +
        ρ.real {i} * σ ^ 2 * ∑ k ∈ Finset.range m,
          ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t (ρ.real {i}) (k + 1) m)) =
        ((ρ.real {i}) ^ (-sBar) * M ^ (-2 : ℤ) * (2 * ∑ k ∈ Finset.range (m + 1),
            prodPi A t (ρ.real {i}) k m * sumProdPi A t (ρ.real {i}) k)) * (b.repr u i) ^ 2 +
          (ρ.real {i}) ^ (-sBar) * M ^ (-2 : ℤ) * (ρ.real {i} * σ ^ 2 * ∑ k ∈ Finset.range m,
            ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t (ρ.real {i}) (k + 1) m) := by
      ring
    calc (ρ.real {i}) ^ (-sBar) * ∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam
            (stepParam A t) 0 u (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2 ∂P
        ≤ _ := h1
      _ = _ := hsplit
      _ ≤ (8 * M ^ (-γ) * A ^ (sBar - s) * (ρ.real {i}) ^ (-s)) * (b.repr u i) ^ 2 +
            (M ^ (-γ) * A ^ (2 + sBar) * σ ^ 2 * ρ.real {i}) := by
          gcongr
      _ ≤ f1 i + f2 i := by dsimp only [f1]; linarith [h8]
  have hle_sum := hsum_lhs.tsum_le_tsum hmode (hf1_sum.add hf2_sum)
  rw [hf1_sum.tsum_add hf2_sum] at hle_sum
  have hf1_eq : ∑' i : ℕ, f1 i =
      8 * M ^ (-γ) * A ^ (sBar - s) * (Pρ.spectralScaleNorm s u) ^ 2 := by
    dsimp only [f1]; rw [tsum_mul_left, hbias_tsum]
  have hf2_eq : ∑' i : ℕ, f2 i = 8 * M ^ (-γ) * A ^ (2 + sBar) * σ ^ 2 := by
    dsimp only [f2]; rw [tsum_mul_left, hρ_tsum, mul_one]
  rw [htsum]
  calc ∑' i : ℕ, (ρ.real {i}) ^ (-sBar) * ∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam
          (stepParam A t) 0 u (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2 ∂P
      ≤ ∑' i : ℕ, f1 i + ∑' i : ℕ, f2 i := hle_sum
    _ = 8 * M ^ (-γ) * (A ^ (sBar - s) * (Pρ.spectralScaleNorm s u) ^ 2 +
          A ^ (2 + sBar) * σ ^ 2) := by rw [hf1_eq, hf2_eq]; ring

/-- **Repaired Theorem 2, `L^2_ρ(ℕ, ℝ)` specialization** (`CA_LearningPaper...` lines
1137–1138): for `sBar = -1` (where `‖v‖_{V_{P_ρ}^{-1}}^2 = ‖R^* v‖_{L^2_ρ}^2`), `0 ≤ s`, and
`0 < A ≤ 1 / 2`, the corrected step-size exponent `t = min ((s + 1) / (s + 2)) (2 / 3)` yields
the convergence rate `((m : ℝ) + 1) ^ (-min ((s + 1) / (s + 2)) (2 / 3))` with universal constant
`C = 8`. -/
theorem convergence_theorem2_cons_L2 {V Ω₀ : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V] [MeasurableSpace Ω₀]
    (b : HilbertBasis ℕ ℝ V)
    {P : Measure Ω₀} [IsProbabilityMeasure P] {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    (hρ : ∀ i : ℕ, 0 < ρ.real {i})
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ} {σ : ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hidx_law : ∀ k, HasLaw (samplesIdx k) ρ P)
    (hnoise_meas : ∀ k, Measurable (samplesNoise k))
    (hnoise_mem : ∀ k, MemLp (samplesNoise k) 2 P)
    (hnoise_mean : ∀ k, ∫ ω₀, samplesNoise k ω₀ ∂P = 0)
    (hnoise_var : ∀ k, ∫ ω₀, (samplesNoise k ω₀) ^ 2 ∂P = σ ^ 2)
    (hpair_indep : iIndepFun (fun k ω₀ ↦ (samplesIdx k ω₀, samplesNoise k ω₀)) P)
    (hidx_noise_indep : ∀ k, IndepFun (samplesIdx k) (samplesNoise k) P)
    {s A : ℝ} (hs0 : 0 ≤ s) (hA0 : 0 < A) (hA1 : A ≤ 1 / 2)
    {u : V} (hu : (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
      (isBoundedFeature_consFeatureMap b)).MemSpectralScale s u)
    (m : ℕ) :
    let t := min ((s + 1) / (s + 2)) (2 / 3)
    ∫ ω₀, (∫ i : ℕ, ((consFeatureMap b i).adjoint
        (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
          (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m)) ^ 2 ∂ρ) ∂P ≤
      8 * ((m : ℝ) + 1) ^ (-min ((s + 1) / (s + 2)) (2 / 3)) *
        (A ^ (-1 - s) * ((covOp (consFeatureMap b) ρ
          (isWeaklyMeasurableFeature_consFeatureMap b)
          (isBoundedFeature_consFeatureMap b)).spectralScaleNorm s u) ^ 2 + A * σ ^ 2) := by
  intro t
  have hbound := convergence_theorem2_cons b hρ hidx_meas hidx_law hnoise_meas hnoise_mem
    hnoise_mean hnoise_var hpair_indep hidx_noise_indep (sBar := -1) (s := s) (A := A)
    le_rfl (by norm_num) hs0 (by linarith) hA0 hA1 hu m
  dsimp only at hbound
  have ht_eq : min ((s + 1) / (s + 2)) (((-1 : ℝ) + 3) / (-1 + 4)) = t := by
    dsimp only [t]; norm_num
  have hγ_eq : -min ((s - (-1 : ℝ)) / (s + 2)) (2 / (-1 + 4)) =
      -min ((s + 1) / (s + 2)) (2 / 3) := by norm_num
  have hA_exp : A ^ ((2 : ℝ) + (-1 : ℝ)) = A := by
    rw [show (2 : ℝ) + (-1 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hlhs : ∀ ω₀ : Ω₀,
      (∫ i : ℕ, ((consFeatureMap b i).adjoint
          (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
            (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m)) ^ 2 ∂ρ) =
        ((covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
          (isBoundedFeature_consFeatureMap b)).spectralScaleNorm (-1)
          (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
            (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m)) ^ 2 := fun ω₀ ↦ by
    have heq : (fun i : ℕ ↦ ((consFeatureMap b i).adjoint
          (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
            (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m)) ^ 2) =
        fun i : ℕ ↦ (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
          (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2 := by
      funext i; rw [consFeatureMap_adjoint]
    rw [heq, l2_norm_evalFeature_eq_spectralScaleNorm_neg_one b ρ hρ]
  simp_rw [hlhs]
  rw [ht_eq, hγ_eq, hA_exp] at hbound
  exact hbound

private noncomputable def consCounterexVec : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun k : ℕ ↦ (1 / 2 : ℝ) ^ (((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)⁻¹, by
    change Memℓp (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)⁻¹) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have hshift : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num))
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hshift
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
      Nat.cast_add, Nat.cast_one]
    have hpow_le : ((1 / 2 : ℝ) ^ (((k : ℝ) + 1) / 2)) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) (Real.rpow_le_one (by positivity) (by norm_num) (by positivity))
    calc ((1 / 2 : ℝ) ^ (((k : ℝ) + 1) / 2)) ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹
        ≤ 1 * (((k : ℝ) + 1) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = (((k : ℝ) + 1) ^ 2)⁻¹ := one_mul _⟩

private lemma consCounterexVec_memSpectralScale :
    (covOp (consFeatureMap HilbertBasis.stdL2Basis) geomProbMeasure
      (isWeaklyMeasurableFeature_consFeatureMap _)
      (isBoundedFeature_consFeatureMap _)).MemSpectralScale 1 consCounterexVec := by
  rw [memSpectralScale_consFeatureMap_iff _ _ _ _ geomProbMeasure_pos,
    HilbertBasis.memHilbertScale_def]
  have hshift : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num))
  refine hshift.congr fun k ↦ ?_
  rw [geomProbMeasure_real_singleton, HilbertBasis.stdL2Basis_repr_apply,
    show consCounterexVec k = (1 / 2 : ℝ) ^ (((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)⁻¹ by rfl,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, mul_pow,
    ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (((k : ℝ) + 1) / 2)) 2,
    ← Real.rpow_mul (by norm_num), show (((k : ℝ) + 1) / 2) * (2 : ℕ) = (k : ℝ) + 1 by
      push_cast; ring,
    ← Real.rpow_natCast (1 / 2 : ℝ) (k + 1), Nat.cast_add, Nat.cast_one,
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (by norm_num) _).ne',
    inv_pow, Real.rpow_two]

private lemma two_pow_gt_cubic : ∀ n : ℕ, 18 ≤ n → ((3 * n + 1 : ℕ) : ℝ) ^ 3 < (2 : ℝ) ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk_r : (10 : ℝ) ≤ k := by
      have : (18 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hcube : 0 ≤ ((k : ℝ) - 10) ^ 3 := pow_nonneg (by linarith) 3
    have hsq : 0 ≤ ((k : ℝ) - 10) ^ 2 := sq_nonneg _
    have hstep : (((3 * (k + 1) + 1 : ℕ) : ℝ)) ^ 3 ≤ 2 * ((3 * k + 1 : ℕ) : ℝ) ^ 3 := by
      push_cast; linarith
    rw [pow_succ' (2 : ℝ) k]
    linarith

/-- **Refutation of Theorem 2 with `t = max(...)`** (`CA_LearningPaper...` line 1130): for
`sBar = 0`, `s = 1`, `A = 1 / 2`, `σ = 1`, `t = max ((s + 1) / (s + 2)) ((sBar + 3) / (sBar + 4))`
(`= 3 / 4`), even with a **single fixed** strictly positive decreasing probability measure `ρ`
(`geomProbMeasure`), a **single fixed** `u ∈ V_{P_ρ}^1` on infinite-dimensional
`V = lp (fun _ : ℕ ↦ ℝ) 2`, and the canonical i.i.d. CONS process, no constant `C` satisfies
`\label{OnlineCONS}` for all `m ≥ 1`. -/
theorem theorem2_max_step_exponent_false :
    let V := lp (fun _ : ℕ ↦ ℝ) 2
    let b := HilbertBasis.stdL2Basis
    let sBar : ℝ := 0
    let s : ℝ := 1
    let A : ℝ := 1 / 2
    let σ : ℝ := 1
    let t : ℝ := max ((s + 1) / (s + 2)) ((sBar + 3) / (sBar + 4))
    ∃ (ρ : Measure ℕ) (_ : IsProbabilityMeasure ρ),
      (∀ i : ℕ, 0 < ρ.real {i}) ∧
      Antitone (fun i : ℕ ↦ ρ.real {i}) ∧
      ∃ (u : V),
        ¬ FiniteDimensional ℝ V ∧
        (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
          (isBoundedFeature_consFeatureMap b)).MemSpectralScale s u ∧
        (∀ k : ℕ, Measurable (consIdx k)) ∧
        (∀ k : ℕ, HasLaw (consIdx k) ρ (consCanonicalMeasure ρ σ)) ∧
        (∀ k : ℕ, Measurable (consNoise k)) ∧
        (∀ k : ℕ, MemLp (consNoise k) 2 (consCanonicalMeasure ρ σ)) ∧
        (∀ k : ℕ, ∫ ω₀, consNoise k ω₀ ∂(consCanonicalMeasure ρ σ) = 0) ∧
        (∀ k : ℕ, ∫ ω₀, (consNoise k ω₀) ^ 2 ∂(consCanonicalMeasure ρ σ) = σ ^ 2) ∧
        iIndepFun (fun k ω₀ ↦ (consIdx k ω₀, consNoise k ω₀)) (consCanonicalMeasure ρ σ) ∧
        (∀ k : ℕ, IndepFun (consIdx k) (consNoise k) (consCanonicalMeasure ρ σ)) ∧
        ¬ ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
          ∫ ω₀, ((covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
              (isBoundedFeature_consFeatureMap b)).spectralScaleNorm sBar
              (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
                (fun k ↦ consSamples b u consIdx consNoise k ω₀) m)) ^ 2
            ∂(consCanonicalMeasure ρ σ) ≤
          C * ((m : ℝ) + 1) ^ (-min ((s - sBar) / (s + 2)) (2 / (sBar + 4))) *
            (A ^ (sBar - s) * ((covOp (consFeatureMap b) ρ
              (isWeaklyMeasurableFeature_consFeatureMap b)
              (isBoundedFeature_consFeatureMap b)).spectralScaleNorm s u) ^ 2 +
              A ^ (2 + sBar) * σ ^ 2) := by
  dsimp only
  have hnfd : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun hfd ↦ by
    have := hfd
    exact not_lt.mpr
      (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).aleph0_le_rank
      (Module.rank_lt_aleph0 ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
  refine ⟨geomProbMeasure, isProbabilityMeasure_geomProbMeasure, geomProbMeasure_pos,
    antitone_geomProbMeasure, consCounterexVec, hnfd, consCounterexVec_memSpectralScale,
    measurable_consIdx, hasLaw_consIdx geomProbMeasure 1, measurable_consNoise,
    memLp_consNoise geomProbMeasure 1, integral_consNoise geomProbMeasure 1,
    integral_consNoise_sq geomProbMeasure 1, iIndepFun_consPair geomProbMeasure 1,
    indepFun_consIdx_consNoise geomProbMeasure 1, ?_⟩
  rintro ⟨C, hC⟩
  set ρ := geomProbMeasure
  set u := consCounterexVec
  set P := consCanonicalMeasure ρ 1
  set Pρ := covOp (consFeatureMap HilbertBasis.stdL2Basis) ρ
    (isWeaklyMeasurableFeature_consFeatureMap _) (isBoundedFeature_consFeatureMap _)
  set Bconst : ℝ := C * ((1 / 2 : ℝ) ^ ((0 : ℝ) - 1) * (Pρ.spectralScaleNorm 1 u) ^ 2 +
    (1 / 2 : ℝ) ^ ((2 : ℝ) + 0) * 1 ^ 2)
  have ht_val : max (((1 : ℝ) + 1) / (1 + 2)) ((0 + 3) / (0 + 4)) = 3 / 4 := by norm_num
  have hγ_val : -min (((1 : ℝ) - 0) / (1 + 2)) (2 / (0 + 4)) = -(1 / 3) := by norm_num
  obtain ⟨n, hn18, hn_big⟩ : ∃ n : ℕ, 18 ≤ n ∧ 512 * max Bconst 0 < ((3 * n + 1 : ℕ) : ℝ) := by
    obtain ⟨n0, hn0⟩ := exists_nat_gt (512 * max Bconst 0)
    refine ⟨max 18 n0, le_max_left _ _, ?_⟩
    have h1 : (n0 : ℝ) < (3 * max 18 n0 + 1 : ℕ) := by
      exact_mod_cast (by omega : n0 < 3 * max 18 n0 + 1)
    linarith
  set k : ℕ := 3 * n
  set m : ℕ := 2 ^ (4 * k) - 1
  have hm_ge1 : 1 ≤ m := by
    have hk3 : 54 ≤ k := by omega
    have h2 : 2 ≤ 2 ^ (4 * k) := Nat.le_self_pow (by omega) 2
    omega
  have hm_succ : ((m : ℝ) + 1) = (2 : ℝ) ^ (4 * k) := by
    have h2 : 1 ≤ 2 ^ (4 * k) := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast (by omega : m + 1 = 2 ^ (4 * k))
  have hρk : ρ.real {k} = (1 / 2 : ℝ) ^ (k + 1) := geomProbMeasure_real_singleton k
  have hρk_pos : 0 < ρ.real {k} := geomProbMeasure_pos k
  have hcond : (1 / 2 : ℝ) * ρ.real {k} ≤ (1 / 2 : ℝ) * ((m : ℝ) + 1) ^ ((3 / 4 : ℝ) - 1) := by
    rw [hρk, hm_succ, ← Real.rpow_natCast (2 : ℝ) (4 * k), ← Real.rpow_mul (by norm_num)]
    rw [show ((4 * k : ℕ) : ℝ) * ((3 / 4 : ℝ) - 1) = -(k : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div, ← one_div_pow, pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  have hAa_nn : 0 ≤ (1 / 2 : ℝ) * ρ.real {k} := mul_nonneg (by norm_num) hρk_pos.le
  have hAa_le : (1 / 2 : ℝ) * ρ.real {k} ≤ 1 / 2 := by
    rw [hρk]
    have hpow1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    nlinarith
  have hsum_ge := sumProdPi_ge_of_mul_le (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
    hAa_nn hAa_le hcond
  have hexp_eval : Real.exp (-(2 * Real.log 2) * (1 / 2) / (1 - (3 / 4 : ℝ))) = 1 / 16 := by
    rw [show -(2 * Real.log 2) * (1 / 2) / (1 - (3 / 4 : ℝ)) = Real.log 2 * (-4 : ℝ) by ring,
      Real.exp_mul, Real.exp_log two_pos, show (-4 : ℝ) = (-4 : ℤ) by norm_num, Real.rpow_intCast]
    norm_num
  rw [hexp_eval] at hsum_ge
  have hE1 : (consCounterexVec k / ((m : ℝ) + 1)) * sumProdPi (1 / 2) (3 / 4) (ρ.real {k}) m =
      ∫ ω₀, HilbertBasis.stdL2Basis.repr (onlineErr (consFeatureMap HilbertBasis.stdL2Basis)
        regParam (stepParam (1 / 2) (3 / 4)) 0 u
        (fun j ↦ consSamples HilbertBasis.stdL2Basis u consIdx consNoise j ω₀) m) k ∂P := by
    rw [integral_coord_onlineErr_eq HilbertBasis.stdL2Basis (1 / 2) (3 / 4) u measurable_consIdx
      (hasLaw_consIdx ρ 1) measurable_consNoise (memLp_consNoise ρ 1) (integral_consNoise ρ 1)
      (iIndepFun_consPair ρ 1) (indepFun_consIdx_consNoise ρ 1) k m,
      HilbertBasis.stdL2Basis_repr_apply]
  have hE1_ge : consCounterexVec k / 16 ≤
      ∫ ω₀, HilbertBasis.stdL2Basis.repr (onlineErr (consFeatureMap HilbertBasis.stdL2Basis)
        regParam (stepParam (1 / 2) (3 / 4)) 0 u
        (fun j ↦ consSamples HilbertBasis.stdL2Basis u consIdx consNoise j ω₀) m) k ∂P := by
    rw [← hE1]
    have hck_nn : 0 ≤ consCounterexVec k := by
      change 0 ≤ (1 / 2 : ℝ) ^ (((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)⁻¹; positivity
    have hdiv : (1 / 16 : ℝ) ≤ sumProdPi (1 / 2) (3 / 4) (ρ.real {k}) m / ((m : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]; linarith
    calc consCounterexVec k / 16 = consCounterexVec k * (1 / 16) := by ring
      _ ≤ consCounterexVec k * (sumProdPi (1 / 2) (3 / 4) (ρ.real {k}) m / ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hdiv hck_nn
      _ = consCounterexVec k / ((m : ℝ) + 1) * sumProdPi (1 / 2) (3 / 4) (ρ.real {k}) m := by ring
  have hE2_ge := integral_coord_onlineErr_sq_ge HilbertBasis.stdL2Basis (1 / 2) (3 / 4) 1 u
    measurable_consIdx (hasLaw_consIdx ρ 1) measurable_consNoise (memLp_consNoise ρ 1)
    (integral_consNoise ρ 1) (integral_consNoise_sq ρ 1) (iIndepFun_consPair ρ 1)
    (indepFun_consIdx_consNoise ρ 1) k m
  have hvar_nn : 0 ≤ ((m : ℝ) + 1) ^ (-2 : ℤ) * (ρ.real {k} * (1 : ℝ) ^ 2 *
      ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ 2 * (stepParam (1 / 2) (3 / 4) j) ^ 2 *
        (prodPi (1 / 2) (3 / 4) (ρ.real {k}) (j + 1) m) ^ 2) :=
    mul_nonneg (zpow_nonneg (by positivity) _) (mul_nonneg (mul_nonneg hρk_pos.le (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hck_nn : 0 ≤ consCounterexVec k / 16 := by
    change 0 ≤ ((1 / 2 : ℝ) ^ (((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)⁻¹) / 16; positivity
  have hmode_ge : (consCounterexVec k / 16) ^ 2 ≤
      (ρ.real {k}) ^ (-(0 : ℝ)) * ∫ ω₀, (HilbertBasis.stdL2Basis.repr
        (onlineErr (consFeatureMap HilbertBasis.stdL2Basis) regParam (stepParam (1 / 2) (3 / 4)) 0 u
          (fun j ↦ consSamples HilbertBasis.stdL2Basis u consIdx consNoise j ω₀) m) k) ^ 2 ∂P := by
    rw [neg_zero, Real.rpow_zero, one_mul]
    exact (pow_le_pow_left₀ hck_nn hE1_ge 2).trans (by linarith [hE2_ge, hvar_nn])
  have htsum_eq := integral_spectralScaleNorm_sq_eq_tsum HilbertBasis.stdL2Basis (1 / 2) (3 / 4) u
    (isWeaklyMeasurableFeature_consFeatureMap _) (isBoundedFeature_consFeatureMap _)
    geomProbMeasure_pos (le_refl 0) measurable_consIdx measurable_consNoise (memLp_consNoise ρ 1) m
  have hsum_lhs := summable_integral_coord_onlineErr_sq HilbertBasis.stdL2Basis (1 / 2) (3 / 4) u
    (ρ := ρ) (le_refl 0) measurable_consIdx measurable_consNoise (memLp_consNoise ρ 1) m
  have htot_ge : (consCounterexVec k / 16) ^ 2 ≤
      ∫ ω₀, (Pρ.spectralScaleNorm 0 (onlineErr (consFeatureMap HilbertBasis.stdL2Basis) regParam
        (stepParam (1 / 2) (3 / 4)) 0 u
        (fun j ↦ consSamples HilbertBasis.stdL2Basis u consIdx consNoise j ω₀) m)) ^ 2 ∂P := by
    rw [htsum_eq]
    exact hmode_ge.trans (hsum_lhs.le_tsum k fun j _ ↦ mul_nonneg
      (Real.rpow_nonneg (geomProbMeasure_pos j).le _) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hC_m := hC m hm_ge1
  rw [ht_val, hγ_val] at hC_m
  have hC_scaled : ((m : ℝ) + 1) ^ (1 / 3 : ℝ) *
      ∫ ω₀, (Pρ.spectralScaleNorm 0 (onlineErr (consFeatureMap HilbertBasis.stdL2Basis) regParam
        (stepParam (1 / 2) (3 / 4)) 0 u
        (fun j ↦ consSamples HilbertBasis.stdL2Basis u consIdx consNoise j ω₀) m)) ^ 2 ∂P ≤
      Bconst := by
    have hmul := mul_le_mul_of_nonneg_left hC_m
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) (1 / 3 : ℝ))
    have hM_cancel : ((m : ℝ) + 1) ^ (1 / 3 : ℝ) * ((m : ℝ) + 1) ^ (-(1 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
    have hR : ((m : ℝ) + 1) ^ (1 / 3 : ℝ) * (C * ((m : ℝ) + 1) ^ (-(1 / 3 : ℝ)) *
        ((1 / 2 : ℝ) ^ ((0 : ℝ) - 1) * (Pρ.spectralScaleNorm 1 u) ^ 2 +
          (1 / 2 : ℝ) ^ ((2 : ℝ) + 0) * 1 ^ 2)) = Bconst := by
      calc _ = C * (((m : ℝ) + 1) ^ (1 / 3 : ℝ) * ((m : ℝ) + 1) ^ (-(1 / 3 : ℝ))) *
              ((1 / 2 : ℝ) ^ ((0 : ℝ) - 1) * (Pρ.spectralScaleNorm 1 u) ^ 2 +
                (1 / 2 : ℝ) ^ ((2 : ℝ) + 0) * 1 ^ 2) := by ring
        _ = Bconst := by rw [hM_cancel, mul_one]
    exact hmul.trans_eq hR
  have hLHS_ge : ((2 : ℝ) ^ n / 512) / (((3 * n + 1 : ℕ) : ℝ) ^ 2) ≤
      ((m : ℝ) + 1) ^ (1 / 3 : ℝ) * (consCounterexVec k / 16) ^ 2 := by
    have hck_sq : (consCounterexVec k / 16) ^ 2 =
        (1 / 512 : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) / ((k : ℝ) + 1) ^ 2 := by
      change (((1 / 2 : ℝ) ^ (((k : ℝ) + 1) / 2) * ((k : ℝ) + 1)⁻¹) / 16) ^ 2 = _
      rw [div_pow, mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (((k : ℝ) + 1) / 2)) 2,
        ← Real.rpow_mul (by norm_num), show (((k : ℝ) + 1) / 2) * (2 : ℕ) = (k : ℝ) + 1 by
          push_cast; ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one, one_div,
        ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num),
        show (-1 : ℝ) * (k : ℝ) = -(k : ℝ) by ring, inv_pow]
      ring
    have hM_pow : ((m : ℝ) + 1) ^ (1 / 3 : ℝ) = (2 : ℝ) ^ ((4 * n : ℕ) : ℝ) := by
      rw [hm_succ, ← Real.rpow_natCast 2 (4 * k), ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast [k]; ring
    have hcomb : (2 : ℝ) ^ ((4 * n : ℕ) : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) = (2 : ℝ) ^ n := by
      rw [← Real.rpow_add (by norm_num), show ((4 * n : ℕ) : ℝ) + -(k : ℝ) = (n : ℝ) by
        push_cast [k]; ring, Real.rpow_natCast]
    rw [hck_sq, hM_pow]
    refine le_of_eq ?_
    calc ((2 : ℝ) ^ n / 512) / (((3 * n + 1 : ℕ) : ℝ) ^ 2)
        = (1 / 512 : ℝ) * ((2 : ℝ) ^ ((4 * n : ℕ) : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) /
            ((k : ℝ) + 1) ^ 2 := by rw [hcomb]; dsimp only [k]; push_cast; ring
      _ = (2 : ℝ) ^ ((4 * n : ℕ) : ℝ) *
            ((1 / 512 : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) / ((k : ℝ) + 1) ^ 2) := by ring
  have hgt_B : max Bconst 0 < ((2 : ℝ) ^ n / 512) / (((3 * n + 1 : ℕ) : ℝ) ^ 2) := by
    have hpow3 := two_pow_gt_cubic n hn18
    have hpos_den : (0 : ℝ) < ((3 * n + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [lt_div_iff₀ hpos_den, lt_div_iff₀ (by norm_num : (0 : ℝ) < 512)]
    calc max Bconst 0 * ((3 * n + 1 : ℕ) : ℝ) ^ 2 * 512
        = (512 * max Bconst 0) * ((3 * n + 1 : ℕ) : ℝ) ^ 2 := by ring
      _ < ((3 * n + 1 : ℕ) : ℝ) * ((3 * n + 1 : ℕ) : ℝ) ^ 2 := by gcongr
      _ = ((3 * n + 1 : ℕ) : ℝ) ^ 3 := by ring
      _ < (2 : ℝ) ^ n := hpow3
  have hmul_tot := mul_le_mul_of_nonneg_left htot_ge
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) (1 / 3 : ℝ))
  linarith [le_max_left Bconst 0, hLHS_ge, hmul_tot, hC_scaled, hgt_B]

/-- Universal negation of Theorem 2 with `t = max(...)`. -/
theorem theorem2_max_step_exponent_universal_false :
    ¬ ∀ {V Ω₀ : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [SeparableSpace V] [MeasurableSpace Ω₀] (b : HilbertBasis ℕ ℝ V)
      {P : Measure Ω₀} [IsProbabilityMeasure P] {ρ : Measure ℕ} [IsProbabilityMeasure ρ],
      (∀ i : ℕ, 0 < ρ.real {i}) → Antitone (fun i : ℕ ↦ ρ.real {i}) →
      ∀ {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ} {σ : ℝ},
      (∀ k, Measurable (samplesIdx k)) →
      (∀ k, HasLaw (samplesIdx k) ρ P) →
      (∀ k, Measurable (samplesNoise k)) →
      (∀ k, MemLp (samplesNoise k) 2 P) →
      (∀ k, ∫ ω₀, samplesNoise k ω₀ ∂P = 0) →
      (∀ k, ∫ ω₀, (samplesNoise k ω₀) ^ 2 ∂P = σ ^ 2) →
      iIndepFun (fun k ω₀ ↦ (samplesIdx k ω₀, samplesNoise k ω₀)) P →
      (∀ k, IndepFun (samplesIdx k) (samplesNoise k) P) →
      ∀ {sBar s A : ℝ},
      -1 ≤ sBar → sBar ≤ 0 → 0 ≤ s → sBar < s → s ≤ sBar + 2 → 0 < A → A ≤ 1 / 2 → 0 ≤ σ →
      ∀ {u : V}, (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
        (isBoundedFeature_consFeatureMap b)).MemSpectralScale s u →
      ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      let t := max ((s + 1) / (s + 2)) ((sBar + 3) / (sBar + 4))
      ∫ ω₀, ((covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
          (isBoundedFeature_consFeatureMap b)).spectralScaleNorm sBar
          (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
            (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m)) ^ 2 ∂P ≤
        C * ((m : ℝ) + 1) ^ (-min ((s - sBar) / (s + 2)) (2 / (sBar + 4))) *
          (A ^ (sBar - s) * ((covOp (consFeatureMap b) ρ
            (isWeaklyMeasurableFeature_consFeatureMap b)
            (isBoundedFeature_consFeatureMap b)).spectralScaleNorm s u) ^ 2 +
            A ^ (2 + sBar) * σ ^ 2) := by
  intro h
  obtain ⟨ρ, _, hρ_pos, hρ_anti, u, _, hu_mem, hidx_m, hidx_l, hnoise_m, hnoise_lp, hnoise_0,
    hnoise_sq, hpair, hidx_n, hfalse⟩ := theorem2_max_step_exponent_false
  exact hfalse (h HilbertBasis.stdL2Basis hρ_pos hρ_anti hidx_m hidx_l hnoise_m hnoise_lp
    hnoise_0 hnoise_sq hpair hidx_n (sBar := 0) (s := 1) (A := 1 / 2)
    (by norm_num) (le_refl 0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (le_refl (1 / 2)) (by norm_num) hu_mem)

end Theorem2DisproofAndRepair

section InfiniteDimWitnesses

/-- Non-vacuity witness for `convergence_theorem1` and `convergence_theorem1_rkhs` on the
genuine infinite-dimensional separable Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2` (`V`), `Y = ℝ`,
`Ω = ℕ`, `Λ = 1`, `s = 1`, `σ = 1`, and compact injective `P_ρ`. -/
theorem theorem1_nonvacuous_infinite_dim :
    let V := lp (fun _ : ℕ ↦ ℝ) 2
    let b := HilbertBasis.stdL2Basis
    let R := consFeatureMap b
    let ρ := geomProbMeasure
    let u := b 0
    let P := consCanonicalMeasure ρ 1
    let samples := fun k ω₀ ↦ consSamples b u consIdx consNoise k ω₀
    let μ := P.map (samples 0)
    let hmeas := isWeaklyMeasurableFeature_consFeatureMap b
    let hbdd := isBoundedFeature_consFeatureMap b
    ¬ FiniteDimensional ℝ V ∧
      IsCompactOperator (covOp R μ.fst hmeas hbdd) ∧
      Function.Injective (covOp R μ.fst hmeas hbdd) ∧
      covOp R μ.fst hmeas hbdd u = meanFeatureOutput R μ ∧
      (covOp R μ.fst hmeas hbdd).MemSpectralScale 1 u ∧
      noiseVar R μ u = 1 ∧
      ∀ m : ℕ,
        ∫ ω₀, ‖u - onlineSeq R regParam (stepParam (2 * 1)⁻¹ ((1 + 1) / (2 + 1))) 0
            (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P ≤
          (2 * ‖u - 0‖ ^ 2 + 2 * ‖u‖ ^ 2 +
            8 * (1 : ℝ) ^ (1 : ℝ) * ((covOp R μ.fst hmeas hbdd).spectralScaleNorm 1 u) ^ 2 +
            noiseVar R μ u / 1) * ((m : ℝ) + 1) ^ (-(1 : ℝ) / (2 + 1)) := by
  dsimp only
  set V := lp (fun _ : ℕ ↦ ℝ) 2
  set b := HilbertBasis.stdL2Basis
  set R := consFeatureMap b
  set ρ := geomProbMeasure
  set u := b 0
  set P := consCanonicalMeasure ρ 1
  set samples := fun k ω₀ ↦ consSamples b u consIdx consNoise k ω₀
  set μ := P.map (samples 0)
  have hnfd : ¬ FiniteDimensional ℝ V := fun hfd ↦ by
    have := hfd
    exact not_lt.mpr
      (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).aleph0_le_rank
      (Module.rank_lt_aleph0 ℝ V)
  have hmeas := isWeaklyMeasurableFeature_consFeatureMap b
  have hbdd := isBoundedFeature_consFeatureMap b
  have hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ ⊤ → Measurable (samples k) := fun k _ ↦
    measurable_consSamples b u measurable_consIdx measurable_consNoise k
  have hs_law : ∀ k : ℕ, (k : ℕ∞) ≤ ⊤ → HasLaw (samples k) μ P := fun k _ ↦
    hasLaw_consSamples b u measurable_consIdx (hasLaw_consIdx ρ 1) measurable_consNoise
      (fun j ↦ (hasLaw_consNoise ρ 1 j).map_eq.trans (hasLaw_consNoise ρ 1 0).map_eq.symm)
      (indepFun_consIdx_consNoise ρ 1) k
  have hs_indep : iIndepFun (fun k : {k : ℕ // (k : ℕ∞) ≤ ⊤} ↦ samples k.1) P :=
    iIndepFun_subtype_of_iIndepFun (iIndepFun_consSamples b u (iIndepFun_consPair ρ 1))
  have hfst : μ.fst = ρ :=
    fst_map_consSamples b u (measurable_consIdx 0) (hasLaw_consIdx ρ 1 0) (measurable_consNoise 0)
  have hμ_pos : ∀ i : ℕ, 0 < μ.fst.real {i} := fun i ↦ by
    rw [hfst]; exact geomProbMeasure_pos i
  have hy2 : Integrable (fun z : ℕ × ℝ ↦ ‖z.2‖ ^ 2) μ :=
    integrable_consSamples_snd_sq b u (measurable_consIdx 0) (measurable_consNoise 0)
      (memLp_consNoise ρ 1 0)
  have hcomp : IsCompactOperator (covOp R μ.fst hmeas hbdd) :=
    isCompactOperator_covOp_consFeatureMap b μ.fst hmeas hbdd
  have hinj : Function.Injective (covOp R μ.fst hmeas hbdd) :=
    (injective_covOp_consFeatureMap_iff b μ.fst hmeas hbdd).mpr hμ_pos
  have hu_eq : covOp R μ.fst hmeas hbdd u = meanFeatureOutput R μ :=
    covOp_consSamples_eq_meanFeatureOutput b u (measurable_consIdx 0) (hasLaw_consIdx ρ 1 0)
      (measurable_consNoise 0) (memLp_consNoise ρ 1 0) (integral_consNoise ρ 1 0)
      (indepFun_consIdx_consNoise ρ 1 0) hmeas hbdd
  have hus : (covOp R μ.fst hmeas hbdd).MemSpectralScale 1 u :=
    (memSpectralScale_consFeatureMap_iff b μ.fst hmeas hbdd hμ_pos 1 u).mpr
      (b.memHilbertScale_basis _ _ 0)
  have hnv : noiseVar R μ u = 1 := by
    simpa only [one_pow] using noiseVar_consSamples b u (measurable_consIdx 0)
      (measurable_consNoise 0) (integral_consNoise_sq ρ 1 0)
  refine ⟨hnfd, hcomp, hinj, hu_eq, hus, hnv, fun m ↦ ?_⟩
  let _ : MeasurableSpace V := borel V
  have _ : BorelSpace V := ⟨rfl⟩
  exact convergence_theorem1 hmeas hbdd one_pos hy2 hcomp hinj hu_eq one_pos le_rfl hus
    hs_meas hs_law hs_indep 0 le_top

/-- Joint non-vacuity witness for repaired Theorem 2 (`convergence_theorem2_cons`) and Theorem 3
(`lower_bound_theorem3_cons`) on infinite-dimensional `V = lp (fun _ : ℕ ↦ ℝ) 2`,
`b = HilbertBasis.stdL2Basis`, `ρ = geomProbMeasure`, unit-scale vector
`u = (ρ.real {0}) ^ (1 / 2) • b 0`, `P = consCanonicalMeasure ρ 1` (`σ = 1`,
`ν = rademacherMeasure 1`), `sBar = 0`, `s = 1`, and `A = 1 / 2`. -/
theorem theorem2_and_theorem3_nonvacuous_infinite_dim :
    let V := lp (fun _ : ℕ ↦ ℝ) 2
    let b := HilbertBasis.stdL2Basis
    let R := consFeatureMap b
    let ρ := geomProbMeasure
    let u : V := (ρ.real {0}) ^ ((1 : ℝ) / 2) • b 0
    let P := consCanonicalMeasure ρ 1
    let hmeas := isWeaklyMeasurableFeature_consFeatureMap b
    let hbdd := isBoundedFeature_consFeatureMap b
    let Pρ := covOp R ρ hmeas hbdd
    let t : ℝ := min (((1 : ℝ) + 1) / (1 + 2)) ((0 + 3) / (0 + 4))
    ¬ FiniteDimensional ℝ V ∧
      (∀ i : ℕ, 0 < ρ.real {i}) ∧
      Antitone (fun i : ℕ ↦ ρ.real {i}) ∧
      Pρ.MemSpectralScale 1 u ∧
      Pρ.spectralScaleNorm 1 u = 1 ∧
      (∀ m : ℕ,
        ∫ ω₀, (Pρ.spectralScaleNorm 0
            (onlineErr R regParam (stepParam (1 / 2) t) 0 u
              (fun k ↦ consSamples b u consIdx consNoise k ω₀) m)) ^ 2 ∂P ≤
          8 * ((m : ℝ) + 1) ^ (-min (((1 : ℝ) - 0) / (1 + 2)) (2 / (0 + 4))) *
            ((1 / 2 : ℝ) ^ ((0 : ℝ) - 1) * (Pρ.spectralScaleNorm 1 u) ^ 2 +
              (1 / 2 : ℝ) ^ ((2 : ℝ) + 0) * (1 : ℝ) ^ 2)) ∧
      (∃ c > 0, ∀ m : ℕ, 1 ≤ m →
        ∃ (ρ' : Measure ℕ) (_ : IsProbabilityMeasure ρ'),
          (∀ i : ℕ, 0 < ρ'.real {i}) ∧
          Antitone (fun i : ℕ ↦ ρ'.real {i}) ∧
          ∃ u' : V,
            (covOp R ρ' hmeas hbdd).MemSpectralScale 1 u' ∧
            (covOp R ρ' hmeas hbdd).spectralScaleNorm 1 u' = 1 ∧
            c ≤ ((m : ℝ) + 1) ^ min (((1 : ℝ) - 0) / (2 + 1)) (2 / (0 + 4)) *
              ∫ ω₀, ((covOp R ρ' hmeas hbdd).spectralScaleNorm 0
                  (onlineErr R regParam (stepParam (1 / 2) t) 0 u'
                    (fun k ↦ consSamples b u' consIdx consNoise k ω₀) m)) ^ 2
                ∂(consProductMeasure ρ' (rademacherMeasure 1))) := by
  dsimp only
  set V := lp (fun _ : ℕ ↦ ℝ) 2
  set b := HilbertBasis.stdL2Basis
  set R := consFeatureMap b
  set ρ := geomProbMeasure
  set u : V := (ρ.real {0}) ^ ((1 : ℝ) / 2) • b 0
  set P := consCanonicalMeasure ρ 1
  set hmeas := isWeaklyMeasurableFeature_consFeatureMap b
  set hbdd := isBoundedFeature_consFeatureMap b
  set Pρ := covOp R ρ hmeas hbdd
  set t : ℝ := min (((1 : ℝ) + 1) / (1 + 2)) ((0 + 3) / (0 + 4))
  have hnfd : ¬ FiniteDimensional ℝ V := fun hfd ↦ by
    have := hfd
    exact not_lt.mpr
      (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).aleph0_le_rank
      (Module.rank_lt_aleph0 ℝ V)
  have hmem : Pρ.MemSpectralScale 1 u := by
    rw [memSpectralScale_consFeatureMap_iff b ρ hmeas hbdd geomProbMeasure_pos 1 u]
    exact b.memHilbertScale_smul _ (1 / 2) _ (b.memHilbertScale_basis _ (1 / 2) 0)
  have hnorm : Pρ.spectralScaleNorm 1 u = 1 := by
    rw [spectralScaleNorm_consFeatureMap_eq b ρ hmeas hbdd geomProbMeasure_pos 1 u,
      b.hilbertScaleNorm_smul,
      b.hilbertScaleNorm_basis (inv_nonneg.mpr (geomProbMeasure_pos 0).le) (1 / 2),
      Real.inv_rpow (geomProbMeasure_pos 0).le,
      abs_of_nonneg (Real.rpow_nonneg (geomProbMeasure_pos 0).le _),
      ← Real.rpow_neg (geomProbMeasure_pos 0).le,
      ← Real.rpow_add (geomProbMeasure_pos 0), add_neg_cancel, Real.rpow_zero]
  have hν_lp : MemLp (id : ℝ → ℝ) 2 (rademacherMeasure 1) := by
    have hae : ∀ᵐ x ∂(rademacherMeasure 1), ‖(id : ℝ → ℝ) x‖ ≤ 1 := by
      rw [rademacherMeasure_def, ae_add_measure_iff]
      refine ⟨?_, ?_⟩
      · rw [Measure.ae_ennreal_smul_measure_iff (by norm_num), ae_dirac_eq, eventually_pure]
        simp
      · rw [Measure.ae_ennreal_smul_measure_iff (by norm_num), ae_dirac_eq, eventually_pure]
        simp
    exact (memLp_const (1 : ℝ)).mono' measurable_id.aestronglyMeasurable hae
  have hrad_int : ∀ (f : ℝ → ℝ), Measurable f →
      ∫ x : ℝ, f x ∂(rademacherMeasure 1) = (1 / 2) * f 1 + (1 / 2) * f (-1) :=
    fun f hf ↦ by
      have h1 : Integrable f (((2 : ℝ≥0∞)⁻¹) • Measure.dirac (1 : ℝ)) :=
        (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
      have h2 : Integrable f (((2 : ℝ≥0∞)⁻¹) • Measure.dirac (-1 : ℝ)) :=
        (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
      rw [rademacherMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
        integral_smul_measure, integral_dirac' f 1 hf.stronglyMeasurable,
        integral_dirac' f (-1) hf.stronglyMeasurable]
      simp [smul_eq_mul, one_div]
  have hν_mean : ∫ x : ℝ, x ∂(rademacherMeasure 1) = 0 :=
    (hrad_int id measurable_id).trans (by dsimp only [id_eq]; ring)
  have hν_var : ∫ x : ℝ, x ^ 2 ∂(rademacherMeasure 1) = (1 : ℝ) ^ 2 :=
    (hrad_int _ (measurable_id.pow_const 2)).trans (by dsimp only [id_eq]; ring)
  refine ⟨hnfd, geomProbMeasure_pos, antitone_geomProbMeasure, hmem, hnorm, fun m ↦ ?_, ?_⟩
  · exact convergence_theorem2_cons b geomProbMeasure_pos measurable_consIdx
      (hasLaw_consIdx ρ 1) measurable_consNoise (memLp_consNoise ρ 1)
      (integral_consNoise ρ 1) (integral_consNoise_sq ρ 1) (iIndepFun_consPair ρ 1)
      (indepFun_consIdx_consNoise ρ 1) (sBar := 0) (s := 1) (A := 1 / 2)
      (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl hmem m
  · obtain ⟨c, hc, hth3⟩ := lower_bound_theorem3_cons b (sBar := 0) (s := 1) (σ := 1)
      (A := 1 / 2) (t := t) (by norm_num) le_rfl (by norm_num) (by norm_num) one_pos
      (by norm_num) le_rfl (by dsimp [t]; norm_num) (by dsimp [t]; norm_num)
    exact ⟨c, hc, hth3 (rademacherMeasure 1) hν_lp hν_mean hν_var⟩

/-- Non-vacuity witness for Section 4.3 divergence (`tendsto_norm_sq_expectation_onlineSeq_atTop`
and `tendsto_expectation_norm_sq_onlineSeq_atTop`) on infinite-dimensional
`V = lp (fun _ : ℕ ↦ ℝ) 2`, with `y_k ≡ 1`, `ρ = geomProbMeasure`, `A = 1 / 2`, `t = 2 / 3`, and
`u₀ = 0`, where `meanFeatureOutput R μ ∉ Set.range (covOp R μ.fst ...)`. -/
theorem divergence_nonvacuous_infinite_dim :
    let V := lp (fun _ : ℕ ↦ ℝ) 2
    let b := HilbertBasis.stdL2Basis
    let R := consFeatureMap b
    let ρ := geomProbMeasure
    let P := consCanonicalMeasure ρ 1
    let samples : ℕ → (ℕ → ℕ × ℝ) → ℕ × ℝ := fun k ω₀ ↦ (consIdx k ω₀, (1 : ℝ))
    let μ := P.map (samples 0)
    let hmeas := isWeaklyMeasurableFeature_consFeatureMap b
    let hbdd := isBoundedFeature_consFeatureMap b
    ¬ FiniteDimensional ℝ V ∧
      IsCompactOperator (covOp R μ.fst hmeas hbdd) ∧
      Function.Injective (covOp R μ.fst hmeas hbdd) ∧
      meanFeatureOutput R μ ∉ Set.range (covOp R μ.fst hmeas hbdd) ∧
      Tendsto (fun m : ℕ ↦
          ‖∫ ω₀, onlineSeq R regParam (stepParam (1 / 2) (2 / 3)) (0 : V)
            (fun k ↦ samples k ω₀) m ∂P‖ ^ 2)
        atTop atTop ∧
      Tendsto (fun m : ℕ ↦
          ∫ ω₀, ‖onlineSeq R regParam (stepParam (1 / 2) (2 / 3)) (0 : V)
            (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P)
        atTop atTop := by
  dsimp only
  set V := lp (fun _ : ℕ ↦ ℝ) 2
  set b := HilbertBasis.stdL2Basis
  set R := consFeatureMap b
  set ρ := geomProbMeasure
  set P := consCanonicalMeasure ρ 1
  let samples : ℕ → (ℕ → ℕ × ℝ) → ℕ × ℝ := fun k ω₀ ↦ (consIdx k ω₀, (1 : ℝ))
  let μ := P.map (samples 0)
  have hnfd : ¬ FiniteDimensional ℝ V := fun hfd ↦ by
    have := hfd
    exact not_lt.mpr
      (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).aleph0_le_rank
      (Module.rank_lt_aleph0 ℝ V)
  have hmeas := isWeaklyMeasurableFeature_consFeatureMap b
  have hbdd := isBoundedFeature_consFeatureMap b
  have hs_meas : ∀ k : ℕ, Measurable (samples k) := fun k ↦
    (measurable_consIdx k).prodMk measurable_const
  have _ : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply (hs_meas 0) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hfst : μ.fst = ρ := by
    change (P.map (samples 0)).map Prod.fst = ρ
    rw [Measure.map_map measurable_fst (hs_meas 0)]
    have hcomp_fst : Prod.fst ∘ samples 0 = consIdx 0 := rfl
    rw [hcomp_fst, (hasLaw_consIdx ρ 1 0).map_eq]
  have hs_law : ∀ k : ℕ, HasLaw (samples k) μ P := fun k ↦ by
    refine ⟨(hs_meas k).aemeasurable, ?_⟩
    let g : ℕ → ℕ × ℝ := fun n ↦ (n, (1 : ℝ))
    have hg : Measurable g := measurable_id.prodMk measurable_const
    have hsk : samples k = g ∘ consIdx k := rfl
    have hs0 : samples 0 = g ∘ consIdx 0 := rfl
    rw [hsk, ← Measure.map_map hg (measurable_consIdx k), (hasLaw_consIdx ρ 1 k).map_eq]
    change _ = P.map (samples 0)
    rw [hs0, ← Measure.map_map hg (measurable_consIdx 0), (hasLaw_consIdx ρ 1 0).map_eq]
  have hs_indep : iIndepFun samples P := by
    let g : ℕ × ℝ → ℕ × ℝ := fun p ↦ (p.1, (1 : ℝ))
    have hg : Measurable g := measurable_fst.prodMk measurable_const
    change iIndepFun (fun k ω₀ ↦ g (consIdx k ω₀, consNoise k ω₀)) P
    exact (iIndepFun_consPair ρ 1).comp (fun _ ↦ g) (fun _ ↦ hg)
  have hy2 : Integrable (fun z : ℕ × ℝ ↦ ‖z.2‖ ^ 2) μ := by
    have hsm : StronglyMeasurable (fun z : ℕ × ℝ ↦ ‖z.2‖ ^ 2) :=
      ((continuous_norm.comp continuous_snd).pow 2).stronglyMeasurable
    rw [integrable_map_measure hsm.aestronglyMeasurable (hs_meas 0).aemeasurable]
    simp [Function.comp_def, samples]
  have hcomp : IsCompactOperator (covOp R μ.fst hmeas hbdd) :=
    isCompactOperator_covOp_consFeatureMap b μ.fst hmeas hbdd
  have hinj : Function.Injective (covOp R μ.fst hmeas hbdd) :=
    (injective_covOp_consFeatureMap_iff b μ.fst hmeas hbdd).mpr fun i ↦ by
      rw [hfst]; exact geomProbMeasure_pos i
  have hg_not_mem : meanFeatureOutput R μ ∉ Set.range (covOp R μ.fst hmeas hbdd) := by
    rintro ⟨v, hv⟩
    have hint_R : Integrable (fun z : ℕ × ℝ ↦ R z.1 z.2) μ :=
      integrable_feature_pair hmeas hbdd hy2
    have hmean_coord : ∀ i : ℕ, b.repr (meanFeatureOutput R μ) i = ρ.real {i} := fun i ↦ by
      rw [b.repr_apply_apply, meanFeatureOutput_def, ← integral_inner hint_R (b i)]
      have hsm_inn : StronglyMeasurable (fun z : ℕ × ℝ ↦ ⟪b i, R z.1 z.2⟫) :=
        stronglyMeasurable_const.inner (stronglyMeasurable_feature_uncurry hmeas)
      have hlaw_int := (hasLaw_map (P := P) (hs_meas 0).aemeasurable).integral_comp
        hsm_inn.aestronglyMeasurable
      have hpt : (fun ω₀ ↦ ⟪b i, R (samples 0 ω₀).1 (samples 0 ω₀).2⟫) =
          fun ω₀ ↦ (if consIdx 0 ω₀ = i then (1 : ℝ) else 0) := by
        funext ω₀
        simp [samples, R, consFeatureMap_apply, ← b.repr_apply_apply, b.repr_self,
          lp.single_apply, Pi.single_apply, eq_comm]
      have hρ_int :
          ∫ ω₀, (if consIdx 0 ω₀ = i then (1 : ℝ) else 0) ∂P =
            ∫ j : ℕ, (if j = i then (1 : ℝ) else 0) ∂ρ :=
        (hasLaw_consIdx ρ 1 0).integral_comp
          ((measurable_of_countable (fun j : ℕ ↦ if j = i then (1 : ℝ) else 0))
            |>.stronglyMeasurable.aestronglyMeasurable)
      have hind : (fun j : ℕ ↦ if j = i then (1 : ℝ) else 0) =
          Set.indicator {i} (fun _ ↦ (1 : ℝ)) := by
        funext j; simp [Set.indicator_apply, Set.mem_singleton_iff]
      change ∫ z : ℕ × ℝ, ⟪b i, R z.1 z.2⟫ ∂μ = ρ.real {i}
      rw [← hlaw_int]
      simp only [Function.comp_def]
      rw [hpt, hρ_int, hind, integral_indicator_const (1 : ℝ) (measurableSet_singleton i),
        smul_eq_mul, mul_one]
    have hv_coord : ∀ i : ℕ, b.repr v i = 1 := fun i ↦ by
      have hrep := congrArg (fun w ↦ b.repr w i) hv
      rw [repr_covOp_consFeatureMap b μ.fst hmeas hbdd v i, hfst, hmean_coord i] at hrep
      exact mul_left_cancel₀ (geomProbMeasure_pos i).ne' (hrep.trans (mul_one _).symm)
    have hsum : Summable fun i : ℕ ↦ ‖b.repr v i‖ ^ (2 : ℝ) :=
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (b.repr v).2
    have hsum1 : Summable fun _ : ℕ ↦ (1 : ℝ) := by
      refine hsum.congr fun i ↦ ?_
      rw [hv_coord i, norm_one, Real.one_rpow]
    have h01 : (1 : ℝ) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hsum1.tendsto_atTop_zero
    exact one_ne_zero h01
  let _ : MeasurableSpace V := borel V
  have _ : BorelSpace V := ⟨rfl⟩
  refine ⟨hnfd, hcomp, hinj, hg_not_mem, ?_, ?_⟩
  · exact tendsto_norm_sq_expectation_onlineSeq_atTop hmeas hbdd hy2 hs_meas hs_law hs_indep
      hcomp hinj (by norm_num) (by norm_num) (by norm_num) (by norm_num) (0 : V) hg_not_mem
  · exact tendsto_expectation_norm_sq_onlineSeq_atTop hmeas hbdd hy2 hs_meas hs_law hs_indep
      hcomp hinj (by norm_num) (by norm_num) (by norm_num) (by norm_num) (0 : V) hg_not_mem

end InfiniteDimWitnesses

end Papers.arxiv_2309_07779
