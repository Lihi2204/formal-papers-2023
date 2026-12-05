module

/- Source paper attribution (adapted work):
   Authors: Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala.
   Title: An Online Feedback Optimization Approach to Voltage Regulation in Inverter-Based Power
     Distribution Networks.
   Source: arXiv:2303.08164 (v1, 2023-03-14; https://arxiv.org/abs/2303.08164).
   Copyright © 2023 Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala (rights retained by the authors).
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Notice: The source work is provided without warranty (see CC BY 4.0 Section 5). These
     Lean 4 formalization modules and accompanying documentation are an AI-generated adapted
     work derived from the source preprint. This adaptation does not imply endorsement by the
     authors or licensors. -/

public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Process.Adapted
public import Papers.arxiv_2303_08164.Prop1MseErratumProcess

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Proposition 1 Unconditional Mean-Square Sensitivity Counterexample

Counterexample to Proposition 1 (`\label{prop:convergence_results}`, lines 465–478 and 537) of
Domínguez-García, Zholbaryssov, Amuda, and Ajala (`arXiv:2303.08164v1`) under unconditional
mean-square error bounds on the sensitivity estimator.

## Main declarations

- `Papers.arxiv_2303_08164.exists_prop1_unconditional_mse_counterexample`

## Source correspondence

Anchored to `ACC_2023_Extended_Voltage_control.tex` (`v1`):
Section VI (`\label{prop:convergence_results}`, lines 465–478; eq (46)),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization notes

- **Unconditional vs. conditional second-moment bound on `\widehat{S}_k - S_\varphi`**:
  Proposition 1 assumes only the unconditional mean-square bound
  `E[‖\widehat{S}_k - S_\varphi‖^2] ≤ σ_\varphi` together with
  `E[\widehat{S}_k - S_\varphi ∣ \mathcal{F}_k] = 0` and `E[‖\xi_k‖^2] ≤ σ`, while eq (46)
  treats `\delta_k = (S_\varphi - \widehat{S}_k)^\top (v^* - v_k)` as having uniformly bounded
  second-moment contribution. When the magnitude of `\widehat{S}_k - S_\varphi` scales with the
  heavy-tailed `L^2` disturbance `\xi_k` (which is `\mathcal{F}_k`-measurable through `v_k`)
  while retaining an independent Rademacher sign, both `\xi_k` and `\widehat{S}_k - S_\varphi`
  have uniformly bounded unconditional second moments, yet `\delta_k` fails to lie in `L^2` and
  `q_k` fails almost surely to converge to the unique optimal setpoint.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2303_08164

/-! ### 1. Sensitivity-Error Term `δ_k` Failure in `L^2` -/

private noncomputable def mseDelta (k : ℕ) (ω : ℕ → StepSample) : EuclideanSpace ℝ (Fin 1) :=
  ((1 : Matrix (Fin 1) (Fin 1) ℝ) - mseShat k ω)ᵀ.toEuclideanLin (0 - (mseQ k ω + mseXi k ω))

private lemma mseDelta_not_memLp_two (k : ℕ)
    (hm_delta : Measurable (mseDelta k)) :
    ¬ MemLp (mseDelta k) 2 (Measure.infinitePi (fun _ : ℕ ↦ stepMeasure)) := by
  have := isProbabilityMeasure_geomMeasure; have := isProbabilityMeasure_fairCoinMeasure
  have := isProbabilityMeasure_stepMeasure
  let μ : Measure (ℕ → StepSample) := Measure.infinitePi (fun _ ↦ stepMeasure)
  intro hmem
  have hint_sq := (memLp_two_iff_integrable_sq_norm hm_delta.aestronglyMeasurable).mp hmem
  let A : ℕ → Set (ℕ → StepSample) := fun j ↦ {ω | (ω k).1 = j ∧ (ω k).2.1 = true}
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j ↦ by
    rw [show A j = (fun ω ↦ ω k) ⁻¹' ({j} ×ˢ ({true} ×ˢ Set.univ)) by ext ω; simp [A]]
    exact (measurable_pi_apply k) ((measurableSet_singleton j).prod
      ((measurableSet_singleton true).prod MeasurableSet.univ))
  have hA_prob : ∀ j, μ (A j) = (1 / 2 : ℝ≥0∞) ^ (j + 2) := fun j ↦ by
    rw [show A j = (fun ω ↦ ω k) ⁻¹' ({j} ×ˢ ({true} ×ˢ Set.univ)) by ext ω; simp [A],
      ← Measure.map_apply (measurable_pi_apply k)
        ((measurableSet_singleton j).prod ((measurableSet_singleton true).prod .univ)),
      Measure.infinitePi_map_eval (fun _ ↦ stepMeasure) k, stepMeasure_def, Measure.prod_prod,
      Measure.prod_prod, geomMeasure_singleton, fairCoinMeasure_singleton, measure_univ, mul_one]
    ring
  have hA_lb : ∀ j ≥ 10, (1 / 36 : ℝ) ≤ ∫ ω in A j, ‖mseDelta k ω‖ ^ 2 ∂μ := fun j hj ↦ by
    have h6 : (6 : ℝ) ≤ (6 / 5 : ℝ) ^ j :=
      (by norm_num : (6 : ℝ) ≤ (6 / 5 : ℝ) ^ 10).trans (pow_le_pow_right₀ (by norm_num) hj)
    have hpt : ∀ ω ∈ A j, (1 / 9 : ℝ) * (1296 / 625 : ℝ) ^ j ≤ ‖mseDelta k ω‖ ^ 2 := by
      intro ω ⟨hω1, hω2⟩
      have hval : mseDelta k ω 0 = ((if (ω k).2.2 then (1 : ℝ) else -1) *
          (6 / 5 : ℝ) ^ j) * (mseQ k ω 0 + (6 / 5 : ℝ) ^ j) := by
        cases hc : (ω k).2.2 <;> simp [mseDelta, hω1, hω2, hc, Matrix.toEuclideanLin] <;> ring
      have h36 : ((6 / 5 : ℝ) ^ j) ^ 2 = (36 / 25 : ℝ) ^ j := by
        rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
      have hsq : ‖mseDelta k ω‖ ^ 2 = (36 / 25 : ℝ) ^ j * (mseQ k ω 0 + (6 / 5 : ℝ) ^ j) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp only [Finset.univ_unique, Fin.default_eq_zero,
          Fin.isValue, Finset.sum_singleton, hval, mul_pow, h36]; cases (ω k).2.2 <;> norm_num
      have h1 : ((1 / 3 : ℝ) * (6 / 5 : ℝ) ^ j) ^ 2 ≤ (mseQ k ω 0 + (6 / 5 : ℝ) ^ j) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [(mseQ_bounds k ω).1, h6]) 2
      have hsq_lb : (1 / 9 : ℝ) * (36 / 25 : ℝ) ^ j ≤ (mseQ k ω 0 + (6 / 5 : ℝ) ^ j) ^ 2 := by
        linarith [show ((1 / 3 : ℝ) * (6 / 5 : ℝ) ^ j) ^ 2 = (1 / 9 : ℝ) * (36 / 25 : ℝ) ^ j by
          rw [mul_pow, h36]; norm_num]
      have hmul :=
        mul_le_mul_of_nonneg_left hsq_lb (pow_nonneg (by norm_num : (0 : ℝ) ≤ 36 / 25) j)
      have h1296 : (36 / 25 : ℝ) ^ j * (36 / 25 : ℝ) ^ j = (1296 / 625 : ℝ) ^ j := by
        rw [← mul_pow]; norm_num
      linarith [hsq, show (36 / 25 : ℝ) ^ j * ((1 / 9 : ℝ) * (36 / 25 : ℝ) ^ j) =
        (1 / 9 : ℝ) * (1296 / 625 : ℝ) ^ j by
          rw [← mul_assoc, mul_comm _ (1 / 9 : ℝ), mul_assoc, h1296]]
    have hset := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ (A j)))
      hint_sq.integrableOn (hA_meas j) hpt
    have hconst : ∫ _ω in A j, (1 / 9 : ℝ) * (1296 / 625 : ℝ) ^ j ∂μ =
        (1 / 36 : ℝ) * (648 / 625 : ℝ) ^ j := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hA_prob j, ENNReal.toReal_pow,
        ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, pow_add,
        show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
      have h648 : (1 / 2 : ℝ) ^ j * (1296 / 625 : ℝ) ^ j = (648 / 625 : ℝ) ^ j := by
        rw [← mul_pow]; norm_num
      linarith [show (1 / 2 : ℝ) ^ j * (1 / 4 : ℝ) * ((1 / 9 : ℝ) * (1296 / 625 : ℝ) ^ j) =
        (1 / 36 : ℝ) * ((1 / 2 : ℝ) ^ j * (1296 / 625 : ℝ) ^ j) by ring]
    linarith [hset, hconst, show (1 : ℝ) ≤ (648 / 625 : ℝ) ^ j from one_le_pow₀ (by norm_num)]
  obtain ⟨N, hN⟩ := exists_nat_gt (36 * ∫ ω, ‖mseDelta k ω‖ ^ 2 ∂μ)
  have hsum_lb : (N : ℝ) / 36 ≤
      ∑ t ∈ Finset.range N, ∫ ω in A (10 + t), ‖mseDelta k ω‖ ^ 2 ∂μ := by
    calc (N : ℝ) / 36 = ∑ _t ∈ Finset.range N, (1 / 36 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ t ∈ Finset.range N, ∫ ω in A (10 + t), ‖mseDelta k ω‖ ^ 2 ∂μ :=
          Finset.sum_le_sum fun t _ ↦ hA_lb (10 + t) (by omega)
  have hsum_eq : ∑ t ∈ Finset.range N, ∫ ω in A (10 + t), ‖mseDelta k ω‖ ^ 2 ∂μ =
      ∫ ω in ⋃ t ∈ Finset.range N, A (10 + t), ‖mseDelta k ω‖ ^ 2 ∂μ := by
    refine (integral_biUnion_finset (Finset.range N) (fun t _ ↦ hA_meas (10 + t)) ?_
      (fun t _ ↦ hint_sq.integrableOn)).symm
    intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]
    intro ω ha hb; exact hab (by linarith [ha.1.symm.trans hb.1])
  linarith [setIntegral_le_integral hint_sq (s := ⋃ t ∈ Finset.range N, A (10 + t))
    (ae_of_all _ fun _ ↦ sq_nonneg _)]

private lemma mseDelta_props (k : ℕ) :
    let μ : Measure (ℕ → StepSample) := Measure.infinitePi (fun _ ↦ stepMeasure)
    Integrable (mseDelta k) μ ∧ μ[mseDelta k | postMeasFiltration k] =ᵐ[μ] 0 ∧
      ¬ MemLp (mseDelta k) 2 μ := by
  have := isProbabilityMeasure_geomMeasure; have := isProbabilityMeasure_fairCoinMeasure
  have := isProbabilityMeasure_stepMeasure; intro μ
  have hq_meas : Measurable[postMeasFiltration k] (mseQ k) :=
    ((stronglyAdapted_mseQ k).mono le_sup_left).measurable
  have hxi_meas : Measurable[postMeasFiltration k] (mseXi k) :=
    (measurable_of_countable (fun p : ℕ × Bool ↦
      !₂[(if p.2 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ p.1])).comp
      (measurable_iff_comap_le.mpr le_sup_right)
  have hm_delta : Measurable (mseDelta k) := by
    have hshat_pi : Measurable (fun ω : ℕ → StepSample ↦
        (if (ω k).2.2 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ (ω k).1) :=
      (measurable_of_countable
        (fun p : StepSample ↦ (if p.2.2 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ p.1)).comp
        (measurable_pi_apply k)
    have hq0 := ((PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0 :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous.measurable).comp
      (hq_meas.mono (postMeasFiltration.le k) le_rfl)
    have hxi0 := ((PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0 :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous.measurable).comp
      (hxi_meas.mono (postMeasFiltration.le k) le_rfl)
    have heq : mseDelta k = fun ω ↦ (((if (ω k).2.2 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ (ω k).1) *
        (mseQ k ω 0 + mseXi k ω 0)) • (!₂[1] : EuclideanSpace ℝ (Fin 1)) := by
      ext ω i; fin_cases i
      cases hc : (ω k).2.2 <;> cases hb : (ω k).2.1 <;>
        simp [mseDelta, hc, hb, Matrix.toEuclideanLin] <;> ring
    rw [heq]; exact (hshat_pi.mul (hq0.add hxi0)).smul_const (!₂[1] : EuclideanSpace ℝ (Fin 1))
  have hint_delta : Integrable (mseDelta k) μ := by
    have hbound_int : Integrable (fun ω : ℕ → StepSample ↦
        4 * (6 / 5 : ℝ) ^ (ω k).1 + (36 / 25 : ℝ) ^ (ω k).1) μ :=
      ((integrable_comp_fst_pow (by norm_num) (by norm_num) k).const_mul 4).add
        (integrable_comp_fst_pow (by norm_num) (by norm_num) k)
    refine hbound_int.mono' hm_delta.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hval : mseDelta k ω 0 = ((if (ω k).2.2 then (1 : ℝ) else -1) *
        (6 / 5 : ℝ) ^ (ω k).1) * (mseQ k ω 0 + mseXi k ω 0) := by
      cases hc : (ω k).2.2 <;> cases hb : (ω k).2.1 <;>
        simp [mseDelta, hc, hb, Matrix.toEuclideanLin] <;> ring
    have hnorm : ‖mseDelta k ω‖ = (6 / 5 : ℝ) ^ (ω k).1 * |mseQ k ω 0 + mseXi k ω 0| := by
      refine (sq_eq_sq₀ (norm_nonneg _)
        (mul_nonneg (pow_nonneg (by norm_num) _) (abs_nonneg _))).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, hval,
        mul_pow, sq_abs]; cases (ω k).2.2 <;> norm_num
    have hq_abs : |mseQ k ω 0| ≤ 4 := abs_le.mpr ⟨(mseQ_bounds k ω).1.le, (mseQ_bounds k ω).2.le⟩
    have hxi_abs : |mseXi k ω 0| = (6 / 5 : ℝ) ^ (ω k).1 := by
      have heq : ‖mseXi k ω‖ = |mseXi k ω 0| := (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
        (by rw [EuclideanSpace.real_norm_sq_eq]; simp [sq_abs])
      rw [← heq, mseXi_apply, mseXiFun_norm]
    have htri : |mseQ k ω 0 + mseXi k ω 0| ≤ 4 + (6 / 5 : ℝ) ^ (ω k).1 :=
      (abs_add_le _ _).trans (by linarith [hq_abs, hxi_abs])
    have hmul := mul_le_mul_of_nonneg_left htri (pow_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5) (ω k).1)
    have hpow : (6 / 5 : ℝ) ^ (ω k).1 * (6 / 5 : ℝ) ^ (ω k).1 = (36 / 25 : ℝ) ^ (ω k).1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hnorm]
    linarith [show (6 / 5 : ℝ) ^ (ω k).1 * (4 + (6 / 5 : ℝ) ^ (ω k).1) =
      4 * (6 / 5 : ℝ) ^ (ω k).1 + (36 / 25 : ℝ) ^ (ω k).1 by rw [mul_add, mul_comm _ 4, hpow]]
  have hcond : μ[mseDelta k | postMeasFiltration k] =ᵐ[μ] 0 := by
    let f : (ℕ → StepSample) → ℝ := fun ω ↦ (6 / 5 : ℝ) ^ (ω k).1 * (mseQ k ω 0 + mseXi k ω 0)
    have hfg : mseDelta k = f • fun ω ↦ (if (ω k).2.2 then (1 : ℝ) else -1) • !₂[1] := by
      ext ω i; fin_cases i
      cases hc : (ω k).2.2 <;> cases hb : (ω k).2.1 <;>
        simp [mseDelta, f, hc, hb, Matrix.toEuclideanLin] <;> ring
    have hf_m : StronglyMeasurable[postMeasFiltration k] f := by
      have hpow := (measurable_of_countable (fun p : ℕ × Bool ↦ (6 / 5 : ℝ) ^ p.1)).comp
        (measurable_iff_comap_le.mpr (le_sup_right : _ ≤ postMeasFiltration k))
      have hq0 := ((PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0 :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous.measurable).comp hq_meas
      have hxi0 := ((PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0 :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous.measurable).comp hxi_meas
      exact (hpow.mul (hq0.add hxi0)).stronglyMeasurable
    rw [hfg]
    exact condExp_scale_smul_rad_ae_eq_zero (!₂[1]) hf_m (hfg ▸ hint_delta)
  exact ⟨hint_delta, hcond, mseDelta_not_memLp_two k hm_delta⟩

/-! ### 2. Non-Convergence and Main Counterexample -/

private lemma mseQ_jump_on_event {k : ℕ} {ω : ℕ → StepSample} (hk : 3 ≤ k)
    (h1 : (ω k).1 = Nat.log 2 (k + 1)) (h2 : (ω k).2.1 = true) (h3 : (ω k).2.2 = false)
    (hq : |mseQ k ω 0| < 1 / 16) :
    (1 / 6 : ℝ) ≤ mseQ (k + 1) ω 0 := by
  let r : ℕ := Nat.log 2 (k + 1)
  have hr : 2 ≤ r := Nat.le_log_of_pow_le (by norm_num) (by omega)
  let q : ℝ := mseQ k ω 0
  let a : ℝ := (5 / 6 : ℝ) ^ r
  have ha_pos : 0 < a := pow_pos (by norm_num) r
  have ha_le : a ≤ 25 / 36 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr).trans_eq (by norm_num)
  have hpow1 : a * (6 / 5 : ℝ) ^ r = 1 := by dsimp only [a]; rw [← mul_pow]; norm_num
  have hstep_alg : mseGamma (k + 1) * (1 - (6 / 5 : ℝ) ^ r) * -(q + (6 / 5 : ℝ) ^ r) =
      (1 - a) * (1 + a * q) := by
    have hpow2 : mseGamma (k + 1) = a ^ 2 := by
      simp only [mseGamma_succ, r, a]
      rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
    rw [hpow2]
    calc a ^ 2 * (1 - (6 / 5 : ℝ) ^ r) * -(q + (6 / 5 : ℝ) ^ r)
        = (a * (a * (6 / 5 : ℝ) ^ r) - a ^ 2) * q +
            (a * (a * (6 / 5 : ℝ) ^ r) - a ^ 2) * (6 / 5 : ℝ) ^ r := by ring
      _ = (a * 1 - a ^ 2) * q + (a * 1 - a ^ 2) * (6 / 5 : ℝ) ^ r := by rw [hpow1]
      _ = (1 - a) * (a * q) + (1 - a) * (a * (6 / 5 : ℝ) ^ r) := by ring
      _ = (1 - a) * (1 + a * q) := by rw [hpow1]; ring
  have hq_b := abs_lt.mp hq
  have haq_lo : -1 / 16 ≤ a * q := by nlinarith
  have haq_hi : a * q ≤ 1 / 16 := by nlinarith
  have hraw_lo : 1 / 6 ≤ q + (1 - a) * (1 + a * q) := by nlinarith
  have hraw_hi : q + (1 - a) * (1 + a * q) ≤ 9 / 8 := by nlinarith
  have hlo_box : -4 + (1 / 8 : ℝ) * |-4 - q| ≤ q + (1 - a) * (1 + a * q) := by
    rw [abs_of_nonpos (by linarith)]; linarith
  have hhi_box : q + (1 - a) * (1 + a * q) ≤ 4 - (1 / 8 : ℝ) * |4 - q| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have heval : mseQ (k + 1) ω 0 = max (min (q + (1 - a) * (1 + a * q))
      (4 - (1 / 8 : ℝ) * |4 - q|)) (-4 + (1 / 8 : ℝ) * |-4 - q|) := by
    rw [mseQ_succ, onlineFeedbackNext_true, modifiedStepTilde_eq_sub]
    simp only [zero_smul, add_zero, boxClamp_apply, linearVoltageMap_apply, mseShat_apply,
      mseShatFun_apply, mseXi_apply, mseXiFun_apply, mseEtaLo_apply, mseEtaHi_apply, h1, h2, h3,
      Bool.false_eq_true, ↓reduceIte, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.one_mulVec, Matrix.mulVec, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, Matrix.cons_val_zero, Fin.isValue, zero_sub,
      PiLp.neg_apply, WithLp.toLp_ofLp]
    rw [← hstep_alg]; congr 2; congr 1; dsimp only [r, q]; ring
  rwa [heval, min_eq_left hhi_box, max_eq_left hlo_box]

private lemma mseQ_ae_not_tendsto_zero :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ stepMeasure)),
      ¬ Tendsto (fun k ↦ mseQ k ω) atTop (𝓝 0) := by
  have := isProbabilityMeasure_geomMeasure; have := isProbabilityMeasure_fairCoinMeasure
  have := isProbabilityMeasure_stepMeasure
  let μ : Measure (ℕ → StepSample) := Measure.infinitePi (fun _ ↦ stepMeasure)
  let E : ℕ → Set (ℕ → StepSample) :=
    fun k ↦ {ω | (ω k).1 = Nat.log 2 (k + 1) ∧ (ω k).2.1 = true ∧ (ω k).2.2 = false}
  let sE : ℕ → Set StepSample := fun k ↦ {Nat.log 2 (k + 1)} ×ˢ ({true} ×ˢ {false})
  have hsE_meas : ∀ k, MeasurableSet (sE k) := fun _ ↦
    (measurableSet_singleton _).prod ((measurableSet_singleton _).prod (measurableSet_singleton _))
  have hE_pre : ∀ k, E k = (fun ω ↦ ω k) ⁻¹' sE k := fun k ↦ by ext ω; simp [E, sE, Prod.ext_iff]
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦ hE_pre k ▸ (measurable_pi_apply k) (hsE_meas k)
  have hE_indep : iIndepSet E μ := by
    have hind := iIndepFun_infinitePi (ι := ℕ) (P := fun _ ↦ stepMeasure)
      (X := fun _ p ↦ p) (fun _ ↦ measurable_id)
    rw [iIndepSet_iff_meas_biInter hE_meas]
    exact fun S ↦ hind.meas_biInter (S := S) (s := E) fun k _ ↦
      ⟨sE k, hsE_meas k, (hE_pre k).symm⟩
  have hE_prob : ∀ k, μ (E k) = (1 / 2 : ℝ≥0∞) ^ (Nat.log 2 (k + 1) + 3) := fun k ↦ by
    rw [hE_pre k, ← Measure.map_apply (measurable_pi_apply k) (hsE_meas k),
      Measure.infinitePi_map_eval (fun _ ↦ stepMeasure) k, stepMeasure_def, Measure.prod_prod,
      Measure.prod_prod, geomMeasure_singleton, fairCoinMeasure_singleton,
      fairCoinMeasure_singleton]; ring
  have hE_tsum : ∑' k, μ (E k) = ⊤ := by
    have hblock : ∀ M : ℕ, (M : ℝ≥0∞) ≤ ∑' k, μ (E k) := fun M ↦ by
      have hsum : ∑ k ∈ Finset.range (2 ^ (8 * M) - 1), μ (E k) = (M : ℝ≥0∞) := by
        simp_rw [hE_prob]
        let fE : ℕ → ℝ≥0∞ := fun r ↦ (1 / 2 : ℝ≥0∞) ^ (r + 3)
        change ∑ k ∈ Finset.range (2 ^ (8 * M) - 1), fE (Nat.log 2 (k + 1)) = (M : ℝ≥0∞)
        rw [sum_range_dyadic_log]
        have hterm : ∀ r : ℕ, 2 ^ r • fE r = (1 / 8 : ℝ≥0∞) := fun r ↦ by
          dsimp only [fE]
          rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, ← mul_assoc, ← mul_pow,
            show (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 by
              rw [one_div]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
            one_pow, one_mul, one_div, one_div, ← ENNReal.inv_pow]; norm_num
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
          mul_comm (8 : ℝ≥0∞) (M : ℝ≥0∞), mul_assoc,
          show (8 : ℝ≥0∞) * (1 / 8 : ℝ≥0∞) = 1 by
            rw [one_div]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
      exact hsum ▸ sum_le_tsum (Finset.range (2 ^ (8 * M) - 1))
    by_contra hne
    obtain ⟨M, hM⟩ := exists_nat_gt (∑' k, μ (E k)).toReal
    linarith [show (M : ℝ) ≤ (∑' k, μ (E k)).toReal by
      simpa using ENNReal.toReal_mono hne (hblock M)]
  have hlimsup : μ (limsup E atTop) = 1 := measure_limsup_eq_one hE_meas hE_indep hE_tsum
  have hlim_meas : MeasurableSet (limsup E atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦
      hE_meas _
  have hae : (limsup E atTop : Set (ℕ → StepSample)) =ᵐ[μ] Set.univ := by
    rw [ae_eq_univ, measure_compl hlim_meas (measure_ne_top _ _), hlimsup, measure_univ]
    exact tsub_self 1
  filter_upwards [hae] with ω hω hlim
  have hmem : ω ∈ limsup E atTop := by rw [hω]; trivial
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hmem
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    exists_prop] at hmem
  obtain ⟨N, hN⟩ := ((by simpa using hlim.norm :
    Tendsto (fun k ↦ ‖mseQ k ω‖) atTop (𝓝 0)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))).exists_forall_of_atTop
  obtain ⟨k, hkN, hk_E⟩ := (Filter.frequently_atTop.mpr hmem).forall_exists_of_atTop (max N 3)
  have hqk_lt : |mseQ k ω 0| < 1 / 16 :=
    (PiLp.norm_apply_le (mseQ k ω) 0).trans_lt (hN k (le_trans (le_max_left _ _) hkN))
  have hqk1_lt : |mseQ (k + 1) ω 0| < 1 / 16 :=
    (PiLp.norm_apply_le (mseQ (k + 1) ω) 0).trans_lt
      (hN (k + 1) (le_trans (le_max_left _ _) (hkN.trans (Nat.le_succ k))))
  linarith [mseQ_jump_on_event (le_trans (le_max_right _ _) hkN) hk_E.1 hk_E.2.1 hk_E.2.2 hqk_lt,
    (abs_lt.mp hqk1_lt).2]

/-- **Proposition 1 unconditional mean-square sensitivity counterexample**: on a linear 1-bus,
1-DER network (`Sφ = 1`, `Sw = 1`, `w₀ = 0`, `q₀ = 0`, `vStar = !₂[1]`, `μc = !₂[1]`, `η_k = 0`)
with constant box `[!₂[-4], !₂[4]]`, strictly positive Modification M2 shrunk-box perturbations in
`(0, a₂ |Δq|)` (`a₂ = 1 / 4`, `c = 0`, `pe = true`), dyadic Robbins–Monro step sizes
`γ (k + 1) = (25 / 36) ^ Nat.log 2 (k + 1)`, i.i.d. zero-mean `L^2` disturbances `ξ_k` with
`∫ ω, ‖ξ_k ω‖ ^ 2 ∂μ ≤ 2`, and sensitivity estimates `Shat_k` satisfying
`μ[Shat_k | ℱ_k] = Sφ` and unconditional mean-square bound `∫ ω, ‖Shat_k ω - Sφ‖ ^ 2 ∂μ ≤ 2`
(where `ℱ_k` makes all `(v_l, q_l)` for `l ≤ k` measurable), the error term
`δ_k = (Sφ - Shat_k)ᵀ (vStar - v_k)` is integrable with conditional mean `0` yet fails to lie in
`L^2`, and the trajectory `q_k` fails almost surely to converge to the unique optimal setpoint. -/
theorem exists_prop1_unconditional_mse_counterexample :
    ∃ (h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (Sφ Sw : Matrix (Fin 1) (Fin 1) ℝ)
      (w₀ q₀ vStar μc l u : EuclideanSpace ℝ (Fin 1)) (a₂ : ℝ) (γ : ℕ → ℝ)
      (μ : Measure (ℕ → ℕ × Bool × Bool)) (ℱ 𝒢 : Filtration ℕ MeasurableSpace.pi)
      (ξ q v ηLo ηHi : ℕ → (ℕ → ℕ × Bool × Bool) → EuclideanSpace ℝ (Fin 1))
      (Shat : ℕ → (ℕ → ℕ × Bool × Bool) → Matrix (Fin 1) (Fin 1) ℝ),
      ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ h p.1 p.2) ∧
      exogenousModel h w₀ q₀ 0 = vStar ∧
      HasFDerivAt (fun q' ↦ h q' w₀) Sφ.toEuclideanLin.toContinuousLinearMap q₀ ∧
      HasFDerivAt (fun w' ↦ h q₀ w') Sw.toEuclideanLin.toContinuousLinearMap w₀ ∧
      μc = vStar - Sφ.toEuclideanLin q₀ ∧ (∀ i, 0 < vStar i) ∧
      0 < a₂ ∧ a₂ < 1 ∧ (∀ i, l i ≤ u i) ∧
      IsProbabilityMeasure μ ∧ (∀ k, 0 < γ (k + 1)) ∧ IsRobbinsMonroStepSize (fun k ↦ γ (k + 1)) ∧
      iIndepFun ξ μ ∧ (∀ k, Measure.map (ξ k) μ = Measure.map (ξ 0) μ) ∧
      (∀ k, 𝒢 k ≤ ℱ k) ∧
      q 0 = (fun _ ↦ q₀) ∧ StronglyAdapted 𝒢 q ∧ StronglyAdapted ℱ q ∧ StronglyAdapted ℱ v ∧
      (∀ k ω, q k ω ∈ reactivePowerBox l u) ∧
      (∀ k ω, v k ω = exogenousModel h w₀ (q k ω) (ξ k ω)) ∧
      (∀ k ω, v k ω = linearVoltageMap Sφ Sw μc (q k ω) (ξ k ω)) ∧
      (∀ k ω i, 0 < ηLo (k + 1) ω i ∧ ηLo (k + 1) ω i < a₂ * |l i - q k ω i|) ∧
      (∀ k ω i, 0 < ηHi (k + 1) ω i ∧ ηHi (k + 1) ω i < a₂ * |u i - q k ω i|) ∧
      (∀ k ω, q (k + 1) ω =
        onlineFeedbackNext true (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
          (ηLo (k + 1) ω) (ηHi (k + 1) ω) 0 0) ∧
      (∀ k, MemLp (ξ k) 2 μ ∧ ∫ ω, ξ k ω ∂μ = 0 ∧
        μ[ξ k | 𝒢 k] =ᵐ[μ] 0 ∧ ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ ≤ 2) ∧
      (∀ k, MemLp (fun ω ↦ Shat k ω - Sφ) 2 μ ∧
        μ[Shat k | ℱ k] =ᵐ[μ] (fun _ ↦ Sφ) ∧ ∫ ω, ‖Shat k ω - Sφ‖ ^ 2 ∂μ ≤ 2) ∧
      (∀ k, Integrable (fun ω ↦ (Sφ - Shat k ω)ᵀ.toEuclideanLin (vStar - v k ω)) μ ∧
        μ[fun ω ↦ (Sφ - Shat k ω)ᵀ.toEuclideanLin (vStar - v k ω) | ℱ k] =ᵐ[μ] 0 ∧
        ¬ MemLp (fun ω ↦ (Sφ - Shat k ω)ᵀ.toEuclideanLin (vStar - v k ω)) 2 μ) ∧
      optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u = {0} ∧
      optimalSetpointSet (voltageRegObj μ vStar (exogenousModel h w₀) (ξ 0)) l u = {0} ∧
      (∀ᵐ ω ∂μ, ¬ ∃ qStar ∈ optimalSetpointSet
        (voltageRegObj μ vStar (exogenousModel h w₀) (ξ 0)) l u,
        Tendsto (fun k ↦ q k ω) atTop (𝓝 qStar)) := by
  let Sφ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Sw : Matrix (Fin 1) (Fin 1) ℝ := 1
  let w₀ : EuclideanSpace ℝ (Fin 1) := 0
  let q₀ : EuclideanSpace ℝ (Fin 1) := 0
  let vStar : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let μc : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun q w ↦ (!₂[1] : EuclideanSpace ℝ (Fin 1)) + q + w
  let l : EuclideanSpace ℝ (Fin 1) := !₂[-4]
  let u : EuclideanSpace ℝ (Fin 1) := !₂[4]
  let μ : Measure (ℕ → StepSample) := Measure.infinitePi (fun _ ↦ stepMeasure)
  let 𝒢 : Filtration ℕ MeasurableSpace.pi := preFiltration StepSample
  let ℱ : Filtration ℕ MeasurableSpace.pi := postMeasFiltration
  let v : ℕ → (ℕ → StepSample) → EuclideanSpace ℝ (Fin 1) :=
    fun k ω ↦ linearVoltageMap Sφ Sw μc (mseQ k ω) (mseXi k ω)
  let ηLo : ℕ → (ℕ → StepSample) → EuclideanSpace ℝ (Fin 1) :=
    fun k ω ↦ if k = 0 then 0 else mseEtaLo (mseQ (k - 1) ω)
  let ηHi : ℕ → (ℕ → StepSample) → EuclideanSpace ℝ (Fin 1) :=
    fun k ω ↦ if k = 0 then 0 else mseEtaHi (mseQ (k - 1) ω)
  have := isProbabilityMeasure_geomMeasure; have := isProbabilityMeasure_fairCoinMeasure
  have := isProbabilityMeasure_stepMeasure
  have hSφ_lin : Sφ.toEuclideanLin = LinearMap.id := by
    ext x i; fin_cases i; simp [Sφ, Matrix.toEuclideanLin]
  have hSw_lin : Sw.toEuclideanLin = LinearMap.id := by
    ext x i; fin_cases i; simp [Sw, Matrix.toEuclideanLin]
  have hexo_eq : ∀ q ξ, exogenousModel h w₀ q ξ = linearVoltageMap Sφ Sw μc q ξ := fun q ξ ↦ by
    simp only [exogenousModel_apply, linearVoltageMap_apply, h, w₀, μc, hSφ_lin, hSw_lin,
      LinearMap.id_coe, id_eq, zero_add]
    abel
  have hv_adp_F : StronglyAdapted ℱ v := fun k ↦ by
    have hqF : StronglyMeasurable[ℱ k] (mseQ k) := (stronglyAdapted_mseQ k).mono le_sup_left
    have hxiF : StronglyMeasurable[ℱ k] (mseXi k) :=
      ((measurable_of_countable (fun p : ℕ × Bool ↦
        !₂[(if p.2 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ p.1])).comp
        (measurable_iff_comap_le.mpr (le_sup_right : _ ≤ ℱ k))).stronglyMeasurable
    rw [show v k = fun ω ↦ mseQ k ω + mseXi k ω + !₂[1] by
      ext ω i; fin_cases i; simp [v, linearVoltageMap_apply, μc, hSφ_lin, hSw_lin]]
    exact (hqF.add hxiF).add stronglyMeasurable_const
  have hobj_eq : ∀ x, voltageRegMeanObj Sφ μc vStar x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := fun x ↦ by
    simp only [voltageRegMeanObj_apply, hSφ_lin, LinearMap.id_coe, id_eq, μc, vStar]
    rw [show (!₂[1] : EuclideanSpace ℝ (Fin 1)) - (x + !₂[1]) = -x by abel, norm_neg]
  have hopt_mean : optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u = {0} := by
    ext x; simp only [mem_optimalSetpointSet_iff, Set.mem_singleton_iff, hobj_eq]
    constructor
    · rintro ⟨_, hmin⟩
      have hle := hmin 0 (by rw [mem_reactivePowerBox_iff]; intro i; fin_cases i; norm_num [l, u])
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero] at hle
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖x‖]))
    · rintro rfl
      refine ⟨by rw [mem_reactivePowerBox_iff]; intro i; fin_cases i; norm_num [l, u], fun φ _ ↦ ?_⟩
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
  have hxi0 := mseXi_props 0
  have hopt_sto : optimalSetpointSet
      (voltageRegObj μ vStar (exogenousModel h w₀) (mseXi 0)) l u = {0} := by
    rw [show exogenousModel h w₀ = linearVoltageMap Sφ Sw μc from
        funext fun q ↦ funext fun ξ ↦ hexo_eq q ξ,
      optimalSetpointSet_voltageRegObj_linear Sw hxi0.1 hxi0.2.1 l u, hopt_mean]
  have hnot_conv : ∀ᵐ ω ∂μ, ¬ ∃ qStar ∈ optimalSetpointSet
      (voltageRegObj μ vStar (exogenousModel h w₀) (mseXi 0)) l u,
      Tendsto (fun k ↦ mseQ k ω) atTop (𝓝 qStar) := by
    filter_upwards [mseQ_ae_not_tendsto_zero] with ω hω ⟨qStar, hqStar, hlim⟩
    rw [hopt_sto, Set.mem_singleton_iff] at hqStar; exact hω (hqStar ▸ hlim)
  have hid_clm : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, M.toEuclideanLin = LinearMap.id →
      M.toEuclideanLin.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := fun M hM ↦ by
    ext x i; fin_cases i; simp [hM]
  refine ⟨h, Sφ, Sw, w₀, q₀, vStar, μc, l, u, (1 / 4 : ℝ), mseGamma, μ, ℱ, 𝒢,
    mseXi, mseQ, v, ηLo, ηHi, mseShat,
    (contDiff_const (c := (!₂[1] : EuclideanSpace ℝ (Fin 1))).add contDiff_fst).add contDiff_snd,
    by ext i; fin_cases i; simp [exogenousModel_apply, h, w₀, q₀, vStar],
    by rw [show (fun q ↦ h q w₀) = fun q ↦ (!₂[1] : EuclideanSpace ℝ (Fin 1)) + q by
           ext q i; fin_cases i; simp [h, w₀],
         hid_clm Sφ hSφ_lin]; exact (hasFDerivAt_id _).const_add _,
    by rw [show (fun w ↦ h q₀ w) = fun w ↦ (!₂[1] : EuclideanSpace ℝ (Fin 1)) + w by
           ext w i; fin_cases i; simp [h, q₀],
         hid_clm Sw hSw_lin]; exact (hasFDerivAt_id _).const_add _,
    by simp [μc, vStar, q₀], fun i ↦ by fin_cases i; simp [vStar],
    by norm_num, by norm_num, fun i ↦ by fin_cases i; norm_num [l, u],
    inferInstance, fun k ↦ mseGamma_pos (k + 1), isRobbinsMonroStepSize_mseGamma,
    iIndepFun_infinitePi (P := fun _ ↦ stepMeasure) (X := fun _ ↦ mseXiFun)
      (fun _ ↦ measurable_of_countable _),
    fun k ↦ by
      rw [show mseXi k = mseXiFun ∘ (fun ω : ℕ → StepSample ↦ ω k) from rfl,
        show mseXi 0 = mseXiFun ∘ (fun ω : ℕ → StepSample ↦ ω 0) from rfl,
        ← Measure.map_map (measurable_of_countable mseXiFun) (measurable_pi_apply k),
        ← Measure.map_map (measurable_of_countable mseXiFun) (measurable_pi_apply 0),
        Measure.infinitePi_map_eval (fun _ ↦ stepMeasure) k,
        Measure.infinitePi_map_eval (fun _ ↦ stepMeasure) 0],
    fun _ ↦ le_sup_left, rfl, stronglyAdapted_mseQ,
    fun k ↦ (stronglyAdapted_mseQ k).mono le_sup_left, hv_adp_F,
    mseQ_mem_box, fun k ω ↦ (hexo_eq (mseQ k ω) (mseXi k ω)).symm, fun _ _ ↦ rfl,
    fun k ω i ↦ (mseEta_strict_bounds k ω).1 i, fun k ω i ↦ (mseEta_strict_bounds k ω).2 i,
    fun k ω ↦ by
      have hv_diff : vStar - v k ω =
          0 - linearVoltageMap (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
            (mseQ k ω) (mseXi k ω) := by
        ext i; fin_cases i
        simp [v, linearVoltageMap_apply, Sφ, Sw, μc, vStar, hSφ_lin]
      simp only [mseQ_succ, ηLo, ηHi, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, l, u, hv_diff],
    mseXi_props, mseShat_props,
    fun k ↦ by
      have hδ_eq : (fun ω ↦ (Sφ - mseShat k ω)ᵀ.toEuclideanLin (vStar - v k ω)) = mseDelta k := by
        ext ω i; fin_cases i
        simp [mseDelta, v, linearVoltageMap_apply, Sφ, Sw, μc, vStar, hSφ_lin]
      simpa only [hδ_eq] using mseDelta_props k,
    hopt_mean, hopt_sto, hnot_conv⟩

end Papers.arxiv_2303_08164

end
