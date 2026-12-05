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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Process.Adapted
public import Papers.arxiv_2303_08164.FeedbackController
public import Papers.arxiv_2303_08164.ProblemFormulation
public import Papers.arxiv_2303_08164.Prop1MseErratumMeasure

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic Process Dynamics and Moment Estimates for the MSE Counterexample

Defines the 1-bus closed-loop online feedback optimization process (`mseH`, `mseXi`, `mseShat`,
`mseEtaLo`, `mseEtaHi`, `mseQ`) on the product space `ℕ → StepSample` from
`Papers.arxiv_2303_08164.Prop1MseErratumMeasure` and proves its box invariance, adaptedness,
martingale-difference conditional expectations, and uniform second-moment bounds.

## Main declarations

- `Papers.arxiv_2303_08164.mseH`, `Papers.arxiv_2303_08164.mseXiFun`,
  `Papers.arxiv_2303_08164.mseXi`, `Papers.arxiv_2303_08164.mseShatFun`,
  `Papers.arxiv_2303_08164.mseShat`, `Papers.arxiv_2303_08164.mseEtaLo`,
  `Papers.arxiv_2303_08164.mseEtaHi`, `Papers.arxiv_2303_08164.mseQ`: 1-bus counterexample
  plant, heavy-tailed disturbance, unbiased heavy-tailed sensitivity estimator, Modification M2
  shrink perturbations, and closed-loop state trajectory.
- `Papers.arxiv_2303_08164.mseQ_bounds`, `Papers.arxiv_2303_08164.mseQ_mem_box`,
  `Papers.arxiv_2303_08164.mseEta_strict_bounds`,
  `Papers.arxiv_2303_08164.stronglyAdapted_mseQ`: invariant box bounds `(-4, 4)`, strict M2
  perturbation bounds, and pre-measurement adaptedness.
- `Papers.arxiv_2303_08164.mseXi_props`,
  `Papers.arxiv_2303_08164.condExp_scale_smul_rad_ae_eq_zero`,
  `Papers.arxiv_2303_08164.mseShat_props`: `L^2` integrability, conditional unbiasedness,
  and uniform variance bounds `≤ 2` for `mseXi` and `mseShat - 1`.

## Source correspondence

Supporting dynamics and moment lemmas for the unconditional mean-square sensitivity counterexample
to Proposition 1 (`\label{prop:convergence_results}`, lines 465–478; eq (46)) in
`ACC_2023_Extended_Voltage_control.tex`
(`v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2303_08164

/-! ### 1. Counterexample Plant, Disturbances, and Closed-Loop Iterates -/

/-- Linear 1-bus power-flow map `h(q, w) = q + w`. -/
@[expose] noncomputable def mseH (q w : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  q + w

/-- Definitional unfolding of `mseH`. -/
theorem mseH_def : mseH = fun q w : EuclideanSpace ℝ (Fin 1) ↦ q + w := rfl

/-- Evaluation formula for `mseH`. -/
@[simp, grind =]
theorem mseH_apply (q w : EuclideanSpace ℝ (Fin 1)) : mseH q w = q + w := rfl

/-- Heavy-tailed per-step disturbance map `(j, b₁, b₂) ↦ ± (6 / 5) ^ j`. -/
@[expose] noncomputable def mseXiFun (p : StepSample) : EuclideanSpace ℝ (Fin 1) :=
  !₂[(if p.2.1 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ p.1]

/-- Definitional unfolding of `mseXiFun`. -/
theorem mseXiFun_def :
    mseXiFun = fun p : StepSample ↦ !₂[(if p.2.1 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ p.1] :=
  rfl

/-- Evaluation formula for `mseXiFun`. -/
@[simp, grind =]
theorem mseXiFun_apply (p : StepSample) :
    mseXiFun p = !₂[(if p.2.1 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ p.1] := rfl

/-- Step-`k` heavy-tailed disturbance process `ξ_k(ω) = mseXiFun (ω k)`. -/
@[expose] noncomputable def mseXi (k : ℕ) (ω : ℕ → StepSample) : EuclideanSpace ℝ (Fin 1) :=
  mseXiFun (ω k)

/-- Definitional unfolding of `mseXi`. -/
theorem mseXi_def : mseXi = fun (k : ℕ) (ω : ℕ → StepSample) ↦ mseXiFun (ω k) := rfl

/-- Evaluation formula for `mseXi`. -/
@[simp, grind =]
theorem mseXi_apply (k : ℕ) (ω : ℕ → StepSample) : mseXi k ω = mseXiFun (ω k) := rfl

/-- Per-step sensitivity matrix sample `(1 ± (6 / 5) ^ j) • I₁`. -/
@[expose] noncomputable def mseShatFun (p : StepSample) : Matrix (Fin 1) (Fin 1) ℝ :=
  (1 + (if p.2.2 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ p.1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Definitional unfolding of `mseShatFun`. -/
theorem mseShatFun_def :
    mseShatFun = fun p : StepSample ↦
      (1 + (if p.2.2 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ p.1) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

/-- Evaluation formula for `mseShatFun`. -/
@[simp, grind =]
theorem mseShatFun_apply (p : StepSample) :
    mseShatFun p =
      (1 + (if p.2.2 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ p.1) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

/-- Step-`k` sensitivity matrix estimate `Shat_k(ω) = mseShatFun (ω k)`. -/
@[expose] noncomputable def mseShat (k : ℕ) (ω : ℕ → StepSample) : Matrix (Fin 1) (Fin 1) ℝ :=
  mseShatFun (ω k)

/-- Definitional unfolding of `mseShat`. -/
theorem mseShat_def : mseShat = fun (k : ℕ) (ω : ℕ → StepSample) ↦ mseShatFun (ω k) := rfl

/-- Evaluation formula for `mseShat`. -/
@[simp, grind =]
theorem mseShat_apply (k : ℕ) (ω : ℕ → StepSample) : mseShat k ω = mseShatFun (ω k) := rfl

/-- Lower Modification M2 box-shrink perturbation `(1 / 8) * |-4 - q 0|`. -/
@[expose] noncomputable def mseEtaLo (q : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  !₂[(1 / 8 : ℝ) * |(-4 : ℝ) - q 0|]

/-- Definitional unfolding of `mseEtaLo`. -/
theorem mseEtaLo_def :
    mseEtaLo = fun q : EuclideanSpace ℝ (Fin 1) ↦ !₂[(1 / 8 : ℝ) * |(-4 : ℝ) - q 0|] := rfl

/-- Evaluation formula for `mseEtaLo`. -/
@[simp, grind =]
theorem mseEtaLo_apply (q : EuclideanSpace ℝ (Fin 1)) :
    mseEtaLo q = !₂[(1 / 8 : ℝ) * |(-4 : ℝ) - q 0|] := rfl

/-- Upper Modification M2 box-shrink perturbation `(1 / 8) * |4 - q 0|`. -/
@[expose] noncomputable def mseEtaHi (q : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  !₂[(1 / 8 : ℝ) * |(4 : ℝ) - q 0|]

/-- Definitional unfolding of `mseEtaHi`. -/
theorem mseEtaHi_def :
    mseEtaHi = fun q : EuclideanSpace ℝ (Fin 1) ↦ !₂[(1 / 8 : ℝ) * |(4 : ℝ) - q 0|] := rfl

/-- Evaluation formula for `mseEtaHi`. -/
@[simp, grind =]
theorem mseEtaHi_apply (q : EuclideanSpace ℝ (Fin 1)) :
    mseEtaHi q = !₂[(1 / 8 : ℝ) * |(4 : ℝ) - q 0|] := rfl

/-- Closed-loop reactive-power iterate sequence `q_k(ω)` for the MSE counterexample. -/
@[expose] noncomputable def mseQ : ℕ → (ℕ → StepSample) → EuclideanSpace ℝ (Fin 1)
  | 0, _ => 0
  | k + 1, ω => onlineFeedbackNext true (mseGamma (k + 1)) 0 (mseShat k ω)
      (0 - linearVoltageMap (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
        (mseQ k ω) (mseXi k ω))
      0 (mseQ k ω) (!₂[-4]) (!₂[4]) (mseEtaLo (mseQ k ω)) (mseEtaHi (mseQ k ω)) 0 0

/-- Initial value `mseQ 0 ω = 0`. -/
@[simp]
theorem mseQ_zero (ω : ℕ → StepSample) : mseQ 0 ω = 0 := rfl

/-- Recursive update formula for `mseQ (k + 1) ω`. -/
theorem mseQ_succ (k : ℕ) (ω : ℕ → StepSample) :
    mseQ (k + 1) ω = onlineFeedbackNext true (mseGamma (k + 1)) 0 (mseShat k ω)
      (0 - linearVoltageMap (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
        (mseQ k ω) (mseXi k ω))
      0 (mseQ k ω) (!₂[-4]) (!₂[4]) (mseEtaLo (mseQ k ω)) (mseEtaHi (mseQ k ω)) 0 0 := rfl

/-! ### 2. Box Bounds, Adaptedness, and Second-Moment Properties -/

/-- The iterates `mseQ k ω 0` remain strictly inside `(-4, 4)` for all `k` and `ω`. -/
theorem mseQ_bounds (k : ℕ) (ω : ℕ → StepSample) :
    (-4 : ℝ) < mseQ k ω 0 ∧ mseQ k ω 0 < 4 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hlo : (-4 : ℝ) < -4 + (1 / 8 : ℝ) * |(-4 : ℝ) - mseQ k ω 0| := by
      rw [abs_of_nonpos (by linarith [ih.1])]; linarith [ih.1]
    have hhi : 4 - (1 / 8 : ℝ) * |(4 : ℝ) - mseQ k ω 0| < 4 := by
      rw [abs_of_nonneg (by linarith [ih.2])]; linarith [ih.2]
    have horder : -4 + (1 / 8 : ℝ) * |(-4 : ℝ) - mseQ k ω 0| ≤
        4 - (1 / 8 : ℝ) * |(4 : ℝ) - mseQ k ω 0| := by
      rw [abs_of_nonpos (by linarith [ih.1]), abs_of_nonneg (by linarith [ih.2])]
      linarith [ih.1, ih.2]
    rw [mseQ_succ, onlineFeedbackNext_true, modifiedStepTilde_eq_sub]
    simp only [zero_smul, add_zero, boxClamp_apply, PiLp.add_apply, PiLp.sub_apply,
      mseEtaLo_apply, mseEtaHi_apply, Matrix.cons_val_zero]
    exact ⟨hlo.trans_le (le_max_right _ _), (max_le (min_le_right _ _) horder).trans_lt hhi⟩

/-- Box membership `mseQ k ω ∈ reactivePowerBox (!₂[-4]) (!₂[4])` for all `k` and `ω`. -/
theorem mseQ_mem_box (k : ℕ) (ω : ℕ → StepSample) :
    mseQ k ω ∈ reactivePowerBox (!₂[-4]) (!₂[4]) := by
  rw [mem_reactivePowerBox_iff]; intro i; fin_cases i
  exact ⟨(mseQ_bounds k ω).1.le, (mseQ_bounds k ω).2.le⟩

/-- Strict Modification M2 shrink bounds `0 < η_k < (1 / 4) * |boundary - q_k|` for `mseEtaLo`
and `mseEtaHi`. -/
theorem mseEta_strict_bounds (k : ℕ) (ω : ℕ → StepSample) :
    (∀ i, 0 < mseEtaLo (mseQ k ω) i ∧
      mseEtaLo (mseQ k ω) i <
        (1 / 4 : ℝ) * |(!₂[-4] : EuclideanSpace ℝ (Fin 1)) i - mseQ k ω i|) ∧
    (∀ i, 0 < mseEtaHi (mseQ k ω) i ∧
      mseEtaHi (mseQ k ω) i <
        (1 / 4 : ℝ) * |(!₂[4] : EuclideanSpace ℝ (Fin 1)) i - mseQ k ω i|) := by
  have hb := mseQ_bounds k ω
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
  · have hpos : 0 < |(-4 : ℝ) - mseQ k ω 0| := abs_pos.mpr (by linarith [hb.1])
    change 0 < (1 / 8 : ℝ) * |(-4 : ℝ) - mseQ k ω 0| ∧
      (1 / 8 : ℝ) * |(-4 : ℝ) - mseQ k ω 0| < (1 / 4 : ℝ) * |(-4 : ℝ) - mseQ k ω 0|
    exact ⟨by positivity, by linarith⟩
  · have hpos : 0 < |(4 : ℝ) - mseQ k ω 0| := abs_pos.mpr (by linarith [hb.2])
    change 0 < (1 / 8 : ℝ) * |(4 : ℝ) - mseQ k ω 0| ∧
      (1 / 8 : ℝ) * |(4 : ℝ) - mseQ k ω 0| < (1 / 4 : ℝ) * |(4 : ℝ) - mseQ k ω 0|
    exact ⟨by positivity, by linarith⟩

/-- The state sequence `mseQ` is strongly adapted to `preFiltration StepSample`. -/
theorem stronglyAdapted_mseQ : StronglyAdapted (preFiltration StepSample) mseQ := by
  intro k; induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    have heq : mseQ (k + 1) = fun ω ↦
        let q0 : ℝ := mseQ k ω 0
        let s : ℝ := 1 + (if (ω k).2.2 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ (ω k).1
        let xi0 : ℝ := (if (ω k).2.1 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ (ω k).1
        (max (min (q0 + mseGamma (k + 1) * s * -(q0 + xi0)) (4 - (1 / 8 : ℝ) * |4 - q0|))
          (-4 + (1 / 8 : ℝ) * |-4 - q0|)) • (!₂[1] : EuclideanSpace ℝ (Fin 1)) := by
      ext ω i
      rw [Subsingleton.elim i 0, mseQ_succ, onlineFeedbackNext_true, modifiedStepTilde_eq_sub,
        zero_smul, add_zero, boxClamp_apply, linearVoltageMap_apply]
      have hsub : ((0 : EuclideanSpace ℝ (Fin 1)) -
          ((1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (mseQ k ω) +
            (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (mseXi k ω) + 0)) 0 =
          -(mseQ k ω 0 + (if (ω k).2.1 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ (ω k).1) := by
        simp [Matrix.toEuclideanLin]
      have hshat_lin : ∀ v : EuclideanSpace ℝ (Fin 1), ((mseShat k ω)ᵀ.toEuclideanLin v) 0 =
          (1 + (if (ω k).2.2 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ (ω k).1) * v 0 := fun v ↦ by
        simp [Matrix.toEuclideanLin]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hshat_lin, hsub,
        mseEtaLo_apply, mseEtaHi_apply, Matrix.cons_val_zero, Fin.isValue, mul_one, mul_assoc]
    rw [preFiltration_succ, heq]
    have hq0 : Measurable[Filtration.piLE k] (fun ω ↦ mseQ k ω 0) :=
      ((PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0 :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous.measurable).comp
        ((ih.mono (preFiltration_le_piLE StepSample k)).measurable)
    have hω : Measurable[Filtration.piLE k] (fun ω : ℕ → StepSample ↦ ω k) :=
      measurable_eval_piLE le_rfl
    have hs := (measurable_of_countable
      (fun p : StepSample ↦ 1 + (if p.2.2 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ p.1)).comp hω
    have hxi := (measurable_of_countable
      (fun p : StepSample ↦ (if p.2.1 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ p.1)).comp hω
    have habs_pos := continuous_abs.measurable.comp ((measurable_const (a := (4 : ℝ))).sub hq0)
    have habs_neg := continuous_abs.measurable.comp ((measurable_const (a := (-4 : ℝ))).sub hq0)
    exact ((((hq0.add (((hs.const_mul (mseGamma (k + 1))).mul (hq0.add hxi).neg))).min
      (measurable_const.sub (habs_pos.const_mul (1 / 8 : ℝ)))).max
      (measurable_const.add (habs_neg.const_mul (1 / 8 : ℝ)))).smul_const
      (!₂[1] : EuclideanSpace ℝ (Fin 1))).stronglyMeasurable

/-- Euclidean norm of `mseXiFun p`. -/
theorem mseXiFun_norm (p : StepSample) : ‖mseXiFun p‖ = (6 / 5 : ℝ) ^ p.1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (by norm_num) p.1)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    mseXiFun_apply, Matrix.cons_val_zero, mul_pow]
  cases p.2.1 <;> norm_num

/-- Squared Euclidean norm of `mseXiFun p`. -/
theorem mseXiFun_norm_sq (p : StepSample) : ‖mseXiFun p‖ ^ 2 = (36 / 25 : ℝ) ^ p.1 := by
  rw [mseXiFun_norm, ← pow_mul, mul_comm p.1 2, pow_mul]; norm_num

/-- Operator norm of `mseShatFun p - 1`. -/
theorem mseShatFun_sub_one_norm (p : StepSample) :
    ‖mseShatFun p - (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = (6 / 5 : ℝ) ^ p.1 := by
  have heq : mseShatFun p - (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ((if p.2.2 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ p.1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp [mseShatFun_apply, add_smul]
  have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp [Pi.norm_def]
  rw [heq, norm_smul, hnorm1, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5) p.1)]
  cases p.2.2 <;> norm_num

/-- Integrability of `ω ↦ r ^ (ω k).1` under `Measure.infinitePi (fun _ ↦ stepMeasure)` for
`0 ≤ r < 2`. -/
theorem integrable_comp_fst_pow {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) (k : ℕ) :
    Integrable (fun ω : ℕ → StepSample ↦ r ^ (ω k).1)
      (Measure.infinitePi (fun _ ↦ stepMeasure)) := by
  have hint := integrable_geomMeasure_pow hr0 hr2
  rw [← map_eval_fst_mu k] at hint
  exact hint.comp_measurable (measurable_fst.comp (measurable_pi_apply k))

/-- Moment and conditional expectation properties of `mseXi k`: `L^2`-integrability, zero
unconditional and conditional mean given `preFiltration StepSample k`, and second moment `≤ 2`. -/
theorem mseXi_props (k : ℕ) :
    let μ : Measure (ℕ → StepSample) := Measure.infinitePi (fun _ ↦ stepMeasure)
    MemLp (mseXi k) 2 μ ∧ ∫ ω, mseXi k ω ∂μ = 0 ∧
      μ[mseXi k | preFiltration StepSample k] =ᵐ[μ] 0 ∧ ∫ ω, ‖mseXi k ω‖ ^ 2 ∂μ ≤ 2 := by
  have := isProbabilityMeasure_geomMeasure; have := isProbabilityMeasure_fairCoinMeasure
  have := isProbabilityMeasure_stepMeasure; intro μ
  have hm_xi : Measurable (mseXi k) :=
    (measurable_of_countable mseXiFun).comp (measurable_pi_apply k)
  have hint_sq : Integrable (fun ω ↦ ‖mseXi k ω‖ ^ 2) μ := by
    rw [show (fun ω : ℕ → StepSample ↦ ‖mseXi k ω‖ ^ 2) = fun ω ↦ (36 / 25 : ℝ) ^ (ω k).1 from
      funext fun ω ↦ by rw [mseXi_apply, mseXiFun_norm_sq]]
    exact integrable_comp_fst_pow (by norm_num) (by norm_num) k
  have hmem : MemLp (mseXi k) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hm_xi.aestronglyMeasurable).mpr hint_sq
  have hint_step : Integrable mseXiFun stepMeasure := by
    rw [← Measure.infinitePi_map_eval (fun _ ↦ stepMeasure) k]
    exact (integrable_map_measure (measurable_of_countable mseXiFun).aestronglyMeasurable
      (measurable_pi_apply k).aemeasurable).mpr (hmem.integrable (by norm_num))
  have hint_zero : ∫ p, mseXiFun p ∂stepMeasure = 0 := by
    rw [stepMeasure_def] at hint_step ⊢
    rw [integral_prod mseXiFun hint_step]
    have hinner : ∀ j : ℕ, ∫ bc, mseXiFun (j, bc) ∂(fairCoinMeasure.prod fairCoinMeasure) = 0 := by
      intro j; rw [integral_prod _ Integrable.of_finite]
      have hconst : ∀ b₁ : Bool, ∫ b₂, mseXiFun (j, b₁, b₂) ∂fairCoinMeasure =
          !₂[(if b₁ then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ j] := fun b₁ ↦ by
        change ∫ _b₂ : Bool, (!₂[(if b₁ then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ j] :
          EuclideanSpace ℝ (Fin 1)) ∂fairCoinMeasure = _
        rw [integral_const, probReal_univ, one_smul]
      simp_rw [hconst]; rw [integral_fairCoinMeasure]; ext i; fin_cases i; simp
    simp_rw [hinner, integral_zero]
  have hmean : ∫ ω, mseXi k ω ∂μ = 0 := by
    calc ∫ ω, mseXi k ω ∂μ
        = ∫ p, mseXiFun p ∂(Measure.map (fun ω : ℕ → StepSample ↦ ω k) μ) :=
            (integral_map (measurable_pi_apply k).aemeasurable
              (measurable_of_countable mseXiFun).aestronglyMeasurable).symm
      _ = ∫ p, mseXiFun p ∂stepMeasure := by
            rw [Measure.infinitePi_map_eval (fun _ ↦ stepMeasure) k]
      _ = 0 := hint_zero
  have hcond : μ[mseXi k | preFiltration StepSample k] =ᵐ[μ] 0 := by
    have h1 := condExp_eval_preFiltration_ae_eq
      (measurable_of_countable mseXiFun).stronglyMeasurable k
    rwa [hint_zero] at h1
  have hsq_le : ∫ ω, ‖mseXi k ω‖ ^ 2 ∂μ ≤ 2 := by
    have hcalc : ∫ ω, ‖mseXi k ω‖ ^ 2 ∂μ = ∫ j : ℕ, (36 / 25 : ℝ) ^ j ∂geomMeasure := by
      rw [show (fun ω : ℕ → StepSample ↦ ‖mseXi k ω‖ ^ 2) =
          (fun j : ℕ ↦ (36 / 25 : ℝ) ^ j) ∘ (fun ω ↦ (ω k).1) from funext fun ω ↦ by
          rw [mseXi_apply, mseXiFun_norm_sq]; rfl, ← map_eval_fst_mu k]
      exact (integral_map (measurable_fst.comp (measurable_pi_apply k)).aemeasurable
        ((map_eval_fst_mu k).symm ▸ (measurable_of_countable _).aestronglyMeasurable)).symm
    rw [hcalc, integral_geomMeasure_pow (by norm_num) (by norm_num)]; norm_num
  exact ⟨hmem, hmean, hcond, hsq_le⟩

/-- Pull-out lemma for `postMeasFiltration k`-measurable scalar multiples of the step-`k`
Rademacher sign `(ω k).2.2`. -/
theorem condExp_scale_smul_rad_ae_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {k : ℕ} {scale : (ℕ → StepSample) → ℝ} (v₀ : E)
    (hscale_m : StronglyMeasurable[postMeasFiltration k] scale)
    (hsr_int : Integrable (scale • fun ω : ℕ → StepSample ↦
      (if (ω k).2.2 then (1 : ℝ) else -1) • v₀) (Measure.infinitePi (fun _ ↦ stepMeasure))) :
    (Measure.infinitePi (fun _ ↦ stepMeasure))[
      scale • fun ω ↦ (if (ω k).2.2 then (1 : ℝ) else -1) • v₀ | postMeasFiltration k]
      =ᵐ[Measure.infinitePi (fun _ ↦ stepMeasure)] 0 := by
  have := isProbabilityMeasure_geomMeasure; have := isProbabilityMeasure_fairCoinMeasure
  have := isProbabilityMeasure_stepMeasure
  let μ : Measure (ℕ → StepSample) := Measure.infinitePi (fun _ ↦ stepMeasure)
  let rad : (ℕ → StepSample) → E := fun ω ↦ (if (ω k).2.2 then (1 : ℝ) else -1) • v₀
  have hrad_m : StronglyMeasurable[
      MeasurableSpace.comap (fun ω : ℕ → StepSample ↦ (ω k).2.2) inferInstance] rad :=
    ((measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable.smul_const v₀
  have hm_snd : Measurable (fun ω : ℕ → StepSample ↦ (ω k).2.2) :=
    (measurable_snd.comp measurable_snd).comp (measurable_pi_apply k)
  have hrad_int : Integrable rad μ := by
    refine Integrable.of_bound
      (hrad_m.mono (measurable_iff_comap_le.mp hm_snd)).aestronglyMeasurable ‖v₀‖
      (ae_of_all _ fun ω ↦ ?_)
    rw [show rad ω = (if (ω k).2.2 then (1 : ℝ) else -1) • v₀ from rfl, norm_smul,
      Real.norm_eq_abs]
    cases (ω k).2.2 <;> simp
  have hrad_mean : ∫ ω, rad ω ∂μ = 0 := by
    let radFun : Bool → E := fun b ↦ (if b then (1 : ℝ) else -1) • v₀
    have hradFun_sm : AEStronglyMeasurable radFun
        (Measure.map (fun ω : ℕ → StepSample ↦ (ω k).2.2) μ) :=
      ((measurable_of_countable
        (fun b : Bool ↦ if b then (1 : ℝ) else -1)).stronglyMeasurable.smul_const
        v₀).aestronglyMeasurable
    calc ∫ ω, rad ω ∂μ
        = ∫ b, radFun b ∂(Measure.map (fun ω : ℕ → StepSample ↦ (ω k).2.2) μ) :=
            (integral_map hm_snd.aemeasurable hradFun_sm).symm
      _ = ∫ b, radFun b ∂fairCoinMeasure := by rw [map_eval_snd_snd_mu k]
      _ = 0 := by rw [integral_fairCoinMeasure]; simp [radFun]
  have hrad_cond : μ[rad | postMeasFiltration k] =ᵐ[μ] 0 :=
    (condExp_indep_eq (measurable_iff_comap_le.mp hm_snd) (postMeasFiltration.le k) hrad_m
      (indep_snd_snd_postMeasFiltration k)).trans (EventuallyEq.of_eq (funext fun _ ↦ hrad_mean))
  have hpull := condExp_smul_of_aestronglyMeasurable_left (m := postMeasFiltration k)
    hscale_m.aestronglyMeasurable hsr_int hrad_int
  filter_upwards [hpull, hrad_cond] with ω h1 h2
  simp only [Pi.zero_apply] at h2 ⊢; rw [h1]
  change scale ω • μ[rad | postMeasFiltration k] ω = 0; rw [h2, smul_zero]

/-- Moment and conditional expectation properties of `mseShat k`: `L^2`-integrability of
`mseShat k - 1`, conditional unbiasedness `μ[mseShat k | postMeasFiltration k] =ᵐ 1`, and
unconditional second moment `≤ 2`. -/
theorem mseShat_props (k : ℕ) :
    let μ : Measure (ℕ → StepSample) := Measure.infinitePi (fun _ ↦ stepMeasure)
    MemLp (fun ω ↦ mseShat k ω - 1) 2 μ ∧
      μ[mseShat k | postMeasFiltration k] =ᵐ[μ] (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      ∫ ω, ‖mseShat k ω - 1‖ ^ 2 ∂μ ≤ 2 := by
  have := isProbabilityMeasure_geomMeasure; have := isProbabilityMeasure_fairCoinMeasure
  have := isProbabilityMeasure_stepMeasure; intro μ
  have hm_sub : StronglyMeasurable (fun ω : ℕ → StepSample ↦ mseShat k ω - 1) := by
    have heq : (fun ω : ℕ → StepSample ↦ mseShat k ω - 1) = fun ω ↦
        ((if (ω k).2.2 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ (ω k).1) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext ω i j; cases hc : (ω k).2.2 <;> simp [mseShat_apply, mseShatFun_apply, hc, add_smul]
    rw [heq]; exact ((measurable_of_countable
      (fun p : StepSample ↦ (if p.2.2 then (1 : ℝ) else -1) * (6 / 5 : ℝ) ^ p.1)).comp
      (measurable_pi_apply k)).stronglyMeasurable.smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have heq_sq : (fun ω : ℕ → StepSample ↦ ‖mseShat k ω - 1‖ ^ 2) =
      fun ω ↦ (36 / 25 : ℝ) ^ (ω k).1 := funext fun ω ↦ by
    rw [mseShat_apply, mseShatFun_sub_one_norm (ω k), ← pow_mul, mul_comm (ω k).1 2, pow_mul]
    norm_num
  have hmem : MemLp (fun ω ↦ mseShat k ω - 1) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hm_sub.aestronglyMeasurable).mpr
      (heq_sq ▸ integrable_comp_fst_pow (by norm_num) (by norm_num) k)
  have hsq_le : ∫ ω, ‖mseShat k ω - 1‖ ^ 2 ∂μ ≤ 2 := by
    have hcalc : ∫ ω, ‖mseShat k ω - 1‖ ^ 2 ∂μ = ∫ j : ℕ, (36 / 25 : ℝ) ^ j ∂geomMeasure := by
      rw [show (fun ω : ℕ → StepSample ↦ ‖mseShat k ω - 1‖ ^ 2) =
        (fun j : ℕ ↦ (36 / 25 : ℝ) ^ j) ∘ (fun ω ↦ (ω k).1) from heq_sq, ← map_eval_fst_mu k]
      exact (integral_map (measurable_fst.comp (measurable_pi_apply k)).aemeasurable
        ((map_eval_fst_mu k).symm ▸ (measurable_of_countable _).aestronglyMeasurable)).symm
    rw [hcalc, integral_geomMeasure_pow (by norm_num) (by norm_num)]; norm_num
  have hcond : μ[mseShat k | postMeasFiltration k] =ᵐ[μ]
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    let scale : (ℕ → StepSample) → ℝ := fun ω ↦ (6 / 5 : ℝ) ^ (ω k).1
    let rad : (ℕ → StepSample) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun ω ↦ (if (ω k).2.2 then (1 : ℝ) else -1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hsplit : mseShat k = (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) + scale • rad := by
      ext ω i j; fin_cases i; fin_cases j
      cases hc : (ω k).2.2 <;> simp [mseShat_apply, mseShatFun_apply, scale, rad, hc]
    have hscale_m : StronglyMeasurable[postMeasFiltration k] scale := by
      have hm : Measurable[postMeasFiltration k]
          (fun ω : ℕ → StepSample ↦ ((ω k).1, (ω k).2.1)) := by
        rw [postMeasFiltration_apply]
        exact measurable_iff_comap_le.mpr le_sup_right
      exact ((measurable_of_countable (fun p : ℕ × Bool ↦ (6 / 5 : ℝ) ^ p.1)).comp
        hm).stronglyMeasurable
    have hsr_int : Integrable (scale • rad) μ :=
      (show scale • rad = fun ω ↦ mseShat k ω - 1 by rw [hsplit]; ext ω i j; simp) ▸
        hmem.integrable (by norm_num)
    have hsr_cond := condExp_scale_smul_rad_ae_eq_zero (1 : Matrix (Fin 1) (Fin 1) ℝ)
      hscale_m hsr_int
    rw [hsplit]
    have hadd := condExp_add (integrable_const (μ := μ) (1 : Matrix (Fin 1) (Fin 1) ℝ)) hsr_int
      (postMeasFiltration k)
    have hconst := condExp_const (μ := μ) (postMeasFiltration.le k) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    filter_upwards [hadd, hsr_cond] with ω h1 h2
    change μ[(fun _ ↦ 1) + scale • rad | postMeasFiltration k] ω = 1
    rw [h1, Pi.add_apply, hconst, h2, Pi.zero_apply, add_zero]
  exact ⟨hmem, hcond, hsq_le⟩

end Papers.arxiv_2303_08164

end
