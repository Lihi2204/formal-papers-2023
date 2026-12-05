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
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted
public import Papers.arxiv_2303_08164.FeedbackController
public import Papers.arxiv_2303_08164.ProblemFormulation
public import Papers.arxiv_2303_08164.Prop1MseErratumMeasure

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Martingale.Convergence

/-!
# Proposition 1 Nonlinear Remainder Counterexample

Machine-checked counterexample to Proposition 1 (`\label{prop:convergence_results}`, lines 465–537)
of Domínguez-García, Zholbaryssov, Amuda, and Ajala (`arXiv:2303.08164v1`) when the nonlinear
power-flow Taylor remainder `η_k` has conditional expectation `E[η_k ∣ 𝒢_k] = 0` (`E[η_k] = 0`)
and uniformly bounded second moment `E[‖η_k‖^2] ≤ 9` rather than vanishing identically.

## Main declarations

- `Papers.arxiv_2303_08164.exists_prop1_nonlinear_remainder_counterexample`: exhibits a smooth
  one-bus nonlinear power-flow map `h q w = !₂[q 0 + w 0 * q 0 ^ 2]`, exact sensitivity
  `Shat_k = Sφ`, Robbins–Monro step sizes `γ_{k+1} = 1 / (4 * (k + 2))`, i.i.d. Rademacher
  disturbances `ξ_k`, and zero-mean bounded-variance remainder `η_k` such that `q_k → !₂[1]`
  almost surely while `!₂[1] ∉ optimalSetpointSet`.

## Source correspondence

Anchored to `ACC_2023_Extended_Voltage_control.tex` (`v1`):
Section VI (`\label{prop:convergence_results}`, lines 465–537; M3 lines 376–385), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization notes

- **Zero-mean `\eta_k`**: The controller gradient step `g_k` uses the linearized sensitivity
  `S_\varphi` rather than `\nabla f`, so on `h(q, w) = q + w q^2` with `q_0 = 1, w_0 = 0, v^* = 1`,
  `q_k → !₂[1]` almost surely even though `!₂[1]` is not optimal for `f`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2303_08164

/-! ### 1. Step-Size and Nonlinear 1-Bus Counterexample Helpers -/

private lemma isRobbinsMonroStepSize_const_div_add_two {c : ℝ} (hc : 0 < c) :
    IsRobbinsMonroStepSize (fun k : ℕ ↦ c / ((k : ℝ) + 2)) := by
  have hrm := (isRobbinsMonroStepSize_one_div_succ.shift 1).const_mul hc
  rw [isRobbinsMonroStepSize_iff]
  refine ⟨fun k ↦ by positivity, ?_, ?_⟩
  · exact (show (fun k : ℕ ↦ c / ((k : ℝ) + 2)) = fun k ↦ c * (1 / (((k + 1 : ℕ) : ℝ) + 1)) from
      funext fun k ↦ by push_cast; ring) ▸ hrm.not_summable
  · exact (show (fun k : ℕ ↦ (c / ((k : ℝ) + 2)) ^ 2) =
      fun k ↦ (c * (1 / (((k + 1 : ℕ) : ℝ) + 1))) ^ 2 from
      funext fun k ↦ by push_cast; ring) ▸ hrm.summable_sq

private noncomputable def prop1RemH (q w : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) := !₂[q 0 + w 0 * q 0 ^ 2]

private noncomputable def prop1RemXiFun (b : Bool) : EuclideanSpace ℝ (Fin 1) :=
  !₂[if b then (1 : ℝ) else -1]

private noncomputable def prop1RemXi (k : ℕ) (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 1) :=
  prop1RemXiFun (ω k)

private noncomputable def prop1RemGamma (k : ℕ) : ℝ := 1 / (4 * ((k : ℝ) + 1))

private noncomputable def prop1RemEtaLo (q : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) := !₂[(1 / 4 : ℝ) * |(-2 : ℝ) - q 0|]

private noncomputable def prop1RemEtaHi (q : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) := !₂[(1 / 4 : ℝ) * |(2 : ℝ) - q 0|]

private noncomputable def prop1RemQ : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1)
  | 0, _ => !₂[1]
  | k + 1, ω =>
    onlineFeedbackNext true (prop1RemGamma (k + 1)) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ((!₂[1] : EuclideanSpace ℝ (Fin 1)) -
        exogenousModel prop1RemH 0 (prop1RemQ k ω) (prop1RemXi k ω))
      0 (prop1RemQ k ω) (!₂[-2]) (!₂[2]) (prop1RemEtaLo (prop1RemQ k ω))
      (prop1RemEtaHi (prop1RemQ k ω)) 0 0

private lemma contDiff_prop1RemH :
    ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ prop1RemH p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ prop1RemH p.1 p.2) =
      fun p ↦ (p.1 0 + p.2 0 * p.1 0 ^ 2) • (!₂[1] : EuclideanSpace ℝ (Fin 1)) := by
    ext p i; fin_cases i; simp [prop1RemH]
  have h1 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0) :=
    ((PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0 :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff).comp contDiff_fst
  have h2 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
    ((PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0 :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff).comp contDiff_snd
  rw [heq]; exact (h1.add (h2.mul (h1.pow 2))).smul contDiff_const

private lemma prop1Rem_eta_bounds (q : EuclideanSpace ℝ (Fin 1)) :
    (∀ i, 0 ≤ prop1RemEtaLo q i ∧
      prop1RemEtaLo q i ≤ (1 / 2 : ℝ) * |(!₂[-2] : EuclideanSpace ℝ (Fin 1)) i - q i|) ∧
    (∀ i, 0 ≤ prop1RemEtaHi q i ∧
      prop1RemEtaHi q i ≤ (1 / 2 : ℝ) * |(!₂[2] : EuclideanSpace ℝ (Fin 1)) i - q i|) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    change 0 ≤ (1 / 4 : ℝ) * |(-2 : ℝ) - q 0| ∧
      (1 / 4 : ℝ) * |(-2 : ℝ) - q 0| ≤ (1 / 2 : ℝ) * |(-2 : ℝ) - q 0|
    exact ⟨by positivity, by nlinarith [abs_nonneg ((-2 : ℝ) - q 0)]⟩
  · fin_cases i
    change 0 ≤ (1 / 4 : ℝ) * |(2 : ℝ) - q 0| ∧
      (1 / 4 : ℝ) * |(2 : ℝ) - q 0| ≤ (1 / 2 : ℝ) * |(2 : ℝ) - q 0|
    exact ⟨by positivity, by nlinarith [abs_nonneg ((2 : ℝ) - q 0)]⟩

private lemma prop1RemQ_mem_box (k : ℕ) (ω : ℕ → Bool) :
    prop1RemQ k ω ∈ reactivePowerBox (!₂[-2]) (!₂[2]) := by
  induction k with
  | zero => rw [mem_reactivePowerBox_iff]; intro i; fin_cases i; norm_num [prop1RemQ]
  | succ k ih =>
    have hb := prop1Rem_eta_bounds (prop1RemQ k ω)
    exact onlineFeedbackNext_true_mem_box _ _ _ _ _ _ _ ih (by norm_num : (1 / 2 : ℝ) < 1)
      hb.1 hb.2

private lemma prop1RemQ_strict_bounds (k : ℕ) (ω : ℕ → Bool) :
    (-2 : ℝ) < prop1RemQ k ω 0 ∧ prop1RemQ k ω 0 < 2 := by
  induction k with
  | zero => norm_num [prop1RemQ]
  | succ k ih =>
    obtain ⟨ih_lo, ih_hi⟩ := ih
    have hval : prop1RemQ (k + 1) ω 0 =
        max (min (prop1RemQ k ω 0 + prop1RemGamma (k + 1) *
            (1 - (prop1RemQ k ω 0 + prop1RemXi k ω 0 * prop1RemQ k ω 0 ^ 2)))
          (2 - (1 / 4 : ℝ) * |2 - prop1RemQ k ω 0|))
          (-2 + (1 / 4 : ℝ) * |-2 - prop1RemQ k ω 0|) := by
      dsimp only [prop1RemQ]
      rw [onlineFeedbackNext_true, modifiedStepTilde_eq_sub, zero_smul, add_zero, boxClamp_apply]
      simp [exogenousModel_apply, prop1RemH, prop1RemEtaLo, prop1RemEtaHi, Matrix.toEuclideanLin]
    rw [hval]
    have hlo_abs : |(-2 : ℝ) - prop1RemQ k ω 0| = prop1RemQ k ω 0 + 2 := by
      rw [abs_of_neg (by linarith)]; ring
    have hhi_abs : |(2 : ℝ) - prop1RemQ k ω 0| = 2 - prop1RemQ k ω 0 :=
      abs_of_pos (by linarith)
    rw [hlo_abs, hhi_abs]
    constructor
    · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · exact lt_of_le_of_lt (max_le (min_le_right _ _) (by linarith)) (by linarith)

private lemma prop1Rem_eta_strict_bounds (k : ℕ) (ω : ℕ → Bool) :
    (∀ i, 0 < prop1RemEtaLo (prop1RemQ k ω) i ∧
      prop1RemEtaLo (prop1RemQ k ω) i <
        (1 / 2 : ℝ) * |(!₂[-2] : EuclideanSpace ℝ (Fin 1)) i - prop1RemQ k ω i|) ∧
    (∀ i, 0 < prop1RemEtaHi (prop1RemQ k ω) i ∧
      prop1RemEtaHi (prop1RemQ k ω) i <
        (1 / 2 : ℝ) * |(!₂[2] : EuclideanSpace ℝ (Fin 1)) i - prop1RemQ k ω i|) := by
  obtain ⟨hlo, hhi⟩ := prop1RemQ_strict_bounds k ω
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    change 0 < (1 / 4 : ℝ) * |(-2 : ℝ) - prop1RemQ k ω 0| ∧
      (1 / 4 : ℝ) * |(-2 : ℝ) - prop1RemQ k ω 0| < (1 / 2 : ℝ) * |(-2 : ℝ) - prop1RemQ k ω 0|
    have habs : 0 < |(-2 : ℝ) - prop1RemQ k ω 0| := abs_pos.mpr (by linarith)
    exact ⟨by positivity, by linarith⟩
  · fin_cases i
    change 0 < (1 / 4 : ℝ) * |(2 : ℝ) - prop1RemQ k ω 0| ∧
      (1 / 4 : ℝ) * |(2 : ℝ) - prop1RemQ k ω 0| < (1 / 2 : ℝ) * |(2 : ℝ) - prop1RemQ k ω 0|
    have habs : 0 < |(2 : ℝ) - prop1RemQ k ω 0| := abs_pos.mpr (by linarith)
    exact ⟨by positivity, by linarith⟩

private lemma stronglyAdapted_prop1RemQ : StronglyAdapted (preFiltration Bool) prop1RemQ := by
  have hstep_cont : ∀ k : ℕ,
      Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        onlineFeedbackNext true (prop1RemGamma (k + 1)) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
          ((!₂[1] : EuclideanSpace ℝ (Fin 1)) - exogenousModel prop1RemH 0 p.1 p.2) 0 p.1
          (!₂[-2]) (!₂[2]) (prop1RemEtaLo p.1) (prop1RemEtaHi p.1) 0 0) := by
    intro k
    have heq : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        onlineFeedbackNext true (prop1RemGamma (k + 1)) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
          ((!₂[1] : EuclideanSpace ℝ (Fin 1)) - exogenousModel prop1RemH 0 p.1 p.2) 0 p.1
          (!₂[-2]) (!₂[2]) (prop1RemEtaLo p.1) (prop1RemEtaHi p.1) 0 0) =
        fun p ↦ (max (min (p.1 0 + prop1RemGamma (k + 1) * (1 - (p.1 0 + p.2 0 * p.1 0 ^ 2)))
          (2 - (1 / 4 : ℝ) * |2 - p.1 0|)) (-2 + (1 / 4 : ℝ) * |-2 - p.1 0|)) •
          (!₂[1] : EuclideanSpace ℝ (Fin 1)) := by
      ext p i; fin_cases i
      rw [onlineFeedbackNext_true, modifiedStepTilde_eq_sub, zero_smul, add_zero, boxClamp_apply]
      simp [exogenousModel_apply, prop1RemH, prop1RemEtaLo, prop1RemEtaHi, Matrix.toEuclideanLin]
    rw [heq]
    have hp1 : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0) :=
      ((PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0 :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous).comp continuous_fst
    have hp2 : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
      ((PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0 :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous).comp continuous_snd
    fun_prop
  intro k; induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    rw [preFiltration_succ]
    have hxi : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ Bool) k] (prop1RemXi k) :=
      ((@Measurable.of_discrete Bool _ ⊤ _ _ _).comp
        (measurable_eval_piLE le_rfl)).stronglyMeasurable
    exact (hstep_cont k).comp_stronglyMeasurable
      ((ih.mono (preFiltration_le_piLE Bool k)).prodMk hxi)

private lemma prop1RemXi_norm_sq (k : ℕ) (ω : ℕ → Bool) : ‖prop1RemXi k ω‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    prop1RemXi, prop1RemXiFun, Matrix.cons_val_zero]
  cases ω k <;> norm_num

private lemma condExp_eval_preFiltration_bool_ae_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : Bool → E} (hg : StronglyMeasurable g) (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ fairCoinMeasure))[fun ω ↦ g (ω k) | preFiltration Bool k]
      =ᵐ[Measure.infinitePi (fun _ ↦ fairCoinMeasure)]
        fun _ ↦ ∫ x, g x ∂fairCoinMeasure := by
  have := isProbabilityMeasure_fairCoinMeasure
  let μ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ ↦ fairCoinMeasure)
  have hindep : Indep (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance)
      (preFiltration Bool k) μ := by
    rw [preFiltration_apply]
    cases k with
    | zero => exact indep_bot_right _
    | succ m =>
      have hind := iIndepFun_infinitePi (P := fun _ : ℕ ↦ fairCoinMeasure) (X := fun _ x ↦ x)
        (fun _ ↦ measurable_id)
      have hdisj : Disjoint ({m + 1} : Set ℕ) (Set.Iic m) := by
        simp only [Set.disjoint_singleton_left, Set.mem_Iic]; omega
      have hsup := indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hind hdisj
      rwa [iSup_singleton, ← piLE_eq_iSup] at hsup
  have hcond := condExp_indep_eq (measurable_pi_apply k).comap_le ((preFiltration Bool).le k)
    (hg.comp_measurable (measurable_iff_comap_le.mpr le_rfl)) hindep
  have hint : ∫ ω, g (ω k) ∂μ = ∫ x, g x ∂fairCoinMeasure := by
    rw [← integral_map (measurable_pi_apply k).aemeasurable ((Measure.infinitePi_map_eval
      (fun _ : ℕ ↦ fairCoinMeasure) k).symm ▸ hg.aestronglyMeasurable),
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ fairCoinMeasure) k]
  exact hcond.trans (EventuallyEq.of_eq (funext fun _ ↦ hint))

/-! ### 2. Supermartingale Convergence for `‖q_k - !₂[1]‖^2` -/

private noncomputable def prop1RemV (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  ‖prop1RemQ k ω - !₂[1]‖ ^ 2

private noncomputable def prop1RemD (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  2 * prop1RemGamma (k + 1) * ‖prop1RemQ k ω - !₂[1]‖ ^ 2

private noncomputable def prop1RemA (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  ∑ j ∈ Finset.range k, prop1RemD j ω

private noncomputable def prop1RemB (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, 245 * prop1RemGamma (j + 1) ^ 2

private noncomputable def prop1RemZ (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  prop1RemV k ω + prop1RemA k ω - prop1RemB k

private lemma prop1RemV_integrable (k : ℕ) :
    Integrable (prop1RemV k) (Measure.infinitePi (fun _ ↦ fairCoinMeasure)) := by
  have hprob_coin : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  have hV_adp : StronglyAdapted (preFiltration Bool) prop1RemV :=
    fun j ↦ ((stronglyAdapted_prop1RemQ j).sub stronglyMeasurable_const).norm.pow 2
  exact Integrable.of_bound ((hV_adp k).mono ((preFiltration Bool).le k)).aestronglyMeasurable 9
    (ae_of_all _ fun ω ↦ by
      have hq0 := (mem_reactivePowerBox_iff.mp (prop1RemQ_mem_box k ω)) 0
      have habs : |prop1RemQ k ω 0 - 1| ≤ 3 :=
        abs_le.mpr ⟨by linarith [show (-2 : ℝ) ≤ prop1RemQ k ω 0 by simpa using hq0.1],
          by linarith [show prop1RemQ k ω 0 ≤ 2 by simpa using hq0.2]⟩
      simp only [prop1RemV, Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.real_norm_sq_eq,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        PiLp.sub_apply, Matrix.cons_val_zero]
      rw [← sq_abs]
      nlinarith [abs_nonneg (prop1RemQ k ω 0 - 1)])

private lemma prop1Rem_supermartingale :
    Supermartingale prop1RemZ (preFiltration Bool)
      (Measure.infinitePi (fun _ ↦ fairCoinMeasure)) := by
  let μ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ ↦ fairCoinMeasure)
  have hprob_coin : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  have hprob_μ : IsProbabilityMeasure μ := inferInstance
  have hV_adp : StronglyAdapted (preFiltration Bool) prop1RemV :=
    fun k ↦ ((stronglyAdapted_prop1RemQ k).sub stronglyMeasurable_const).norm.pow 2
  have hD_adp : StronglyAdapted (preFiltration Bool) prop1RemD :=
    fun k ↦ (hV_adp k).const_mul (2 * prop1RemGamma (k + 1))
  have hA_adp : StronglyAdapted (preFiltration Bool) prop1RemA := by
    intro k
    change StronglyMeasurable[preFiltration Bool k]
      (fun ω ↦ ∑ j ∈ Finset.range k, prop1RemD j ω)
    exact Finset.stronglyMeasurable_fun_sum (Finset.range k) fun j hj ↦
      (hD_adp j).mono ((preFiltration Bool).mono (Finset.mem_range.mp hj).le)
  have hZ_adp : StronglyAdapted (preFiltration Bool) prop1RemZ :=
    fun k ↦ ((hV_adp k).add (hA_adp k)).sub stronglyMeasurable_const
  have hD_int : ∀ k, Integrable (prop1RemD k) μ :=
    fun k ↦ (prop1RemV_integrable k).const_mul (2 * prop1RemGamma (k + 1))
  have hA_int : ∀ k, Integrable (prop1RemA k) μ := fun k ↦ by
    change Integrable (fun ω ↦ ∑ j ∈ Finset.range k, prop1RemD j ω) μ
    exact integrable_finsetSum (Finset.range k) fun j _ ↦ hD_int j
  have hZ_int : ∀ k, Integrable (prop1RemZ k) μ :=
    fun k ↦ ((prop1RemV_integrable k).add (hA_int k)).sub (integrable_const _)
  refine supermartingale_nat hZ_adp hZ_int fun k ↦ ?_
  let Δ : (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) := fun ω ↦ prop1RemGamma (k + 1) •
    ((!₂[1] : EuclideanSpace ℝ (Fin 1)) -
      exogenousModel prop1RemH 0 (prop1RemQ k ω) (prop1RemXi k ω))
  let C : (ℕ → Bool) → ℝ :=
    fun ω ↦ 2 * prop1RemGamma (k + 1) * prop1RemQ k ω 0 ^ 2 * (prop1RemQ k ω 0 - 1)
  have hpt : ∀ ω, prop1RemV (k + 1) ω ≤
      (prop1RemV k ω - prop1RemD k ω + 245 * prop1RemGamma (k + 1) ^ 2) -
        C ω * (prop1RemXi k ω 0) := fun ω ↦ by
    have hq_box := prop1RemQ_mem_box k ω
    have hq0 := (mem_reactivePowerBox_iff.mp hq_box) 0
    have hq_ge : (-2 : ℝ) ≤ prop1RemQ k ω 0 := by simpa using hq0.1
    have hq_le : prop1RemQ k ω 0 ≤ 2 := by simpa using hq0.2
    have hLo : ∀ i : Fin 1, 0 ≤ prop1RemEtaLo (prop1RemQ k ω) i ∧
        prop1RemEtaLo (prop1RemQ k ω) i ≤
          (1 / 2 : ℝ) * (prop1RemQ k ω i - (!₂[-2] : EuclideanSpace ℝ (Fin 1)) i) := fun i ↦ by
      fin_cases i
      change 0 ≤ (1 / 4 : ℝ) * |(-2 : ℝ) - prop1RemQ k ω 0| ∧
        (1 / 4 : ℝ) * |(-2 : ℝ) - prop1RemQ k ω 0| ≤ (1 / 2 : ℝ) * (prop1RemQ k ω 0 - -2)
      rw [abs_of_nonpos (by linarith)]
      exact ⟨by linarith, by linarith⟩
    have hHi : ∀ i : Fin 1, 0 ≤ prop1RemEtaHi (prop1RemQ k ω) i ∧
        prop1RemEtaHi (prop1RemQ k ω) i ≤
          (1 / 2 : ℝ) * ((!₂[2] : EuclideanSpace ℝ (Fin 1)) i - prop1RemQ k ω i) := fun i ↦ by
      fin_cases i
      change 0 ≤ (1 / 4 : ℝ) * |(2 : ℝ) - prop1RemQ k ω 0| ∧
        (1 / 4 : ℝ) * |(2 : ℝ) - prop1RemQ k ω 0| ≤ (1 / 2 : ℝ) * (2 - prop1RemQ k ω 0)
      rw [abs_of_nonneg (by linarith)]
      exact ⟨by linarith, by linarith⟩
    have hstep : prop1RemQ (k + 1) ω =
        boxClamp ((!₂[-2] : EuclideanSpace ℝ (Fin 1)) + prop1RemEtaLo (prop1RemQ k ω))
          ((!₂[2] : EuclideanSpace ℝ (Fin 1)) - prop1RemEtaHi (prop1RemQ k ω))
          (prop1RemQ k ω + Δ ω) := by
      change onlineFeedbackNext true _ _ _ _ _ _ _ _ _ _ _ _ = _
      rw [onlineFeedbackNext_true, modifiedStepTilde_eq_sub, zero_smul, add_zero]
      congr 1; ext i; fin_cases i; simp [Δ, Matrix.transpose_one, Matrix.toEuclideanLin]
    have hqs : (!₂[1] : EuclideanSpace ℝ (Fin 1)) ∈ reactivePowerBox (!₂[-2]) (!₂[2]) := by
      rw [mem_reactivePowerBox_iff]; intro i; fin_cases i; norm_num
    have hshrink := norm_boxClamp_sub_sq_le_of_shrunk hq_box hqs
      (by norm_num : (1 / 2 : ℝ) < 1) hLo hHi (Δ := Δ ω)
    rw [← hstep] at hshrink
    have hinner :
        2 * ⟪Δ ω, prop1RemQ k ω - !₂[1]⟫_ℝ = -prop1RemD k ω - C ω * (prop1RemXi k ω 0) := by
      simp [PiLp.inner_apply, exogenousModel_apply, prop1RemH, Δ, prop1RemD, C,
        EuclideanSpace.real_norm_sq_eq]
      ring
    have hΔnorm : 5 * ‖Δ ω‖ ^ 2 ≤ 245 * prop1RemGamma (k + 1) ^ 2 := by
      have hq2 : |prop1RemQ k ω 0| ≤ 2 := abs_le.mpr ⟨hq_ge, hq_le⟩
      have hxi1 : |prop1RemXi k ω 0| = 1 := by
        simp only [prop1RemXi, prop1RemXiFun, Matrix.cons_val_zero]; cases ω k <;> norm_num
      have hv_bd : |1 - (prop1RemQ k ω 0 + prop1RemXi k ω 0 * prop1RemQ k ω 0 ^ 2)| ≤ 7 := by
        have h1 := abs_sub (1 : ℝ) (prop1RemQ k ω 0 + prop1RemXi k ω 0 * prop1RemQ k ω 0 ^ 2)
        have h2 := abs_add_le (prop1RemQ k ω 0) (prop1RemXi k ω 0 * prop1RemQ k ω 0 ^ 2)
        rw [abs_one] at h1; rw [abs_mul, hxi1, one_mul, abs_pow] at h2
        nlinarith [abs_nonneg (prop1RemQ k ω 0)]
      have hΔ_sq : ‖Δ ω‖ ^ 2 ≤ prop1RemGamma (k + 1) ^ 2 * 49 := by
        simp only [Δ, EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
          Fin.isValue, Finset.sum_singleton, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
          exogenousModel_apply, prop1RemH, zero_add, Matrix.cons_val_zero, mul_pow]
        rw [← sq_abs (1 - (prop1RemQ k ω 0 + prop1RemXi k ω 0 * prop1RemQ k ω 0 ^ 2))]
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [abs_nonneg (1 - (prop1RemQ k ω 0 +
            prop1RemXi k ω 0 * prop1RemQ k ω 0 ^ 2))]) (sq_nonneg _)
      linarith
    rw [show (1 + 2 / (1 - (1 / 2 : ℝ))) = 5 by norm_num, hinner] at hshrink
    change prop1RemV (k + 1) ω ≤ _; dsimp only [prop1RemV]; linarith
  have hptZ : ∀ ω, prop1RemZ (k + 1) ω ≤ prop1RemZ k ω - C ω * (prop1RemXi k ω 0) := fun ω ↦ by
    have hA_succ : prop1RemA (k + 1) ω = prop1RemA k ω + prop1RemD k ω := by
      simp only [prop1RemA, Finset.sum_range_succ]
    have hB_succ : prop1RemB (k + 1) = prop1RemB k + 245 * prop1RemGamma (k + 1) ^ 2 := by
      simp only [prop1RemB, Finset.sum_range_succ]
    have hV_le := hpt ω
    dsimp only [prop1RemZ]
    rw [hA_succ, hB_succ]
    linarith
  have hC_meas : StronglyMeasurable[preFiltration Bool k] C :=
    ((((PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0 :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous).comp_stronglyMeasurable
      (stronglyAdapted_prop1RemQ k)).pow 2 |>.const_mul (2 * prop1RemGamma (k + 1))).mul
      ((((PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0 :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous).comp_stronglyMeasurable
        (stronglyAdapted_prop1RemQ k)).sub stronglyMeasurable_const)
  have hC_bd : ∀ ω, ‖C ω‖ ≤ 24 * prop1RemGamma (k + 1) := fun ω ↦ by
    have hq0 := (mem_reactivePowerBox_iff.mp (prop1RemQ_mem_box k ω)) 0
    have hq2 : |prop1RemQ k ω 0| ≤ 2 :=
      abs_le.mpr ⟨by simpa using hq0.1, by simpa using hq0.2⟩
    have hγ0 : 0 ≤ prop1RemGamma (k + 1) := by dsimp [prop1RemGamma]; positivity
    have h1 : |prop1RemQ k ω 0 - 1| ≤ 3 :=
      (abs_sub (prop1RemQ k ω 0) 1).trans (by rw [abs_one]; linarith)
    rw [Real.norm_eq_abs]; dsimp only [C]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      abs_of_nonneg hγ0, abs_pow, sq_abs]
    have hsq : prop1RemQ k ω 0 ^ 2 ≤ 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (prop1RemQ k ω 0)]
    nlinarith [mul_nonneg hγ0 (sq_nonneg (prop1RemQ k ω 0))]
  have hxi0_int : Integrable (fun ω ↦ prop1RemXi k ω 0) μ :=
    Integrable.of_bound ((@Measurable.of_discrete Bool ℝ ⊤ _ _
      (fun b ↦ prop1RemXiFun b 0)).comp (measurable_pi_apply k)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        simp only [Real.norm_eq_abs, prop1RemXi, prop1RemXiFun, Matrix.cons_val_zero]
        cases ω k <;> norm_num)
  have hxi0_cond : μ[fun ω ↦ prop1RemXi k ω 0 | preFiltration Bool k] =ᵐ[μ] 0 := by
    have hint : ∫ b, prop1RemXiFun b 0 ∂fairCoinMeasure = 0 := by
      rw [integral_fairCoinMeasure]; simp [prop1RemXiFun]
    have hcond := condExp_eval_preFiltration_bool_ae_eq
      (@Measurable.of_discrete Bool ℝ ⊤ _ _ (fun b ↦ prop1RemXiFun b 0)).stronglyMeasurable k
    rw [hint] at hcond; exact hcond
  have hCxi_int : Integrable (fun ω ↦ C ω * prop1RemXi k ω 0) μ :=
    hxi0_int.bdd_mul ((hC_meas.mono ((preFiltration Bool).le k)).aestronglyMeasurable)
      (ae_of_all _ hC_bd)
  have hCxi_cond : μ[fun ω ↦ C ω * prop1RemXi k ω 0 | preFiltration Bool k] =ᵐ[μ] 0 := by
    have hpull := condExp_stronglyMeasurable_mul_of_bound ((preFiltration Bool).le k)
      hC_meas hxi0_int (24 * prop1RemGamma (k + 1)) (ae_of_all _ hC_bd)
    filter_upwards [hpull, hxi0_cond] with ω h1 h2
    simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
    change μ[C * fun ω ↦ prop1RemXi k ω 0 | preFiltration Bool k] ω = 0; rw [h1, h2, mul_zero]
  have hmono := condExp_mono (m := preFiltration Bool k) (hZ_int (k + 1))
    ((hZ_int k).sub hCxi_int) (ae_of_all _ hptZ)
  have h1 := condExp_sub (hZ_int k) hCxi_int (preFiltration Bool k)
  have h2 := condExp_of_stronglyMeasurable ((preFiltration Bool).le k) (hZ_adp k) (hZ_int k)
  filter_upwards [hmono, h1, hCxi_cond] with ω hω1 hω_sub hω_c
  change _ ≤ μ[prop1RemZ k - fun ω ↦ C ω * prop1RemXi k ω 0 | preFiltration Bool k] ω at hω1
  rw [hω_sub] at hω1; simp only [Pi.sub_apply, Pi.zero_apply] at hω1 hω_c
  rw [h2, hω_c, sub_zero] at hω1
  exact hω1

private lemma prop1Rem_ae_summable_and_exists_tendsto
    (hξ_sum : Summable (fun k ↦ 245 * prop1RemGamma (k + 1) ^ 2)) :
    (∀ᵐ ω ∂(Measure.infinitePi (fun _ ↦ fairCoinMeasure)),
      Summable (fun k ↦ 2 * prop1RemGamma (k + 1) * ‖prop1RemQ k ω - !₂[1]‖ ^ 2)) ∧
    (∀ᵐ ω ∂(Measure.infinitePi (fun _ ↦ fairCoinMeasure)),
      ∃ vlim ≥ 0, Tendsto (fun k ↦ ‖prop1RemQ k ω - !₂[1]‖ ^ 2) atTop (𝓝 vlim)) := by
  let μ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ ↦ fairCoinMeasure)
  have hprob_coin : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  have hprob_μ : IsProbabilityMeasure μ := inferInstance
  have hZ : Supermartingale prop1RemZ (preFiltration Bool) μ := prop1Rem_supermartingale
  let C_B : ℝ := ∑' j, 245 * prop1RemGamma (j + 1) ^ 2
  have hV_nn : ∀ k ω, 0 ≤ prop1RemV k ω := fun k ω ↦ sq_nonneg _
  have hD_nn : ∀ k ω, 0 ≤ prop1RemD k ω := fun k ω ↦
    mul_nonneg (mul_nonneg zero_le_two (by dsimp [prop1RemGamma]; positivity)) (sq_nonneg _)
  have hA_nn : ∀ k ω, 0 ≤ prop1RemA k ω := fun k ω ↦
    Finset.sum_nonneg fun j _ ↦ hD_nn j ω
  have hξ_nn : ∀ j, 0 ≤ 245 * prop1RemGamma (j + 1) ^ 2 := fun j ↦ by
    dsimp [prop1RemGamma]; positivity
  have hB_nn : ∀ k, 0 ≤ prop1RemB k := fun k ↦
    Finset.sum_nonneg fun j _ ↦ hξ_nn j
  have hB_le : ∀ k, prop1RemB k ≤ C_B := fun k ↦
    hξ_sum.sum_le_tsum (Finset.range k) fun j _ ↦ hξ_nn j
  have hZ0_eq : ∀ ω, prop1RemZ 0 ω = 0 := fun ω ↦ by
    simp [prop1RemZ, prop1RemV, prop1RemA, prop1RemB, prop1RemQ]
  have hZ_int_le : ∀ k, ∫ ω, prop1RemZ k ω ∂μ ≤ 0 := fun k ↦ by
    have hle := hZ.setIntegral_le (Nat.zero_le k) MeasurableSet.univ
    simp only [setIntegral_univ, hZ0_eq, integral_zero] at hle
    exact hle
  have hL1_le : ∀ k, eLpNorm ((-prop1RemZ) k) 1 μ ≤ ENNReal.ofReal (2 * C_B) := fun k ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm ((hZ.neg.integrable k).aestronglyMeasurable)]
    have hpt_abs :
        ∀ ω, ‖(-prop1RemZ) k ω‖ₑ ≤ ENNReal.ofReal (prop1RemZ k ω + 2 * prop1RemB k) :=
      fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs]
        apply ENNReal.ofReal_le_ofReal
        change |-(prop1RemZ k ω)| ≤ prop1RemZ k ω + 2 * prop1RemB k
        rw [abs_neg, abs_le]
        dsimp only [prop1RemZ]
        constructor <;> linarith [hV_nn k ω, hA_nn k ω, hB_nn k]
    have hadd_nn : 0 ≤ᵐ[μ] fun ω ↦ prop1RemZ k ω + 2 * prop1RemB k := ae_of_all _ fun ω ↦ by
      change 0 ≤ prop1RemZ k ω + 2 * prop1RemB k
      dsimp only [prop1RemZ]
      linarith [hV_nn k ω, hA_nn k ω, hB_nn k]
    have hadd_int : Integrable (fun ω ↦ prop1RemZ k ω + 2 * prop1RemB k) μ :=
      (hZ.integrable k).add (integrable_const _)
    refine (lintegral_mono hpt_abs).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hadd_int hadd_nn]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_add (hZ.integrable k) (integrable_const _), integral_const, probReal_univ,
      one_smul]
    linarith [hZ_int_le k, hB_le k]
  have hL1_bdd : ⨆ k, eLpNorm ((-prop1RemZ) k) 1 μ < ∞ :=
    lt_of_le_of_lt (iSup_le hL1_le) ENNReal.ofReal_lt_top
  have hZ_lim : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ prop1RemZ k ω) atTop
      (𝓝 (-((preFiltration Bool).limitProcess (-prop1RemZ) μ ω))) := by
    filter_upwards [hZ.neg.ae_tendsto_limitProcess hL1_bdd] with ω hω
    simpa only [Pi.neg_apply, neg_neg] using hω.neg
  have hB_lim : Tendsto prop1RemB atTop (𝓝 C_B) := hξ_sum.tendsto_sum_tsum_nat
  have hVA_lim : ∀ᵐ ω ∂μ, ∃ L, Tendsto (fun k ↦ prop1RemV k ω + prop1RemA k ω) atTop (𝓝 L) := by
    filter_upwards [hZ_lim] with ω hω
    refine ⟨-((preFiltration Bool).limitProcess (-prop1RemZ) μ ω) + C_B, ?_⟩
    have heq : (fun k ↦ prop1RemV k ω + prop1RemA k ω) = fun k ↦ prop1RemZ k ω + prop1RemB k := by
      ext k; simp [prop1RemZ]
    rw [heq]
    exact hω.add hB_lim
  have hboth : ∀ᵐ ω ∂μ, Summable (fun k ↦ prop1RemD k ω) ∧
      ∃ vlim ≥ 0, Tendsto (fun k ↦ prop1RemV k ω) atTop (𝓝 vlim) := by
    filter_upwards [hVA_lim] with ω ⟨L, hL⟩
    obtain ⟨M, hM⟩ := hL.bddAbove_range
    have hD_sum : Summable (fun k ↦ prop1RemD k ω) :=
      summable_of_sum_range_le (fun j ↦ hD_nn j ω) fun k ↦ by
        have hMk : prop1RemV k ω + prop1RemA k ω ≤ M := hM ⟨k, rfl⟩
        change prop1RemA k ω ≤ M
        linarith [hV_nn k ω]
    have hA_lim : Tendsto (fun k ↦ prop1RemA k ω) atTop (𝓝 (∑' k, prop1RemD k ω)) :=
      hD_sum.tendsto_sum_tsum_nat
    have hV_lim : Tendsto (fun k ↦ prop1RemV k ω) atTop (𝓝 (L - ∑' k, prop1RemD k ω)) := by
      have heq : (fun k ↦ prop1RemV k ω) =
          fun k ↦ (prop1RemV k ω + prop1RemA k ω) - prop1RemA k ω := by
        ext k; ring
      rw [heq]
      exact hL.sub hA_lim
    exact ⟨hD_sum, L - ∑' k, prop1RemD k ω,
      ge_of_tendsto hV_lim (Filter.Eventually.of_forall fun k ↦ hV_nn k ω), hV_lim⟩
  exact ⟨hboth.mono fun _ h ↦ h.1, hboth.mono fun _ h ↦ h.2⟩

/-! ### 3. Main Nonlinear Remainder Counterexample Theorem -/

/-- **Proposition 1 nonlinear remainder counterexample**: even when `h` is `C^∞`, `h q₀ w₀ = vStar`,
the box `[l, u]` is constant, `γ_{k+1}` is Robbins–Monro, `Shat_k = Sφ` is exact, `ξ_k` are i.i.d.
zero-mean bounded-variance disturbances, and the Taylor remainder `η_k` satisfies both
`E[η_k | 𝒢_k] = 0` (`E[η_k] = 0`) and `E[‖η_k‖^2] ≤ 9`, the online feedback trajectory `q_k`
converges almost surely to `!₂[1]` while `!₂[1]` does not minimize `voltageRegObj`. -/
theorem exists_prop1_nonlinear_remainder_counterexample :
    ∃ (h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (Sφ Sw : Matrix (Fin 1) (Fin 1) ℝ)
      (w₀ q₀ vStar μc l u : EuclideanSpace ℝ (Fin 1)) (a₂ : ℝ) (γ : ℕ → ℝ)
      (μ : Measure (ℕ → Bool)) (ℱ 𝒢 : Filtration ℕ MeasurableSpace.pi)
      (ξ q v η ηLo ηHi : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1))
      (Shat : ℕ → (ℕ → Bool) → Matrix (Fin 1) (Fin 1) ℝ),
      ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ h p.1 p.2) ∧
      exogenousModel h w₀ q₀ 0 = vStar ∧
      HasFDerivAt (fun q' ↦ h q' w₀) Sφ.toEuclideanLin.toContinuousLinearMap q₀ ∧
      HasFDerivAt (fun w' ↦ h q₀ w') Sw.toEuclideanLin.toContinuousLinearMap w₀ ∧
      μc = vStar - Sφ.toEuclideanLin q₀ ∧
      (∀ i, 0 < vStar i) ∧ 0 < a₂ ∧ a₂ < 1 ∧ IsProbabilityMeasure μ ∧
      (∀ k, 0 < γ (k + 1)) ∧ IsRobbinsMonroStepSize (fun k ↦ γ (k + 1)) ∧
      iIndepFun ξ μ ∧ (∀ k, Measure.map (ξ k) μ = Measure.map (ξ 0) μ) ∧
      q 0 = (fun _ ↦ q₀) ∧ StronglyAdapted 𝒢 q ∧ StronglyAdapted ℱ q ∧ StronglyAdapted ℱ v ∧
      (∀ k ω, q k ω ∈ reactivePowerBox l u) ∧
      (∀ k ω, v k ω = exogenousModel h w₀ (q k ω) (ξ k ω)) ∧
      (∀ k ω, v k ω = linearVoltageMap Sφ Sw μc (q k ω) (ξ k ω) + η k ω) ∧
      (∀ k ω i, 0 < ηLo (k + 1) ω i ∧ ηLo (k + 1) ω i < a₂ * |l i - q k ω i|) ∧
      (∀ k ω i, 0 < ηHi (k + 1) ω i ∧ ηHi (k + 1) ω i < a₂ * |u i - q k ω i|) ∧
      (∀ k ω, q (k + 1) ω =
        onlineFeedbackNext true (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
          (ηLo (k + 1) ω) (ηHi (k + 1) ω) 0 0) ∧
      (∀ k, MemLp (ξ k) 2 μ ∧ μ[ξ k | 𝒢 k] =ᵐ[μ] 0 ∧ ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ ≤ 1) ∧
      (∀ k, MemLp (η k) 2 μ ∧ μ[η k | 𝒢 k] =ᵐ[μ] 0 ∧ ∫ ω, η k ω ∂μ = 0 ∧
        ∫ ω, ‖η k ω‖ ^ 2 ∂μ ≤ 9) ∧
      (∀ k, 𝒢 k ≤ ℱ k) ∧
      (∀ k, MemLp (fun ω ↦ Shat k ω - Sφ) 2 μ ∧ (μ[Shat k | ℱ k] =ᵐ[μ] fun _ ↦ Sφ) ∧
        μ[fun ω ↦ ‖Shat k ω - Sφ‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ 0) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ q k ω) atTop (𝓝 !₂[1])) ∧
      (!₂[1] : EuclideanSpace ℝ (Fin 1)) ∉
        optimalSetpointSet (voltageRegObj μ vStar (exogenousModel h w₀) (ξ 0)) l u ∧
      (∀ᵐ ω ∂μ, ¬ ∃ qStar ∈ optimalSetpointSet
        (voltageRegObj μ vStar (exogenousModel h w₀) (ξ 0)) l u,
        Tendsto (fun k ↦ q k ω) atTop (𝓝 qStar)) := by
  let μ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ ↦ fairCoinMeasure)
  let Sφ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Sw : Matrix (Fin 1) (Fin 1) ℝ := 1
  let w₀ : EuclideanSpace ℝ (Fin 1) := !₂[0]
  let q₀ : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let vStar : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let μc : EuclideanSpace ℝ (Fin 1) := 0
  let l : EuclideanSpace ℝ (Fin 1) := !₂[-2]
  let u : EuclideanSpace ℝ (Fin 1) := !₂[2]
  let ℱ : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) :=
    Filtration.piLE (X := fun _ : ℕ ↦ Bool)
  let 𝒢 : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) := preFiltration Bool
  let v : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) :=
    fun k ω ↦ exogenousModel prop1RemH w₀ (prop1RemQ k ω) (prop1RemXi k ω)
  let η : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) :=
    fun k ω ↦ v k ω - linearVoltageMap Sφ Sw μc (prop1RemQ k ω) (prop1RemXi k ω)
  let ηLo : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) :=
    fun k ω ↦ if k = 0 then 0 else prop1RemEtaLo (prop1RemQ (k - 1) ω)
  let ηHi : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) :=
    fun k ω ↦ if k = 0 then 0 else prop1RemEtaHi (prop1RemQ (k - 1) ω)
  let Shat : ℕ → (ℕ → Bool) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ Sφ
  have hprob_coin : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  have hprob_μ : IsProbabilityMeasure μ := inferInstance
  have h0_eq : w₀ = (0 : EuclideanSpace ℝ (Fin 1)) := by ext i; fin_cases i; simp [w₀]
  have hrm : IsRobbinsMonroStepSize (fun k ↦ prop1RemGamma (k + 1)) := by
    have h1 := isRobbinsMonroStepSize_const_div_add_two (by norm_num : (0 : ℝ) < 1 / 4)
    rw [show (fun k ↦ prop1RemGamma (k + 1)) = fun k : ℕ ↦ (1 / 4 : ℝ) / ((k : ℝ) + 2) from
      funext fun k ↦ by dsimp [prop1RemGamma]; push_cast; field_simp; ring]
    exact h1
  have hxi_meas : Measurable prop1RemXiFun := @Measurable.of_discrete Bool _ ⊤ _ _ _
  have hxi_mem : ∀ k, MemLp (prop1RemXi k) 2 μ := fun k ↦
    MemLp.of_bound (hxi_meas.comp (measurable_pi_apply k)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by nlinarith [prop1RemXi_norm_sq k ω, norm_nonneg (prop1RemXi k ω)])
  have hq_adp_F : StronglyAdapted ℱ prop1RemQ :=
    fun k ↦ (stronglyAdapted_prop1RemQ k).mono (preFiltration_le_piLE Bool k)
  have hv_adp_F : StronglyAdapted ℱ v := by
    have hh_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        exogenousModel prop1RemH w₀ p.1 p.2) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          exogenousModel prop1RemH w₀ p.1 p.2) = fun p ↦ prop1RemH p.1 p.2 := by
        ext p i; fin_cases i; simp [exogenousModel_apply, prop1RemH, w₀]
      exact heq ▸ contDiff_prop1RemH.continuous
    intro k
    exact hh_cont.comp_stronglyMeasurable
      ((hq_adp_F k).prodMk (hxi_meas.comp (measurable_eval_piLE le_rfl)).stronglyMeasurable)
  have hxi_cond : ∀ k, μ[prop1RemXi k | 𝒢 k] =ᵐ[μ] 0 := fun k ↦ by
    have hm : ∫ b, prop1RemXiFun b ∂fairCoinMeasure = 0 := by
      rw [integral_fairCoinMeasure]; ext i; fin_cases i; simp [prop1RemXiFun]
    have hcond := condExp_eval_preFiltration_bool_ae_eq hxi_meas.stronglyMeasurable k
    rw [hm] at hcond; exact hcond
  have heta_cond : ∀ k, MemLp (η k) 2 μ ∧ μ[η k | 𝒢 k] =ᵐ[μ] 0 ∧ ∫ ω, η k ω ∂μ = 0 ∧
      ∫ ω, ‖η k ω‖ ^ 2 ∂μ ≤ 9 := by
    intro k
    have heta_eq : η k = (fun ω ↦ prop1RemQ k ω 0 ^ 2 - 1) • prop1RemXi k := by
      ext ω i; fin_cases i
      simp [η, v, exogenousModel_apply, linearVoltageMap_apply, prop1RemH,
        w₀, Sφ, Sw, μc, Matrix.toEuclideanLin]
      ring
    have hc_meas : StronglyMeasurable[𝒢 k] (fun ω ↦ prop1RemQ k ω 0 ^ 2 - 1) :=
      (((PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0 :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous).comp_stronglyMeasurable
        (stronglyAdapted_prop1RemQ k)).pow 2 |>.sub stronglyMeasurable_const
    have hxi_int : Integrable (prop1RemXi k) μ :=
      Integrable.of_bound (hxi_meas.comp (measurable_pi_apply k)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by nlinarith [prop1RemXi_norm_sq k ω, norm_nonneg (prop1RemXi k ω)])
    have hc_bd : ∀ ω, ‖prop1RemQ k ω 0 ^ 2 - 1‖ ≤ 3 := fun ω ↦ by
      have hq0 := (mem_reactivePowerBox_iff.mp (prop1RemQ_mem_box k ω)) 0
      have hq2 : |prop1RemQ k ω 0| ≤ 2 := abs_le.mpr ⟨by simpa using hq0.1, by simpa using hq0.2⟩
      rw [Real.norm_eq_abs, abs_le]
      have hsq : prop1RemQ k ω 0 ^ 2 ≤ 4 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (prop1RemQ k ω 0)]
      constructor <;> nlinarith [sq_nonneg (prop1RemQ k ω 0)]
    have hsmul_int : Integrable ((fun ω ↦ prop1RemQ k ω 0 ^ 2 - 1) • prop1RemXi k) μ :=
      hxi_int.bdd_smul 3 ((hc_meas.mono (𝒢.le k)).aestronglyMeasurable) (ae_of_all _ hc_bd)
    have heta_int : Integrable (η k) μ := by rw [heta_eq]; exact hsmul_int
    have hcond : μ[η k | 𝒢 k] =ᵐ[μ] 0 := by
      rw [heta_eq]
      have hpull := condExp_smul_of_aestronglyMeasurable_left (m := 𝒢 k)
        hc_meas.aestronglyMeasurable hsmul_int hxi_int
      filter_upwards [hpull, hxi_cond k] with ω h1 h2
      simp only [Pi.zero_apply] at h2 ⊢
      change μ[(fun ω ↦ prop1RemQ k ω 0 ^ 2 - 1) • prop1RemXi k | 𝒢 k] ω = 0
      rw [h1]; change (prop1RemQ k ω 0 ^ 2 - 1) • μ[prop1RemXi k | 𝒢 k] ω = 0; rw [h2, smul_zero]
    have hpt : ∀ ω, ‖η k ω‖ ^ 2 ≤ 9 := fun ω ↦ by
      have heta_ω : η k ω = (prop1RemQ k ω 0 ^ 2 - 1) • prop1RemXi k ω := congrFun heta_eq ω
      rw [heta_ω, norm_smul, mul_pow, prop1RemXi_norm_sq, mul_one, Real.norm_eq_abs]
      have hcb := hc_bd ω; rw [Real.norm_eq_abs] at hcb
      nlinarith [abs_nonneg (prop1RemQ k ω 0 ^ 2 - 1)]
    have heta_mem : MemLp (η k) 2 μ :=
      MemLp.of_bound heta_int.aestronglyMeasurable 3
        (ae_of_all _ fun ω ↦ by nlinarith [hpt ω, norm_nonneg (η k ω)])
    have heta_sq_int : Integrable (fun ω ↦ ‖η k ω‖ ^ 2) μ :=
      Integrable.of_bound ((heta_int.aestronglyMeasurable.norm).pow 2) 9
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
    exact ⟨heta_mem, hcond, by rw [← integral_condExp (𝒢.le k), integral_congr_ae hcond]; simp,
      (integral_mono heta_sq_int (integrable_const _) hpt).trans_eq (by simp)⟩
  have hq_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ prop1RemQ k ω) atTop (𝓝 !₂[1]) := by
    obtain ⟨hD_sum, hV_lim⟩ :=
      prop1Rem_ae_summable_and_exists_tendsto (hrm.summable_sq.mul_left 245)
    filter_upwards [hD_sum, hV_lim] with ω hD_ω ⟨vlim, hvlim_nn, hvlim⟩
    have hv0 : vlim = 0 := by
      by_contra hne
      have hv_pos : 0 < vlim := lt_of_le_of_ne hvlim_nn (Ne.symm hne)
      obtain ⟨N, hN⟩ :=
        (hvlim.eventually (lt_mem_nhds (by linarith : vlim / 2 < vlim))).exists_forall_of_atTop
      have hcomp : Summable (fun k ↦ vlim * prop1RemGamma (k + 1)) :=
        (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le
          (fun _ ↦ mul_nonneg hvlim_nn (by dsimp [prop1RemGamma]; positivity))
          (fun m ↦ by
            have hle := (hN (m + N) (Nat.le_add_left N m)).le
            have hγ0 : 0 ≤ prop1RemGamma (m + N + 1) := by dsimp [prop1RemGamma]; positivity
            nlinarith)
          ((summable_nat_add_iff N).mpr hD_ω))
      exact hrm.not_summable ((summable_mul_left_iff hv_pos.ne').mp hcomp)
    rw [hv0] at hvlim
    have hnorm0 : Tendsto (fun k ↦ ‖prop1RemQ k ω - !₂[1]‖) atTop (𝓝 0) :=
      ((Real.continuous_sqrt.tendsto 0).comp hvlim |>.congr
        fun k ↦ Real.sqrt_sq (norm_nonneg _)).trans_eq (by simp)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0
  have hobj_eval : ∀ q : EuclideanSpace ℝ (Fin 1),
      voltageRegObj μ vStar (exogenousModel prop1RemH w₀) (prop1RemXi 0) q =
        (1 / 2 : ℝ) * ((1 - q 0) ^ 2 + q 0 ^ 4) := by
    intro q; rw [voltageRegObj_apply]
    let g : Bool → ℝ := fun b ↦ (1 - (q 0 + (if b then (1 : ℝ) else -1) * q 0 ^ 2)) ^ 2
    have hcomp : (fun ω : ℕ → Bool ↦ ‖vStar - exogenousModel prop1RemH w₀ q (prop1RemXi 0 ω)‖ ^ 2) =
        fun ω ↦ g (ω 0) := by
      ext ω; simp [g, EuclideanSpace.real_norm_sq_eq, exogenousModel_apply, prop1RemH, vStar, w₀,
        prop1RemXi, prop1RemXiFun]
    have hint_eq :
        ∫ ω, ‖vStar - exogenousModel prop1RemH w₀ q (prop1RemXi 0 ω)‖ ^ 2 ∂μ =
          ∫ b, g b ∂fairCoinMeasure := by
      rw [hcomp]
      calc ∫ ω, g (ω 0) ∂μ
          = ∫ b, g b ∂(Measure.map (fun ω : ℕ → Bool ↦ ω 0) μ) :=
            (integral_map (measurable_pi_apply (a := 0)).aemeasurable
              (@Measurable.of_discrete Bool _ ⊤ _ _ g).aestronglyMeasurable).symm
        _ = ∫ b, g b ∂fairCoinMeasure := by
            rw [Measure.infinitePi_map_eval (fun _ ↦ fairCoinMeasure) 0]
    rw [hint_eq, integral_fairCoinMeasure]; dsimp [g]; norm_num; ring
  have h1_not_opt : (!₂[1] : EuclideanSpace ℝ (Fin 1)) ∉ optimalSetpointSet
      (voltageRegObj μ vStar (exogenousModel prop1RemH w₀) (prop1RemXi 0)) l u := by
    intro hmem
    have h35 : (!₂[3 / 5] : EuclideanSpace ℝ (Fin 1)) ∈ reactivePowerBox l u := by
      rw [mem_reactivePowerBox_iff]; intro i; fin_cases i; norm_num [l, u]
    have hle := (mem_optimalSetpointSet_iff.mp hmem).2 (!₂[3 / 5]) h35
    rw [hobj_eval, hobj_eval] at hle; norm_num at hle
  refine ⟨prop1RemH, Sφ, Sw, w₀, q₀, vStar, μc, l, u, (1 / 2 : ℝ), prop1RemGamma,
    μ, ℱ, 𝒢, prop1RemXi, prop1RemQ, v, η, ηLo, ηHi, Shat, contDiff_prop1RemH,
    by ext i; fin_cases i; simp [exogenousModel_apply, prop1RemH, w₀, q₀, vStar],
    by
      have heq : (fun q : EuclideanSpace ℝ (Fin 1) ↦ prop1RemH q w₀) = id := by
        ext q i; fin_cases i; simp [prop1RemH, w₀]
      have hid : Sφ.toEuclideanLin.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
        ext x i; fin_cases i; simp [Sφ, Matrix.toEuclideanLin]
      rw [heq, hid]; exact hasFDerivAt_id _,
    by
      have heq : (fun w : EuclideanSpace ℝ (Fin 1) ↦ prop1RemH q₀ w) = fun w ↦ (!₂[1]) + w := by
        ext w i; fin_cases i; simp [prop1RemH, q₀]
      have hid : Sw.toEuclideanLin.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
        ext x i; fin_cases i; simp [Sw, Matrix.toEuclideanLin]
      rw [heq, hid]; exact (hasFDerivAt_id _).const_add _,
    by ext i; fin_cases i; simp [μc, vStar, Sφ, q₀, Matrix.toEuclideanLin],
    fun i ↦ by fin_cases i; norm_num [vStar],
    by norm_num, by norm_num, hprob_μ,
    fun k ↦ by dsimp [prop1RemGamma]; positivity, hrm,
    iIndepFun_infinitePi (P := fun _ ↦ fairCoinMeasure) (X := fun _ ↦ prop1RemXiFun)
      (fun _ ↦ hxi_meas),
    fun k ↦ by
      have hcomp : ∀ j, prop1RemXi j = prop1RemXiFun ∘ (fun ω : ℕ → Bool ↦ ω j) := fun _ ↦ rfl
      rw [hcomp k, hcomp 0, ← Measure.map_map hxi_meas (measurable_pi_apply k),
        ← Measure.map_map hxi_meas (measurable_pi_apply 0),
        Measure.infinitePi_map_eval (fun _ ↦ fairCoinMeasure) k,
        Measure.infinitePi_map_eval (fun _ ↦ fairCoinMeasure) 0],
    rfl, stronglyAdapted_prop1RemQ, hq_adp_F, hv_adp_F, prop1RemQ_mem_box, fun _ _ ↦ rfl,
    fun k ω ↦ by simp [η],
    fun k ω i ↦ (prop1Rem_eta_strict_bounds k ω).1 i,
    fun k ω i ↦ (prop1Rem_eta_strict_bounds k ω).2 i,
    fun k ω ↦ by
      simp only [prop1RemQ, Shat, Sφ, v, ηLo, ηHi, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, Nat.add_sub_cancel, h0_eq]
      rfl,
    fun k ↦ ⟨hxi_mem k, hxi_cond k, by simp [prop1RemXi_norm_sq]⟩, heta_cond,
    fun k ↦ preFiltration_le_piLE Bool k,
    fun k ↦ ⟨by
        rw [show (fun ω ↦ Shat k ω - Sφ) = 0 from funext fun _ ↦ sub_self Sφ]
        exact MemLp.zero,
      EventuallyEq.of_eq (condExp_const (ℱ.le k) Sφ),
      (EventuallyEq.of_eq (by
        rw [show (fun ω ↦ ‖Shat k ω - Sφ‖ ^ 2) = fun _ ↦ (0 : ℝ) from by ext ω; simp [Shat]]
        exact condExp_const (ℱ.le k) (0 : ℝ))).le⟩,
    hq_tendsto, h1_not_opt, ?_⟩
  filter_upwards [hq_tendsto] with ω hω ⟨qStar, hqStar, hlim⟩
  exact h1_not_opt ((tendsto_nhds_unique hlim hω) ▸ hqStar)

end Papers.arxiv_2303_08164

end
