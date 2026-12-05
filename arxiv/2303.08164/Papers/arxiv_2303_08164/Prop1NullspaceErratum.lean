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
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted
public import Papers.arxiv_2303_08164.ProblemFormulation
public import Papers.arxiv_2303_08164.Prop1MseErratumMeasure
public import Papers.arxiv_2303_08164.StepErrorDecomposition

import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Proposition 1 Unbounded Null-Space Perturbation Counterexample

Machine-checked counterexample to Proposition 1 (`\label{prop:convergence_results}`, lines 465–537)
of Domínguez-García, Zholbaryssov, Amuda, and Ajala (`arXiv:2303.08164v1`) when the Modification M3
null-space excitation amplitude bound `b_{k+1}` is not required to satisfy
`\sum_k \gamma_{k+1}^2 \mathrm{E}[\|\alpha_{k+1} \nu_{k+1}\|^2] < \infty` and the null-space
direction `\nu_{k+1}` lies in `\mathrm{Null}(\widehat{S}_k)`.

## Main declarations

- `Papers.arxiv_2303_08164.exists_prop1_unbounded_nullspace_counterexample`: exhibits a 2-bus,
  2-DER linear power-flow model (`Sφ = I`, `Sw = 0`, `μc = !₂[1, 1]`, `vStar = !₂[1, 1]`,
  `q₀ = 0`, `l = !₂[-1, -1]`, `u = !₂[1, 1]`) with unbiased bounded-variance sensitivity estimates
  `Shat_k`, Robbins–Monro step sizes `γ_{k+1} = 1 / (8 * (k + 2))`, strictly positive Modification
  M2 shrinkage margins (`a₂ = 1 / 2`), and conditional uniform null-space excitations
  `α_{k+1} ~ U(-b_{k+1}, b_{k+1})` satisfying all Modification M3 box constraints, such that the
  trajectory fails almost surely to converge to any optimal setpoint.

## Source correspondence

Anchored to `ACC_2023_Extended_Voltage_control.tex` (`v1`):
Section VI (`\label{prop:convergence_results}`, lines 465–537; Modification M2, lines 356–361;
Modification M3, lines 376–385; eq (31)).

## Formalization notes

- **Unbounded null-space excitation `b_k`**: Proposition 1 omits a summability bound ensuring
  `\sum_k \gamma_{k+1}^2 \mathrm{E}[\|\alpha_{k+1} \nu_{k+1}\|^2] < \infty`, and eq (31) writes
  `\nu_k \in \mathrm{Null}(\widehat{S}_k)` while Modification M3 at step `k + 1` acts with
  `\widehat{S}_k`. Choosing `b_{k+1} = (2 \gamma_{k+1})^{-1}` whenever `\|q_k\| \le 1/4` and
  shrunk-box margins `(1 / 8) * |\Delta q_k|` (`a₂ = 1 / 2`) keeps `q_k` strictly inside `(-1, 1)^2`
  and `q_k \pm \gamma_{k+1} b_{k+1} \nu_{k+1}` inside `[l, u]` while preventing almost-sure
  convergence to the unique optimal setpoint `!₂[0, 0]`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2303_08164

/-! ### 1. Conditional Expectation and Step-Size Helpers -/

section Helpers

private lemma condExp_eval_preFiltration_general_ae_eq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (ν : Measure α)
    [IsProbabilityMeasure ν] {g : α → E} (hg : StronglyMeasurable g) (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ ν))[fun ω ↦ g (ω k) | preFiltration α k] =ᵐ[
      Measure.infinitePi (fun _ : ℕ ↦ ν)] fun _ ↦ ∫ x, g x ∂ν := by
  have hindep : Indep (MeasurableSpace.comap (fun ω : ℕ → α ↦ ω k) inferInstance)
      (preFiltration α k) (Measure.infinitePi (fun _ : ℕ ↦ ν)) := by
    cases k with
    | zero =>
      rw [preFiltration_zero]
      exact indep_bot_right _
    | succ m =>
      have hind := iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ x ↦ x)
        (fun _ ↦ measurable_id)
      have hdisj : Disjoint ({m + 1} : Set ℕ) (Set.Iic m) := by
        simp only [Set.disjoint_singleton_left, Set.mem_Iic]; omega
      have hsup := indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hind hdisj
      rw [iSup_singleton, ← piLE_eq_iSup] at hsup
      rw [preFiltration_succ]
      exact hsup
  have hcond := condExp_indep_eq (measurable_pi_apply k).comap_le ((preFiltration α).le k)
    (hg.comp_measurable (measurable_iff_comap_le.mpr le_rfl)) hindep
  have hint : ∫ ω, g (ω k) ∂(Measure.infinitePi fun _ ↦ ν) = ∫ x, g x ∂ν := by
    calc ∫ ω, g (ω k) ∂(Measure.infinitePi fun _ ↦ ν)
        = ∫ x, g x ∂(Measure.map (fun ω : ℕ → α ↦ ω k) (Measure.infinitePi fun _ ↦ ν)) :=
            (integral_map (measurable_pi_apply k).aemeasurable
              ((Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) k).symm ▸
                hg.aestronglyMeasurable)).symm
      _ = ∫ x, g x ∂ν := by rw [Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) k]
  exact hcond.trans (EventuallyEq.of_eq (funext fun _ ↦ hint))

private lemma isRobbinsMonroStepSize_const_div_add_two {c : ℝ} (hc : 0 < c) :
    IsRobbinsMonroStepSize (fun k : ℕ ↦ c / ((k : ℝ) + 2)) := by
  have hrm := (isRobbinsMonroStepSize_one_div_succ.shift 1).const_mul hc
  rw [isRobbinsMonroStepSize_iff]; refine ⟨fun k ↦ by positivity, ?_, ?_⟩
  · exact (show (fun k : ℕ ↦ c / ((k : ℝ) + 2)) = fun k ↦ c * (1 / (((k + 1 : ℕ) : ℝ) + 1)) from
      funext fun k ↦ by push_cast; ring) ▸ hrm.not_summable
  · exact (show (fun k : ℕ ↦ (c / ((k : ℝ) + 2)) ^ 2) =
      fun k ↦ (c * (1 / (((k + 1 : ℕ) : ℝ) + 1))) ^ 2 from
      funext fun k ↦ by push_cast; ring) ▸ hrm.summable_sq

end Helpers

/-! ### 2. Counterexample: Proposition 1 with Unbounded Null-Space Perturbation -/

section Prop1UnboundedNullSpace

private noncomputable def unifIntervalMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)

private lemma isProbabilityMeasure_unifIntervalMeasure :
    IsProbabilityMeasure unifIntervalMeasure := by
  refine ⟨?_⟩
  rw [unifIntervalMeasure, smul_apply, Measure.restrict_apply .univ, Set.univ_inter,
    Real.volume_Icc, smul_eq_mul, one_div]
  norm_num [ENNReal.ofReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma unifIntervalMeasure_abs_ge_half :
    unifIntervalMeasure {x : ℝ | (1 / 2 : ℝ) ≤ |x|} = 1 / 2 := by
  have hun : {x : ℝ | (1 / 2 : ℝ) ≤ |x|} ∩ Set.Icc (-1 : ℝ) 1 =
      Set.Icc (-1 : ℝ) (-1 / 2) ∪ Set.Icc (1 / 2 : ℝ) 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_union, le_abs]
    constructor
    · rintro ⟨h1 | h1, h2, h3⟩
      · exact Or.inr ⟨h1, h3⟩
      · exact Or.inl ⟨h2, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inr (by linarith), h1, by linarith⟩
      · exact ⟨Or.inl h1, by linarith, h2⟩
  have hdisj : Disjoint (Set.Icc (-1 : ℝ) (-1 / 2)) (Set.Icc (1 / 2 : ℝ) 1) := by
    rw [Set.disjoint_iff]; intro x ⟨h1, h2⟩; linarith [h1.2, h2.1]
  rw [unifIntervalMeasure, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Icc, hun, measure_union hdisj measurableSet_Icc,
    Real.volume_Icc, Real.volume_Icc]
  norm_num; rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private noncomputable def unitClamp (x : ℝ) : ℝ := max (min x 1) (-1)

private lemma unitClamp_ae_eq_id : unitClamp =ᵐ[unifIntervalMeasure] id := by
  have hnull : unifIntervalMeasure (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
    rw [unifIntervalMeasure, smul_apply, Measure.restrict_apply' measurableSet_Icc,
      Set.compl_inter_self, measure_empty, smul_zero]
  refine measure_mono_null (fun x hx ↦ ?_) hnull
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Icc] at hx ⊢
  rintro ⟨h1, h2⟩; exact hx (by simp [unitClamp, min_eq_left h2, max_eq_left h1])

private lemma abs_unitClamp_le_one (x : ℝ) : |unitClamp x| ≤ 1 :=
  abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (by norm_num)⟩

private lemma abs_unitClamp_ge_half_iff (x : ℝ) :
    (1 / 2 : ℝ) ≤ |unitClamp x| ↔ (1 / 2 : ℝ) ≤ |x| := by
  simp only [unitClamp, le_abs]
  constructor
  · rintro (h | h)
    · rcases le_max_iff.mp h with h1 | h1
      · exact Or.inl (h1.trans (min_le_left _ _))
      · norm_num at h1
    · rcases min_le_iff.mp (by linarith [le_max_left (min x 1) (-1)] : min x 1 ≤ -(1 / 2)) with
        h1 | h1
      · exact Or.inr (by linarith)
      · norm_num at h1
  · rintro (h | h)
    · exact Or.inl (le_trans (le_min h (by norm_num)) (le_max_left _ _))
    · exact Or.inr (by
        linarith [max_le ((min_le_left x 1).trans (by linarith)) (by norm_num : (-1 : ℝ) ≤ -1 / 2)])

private lemma integral_unitClamp_eq_zero : ∫ x, unitClamp x ∂unifIntervalMeasure = 0 := by
  have hmap : Measure.map Neg.neg unifIntervalMeasure = unifIntervalMeasure := by
    rw [unifIntervalMeasure, Measure.map_smul _ measurable_neg.aemeasurable]; congr 1
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
      ext x; simp only [Set.mem_preimage, Set.mem_Icc]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    conv_lhs => rw [← hpre]
    rw [← Measure.restrict_map measurable_neg measurableSet_Icc, Measure.map_neg_eq_self volume]
  have hid : ∫ x, x ∂unifIntervalMeasure = 0 := by
    have hint : ∫ x, x ∂unifIntervalMeasure = ∫ x, -x ∂unifIntervalMeasure := by
      conv_lhs => rw [← hmap]
      exact integral_map measurable_neg.aemeasurable aestronglyMeasurable_id
    have hneg : ∫ x, -x ∂unifIntervalMeasure = - ∫ x, x ∂unifIntervalMeasure := integral_neg _
    linarith
  rwa [integral_congr_ae unitClamp_ae_eq_id]

private noncomputable def prop1NullPairMeasure : Measure (Bool × ℝ) :=
  fairCoinMeasure.prod unifIntervalMeasure
private noncomputable def prop1NullGamma (k : ℕ) : ℝ := 1 / (8 * ((k : ℝ) + 1))
private noncomputable def prop1NullShatFun (b : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  if b then Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 0
  else Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 2 else 0
private noncomputable def prop1NullShat (k : ℕ) (ω : ℕ → Bool × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  prop1NullShatFun (ω k).1
private noncomputable def prop1NullNuFun (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if b then !₂[0, 1] else !₂[1, 0]
private noncomputable def prop1NullNu (k : ℕ) (ω : ℕ → Bool × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  prop1NullNuFun (ω (k - 1)).1
private noncomputable def prop1NullEtaLo (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 / 8 : ℝ) * |(-1 : ℝ) - q 0|, (1 / 8 : ℝ) * |(-1 : ℝ) - q 1|]
private noncomputable def prop1NullEtaHi (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 / 8 : ℝ) * |(1 : ℝ) - q 0|, (1 / 8 : ℝ) * |(1 : ℝ) - q 1|]
private noncomputable def prop1NullStep (γ : ℝ) (Shat : Matrix (Fin 2) (Fin 2) ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (p : Bool × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let b : ℝ := if ‖q‖ ≤ (1 / 4 : ℝ) then 1 / (2 * γ) else 0
  onlineFeedbackNext false γ 0 Shat (-q) 0 q (!₂[-1, -1]) (!₂[1, 1])
    (prop1NullEtaLo q) (prop1NullEtaHi q) (b * unitClamp p.2) (prop1NullNuFun p.1)
private noncomputable def prop1NullQ : ℕ → (ℕ → Bool × ℝ) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => 0
  | k + 1, ω => prop1NullStep (prop1NullGamma (k + 1)) (prop1NullShat k ω) (prop1NullQ k ω) (ω k)
private noncomputable def prop1NullB (k : ℕ) (ω : ℕ → Bool × ℝ) : ℝ :=
  if k = 0 then 0
  else if ‖prop1NullQ (k - 1) ω‖ ≤ (1 / 4 : ℝ) then 1 / (2 * prop1NullGamma k) else 0
private noncomputable def prop1NullAlpha (k : ℕ) (ω : ℕ → Bool × ℝ) : ℝ :=
  if k = 0 then 0 else prop1NullB k ω * unitClamp (ω (k - 1)).2

private lemma prop1NullB_eq_of_le {k : ℕ} {ω : ℕ → Bool × ℝ} (h : ‖prop1NullQ k ω‖ ≤ 1 / 4) :
    prop1NullB (k + 1) ω = 1 / (2 * prop1NullGamma (k + 1)) := by
  simp only [prop1NullB, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  split_ifs with hnorm
  · rfl
  · exact absurd h hnorm

private lemma prop1NullQ_succ (k : ℕ) (ω : ℕ → Bool × ℝ) :
    prop1NullQ (k + 1) ω =
      onlineFeedbackNext false (prop1NullGamma (k + 1)) 0 (prop1NullShat k ω)
        (!₂[1, 1] - linearVoltageMap (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (0 : Matrix (Fin 2) (Fin 1) ℝ) !₂[1, 1] (prop1NullQ k ω) 0)
        0 (prop1NullQ k ω) (!₂[-1, -1]) (!₂[1, 1])
        (prop1NullEtaLo (prop1NullQ k ω)) (prop1NullEtaHi (prop1NullQ k ω))
        (prop1NullAlpha (k + 1) ω) (prop1NullNu (k + 1) ω) := by
  have h1 : !₂[1, 1] - linearVoltageMap (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (0 : Matrix (Fin 2) (Fin 1) ℝ) !₂[1, 1] (prop1NullQ k ω) 0 = -prop1NullQ k ω := by
    ext i; fin_cases i <;> simp [linearVoltageMap_apply, Matrix.toEuclideanLin]
  rw [h1]
  simp only [prop1NullQ, prop1NullStep, prop1NullAlpha, prop1NullB, prop1NullNu,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]

private lemma prop1NullShat_norm_le_one (b : Bool) :
    ‖prop1NullShatFun b - (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg _)
  cases b <;>
  · simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, prop1NullShatFun, Matrix.mulVec, dotProduct]
    ring_nf; exact le_rfl

private lemma prop1NullNuFun_mem_nullSpace (b : Bool) :
    prop1NullNuFun b ∈ nullSpace (prop1NullShatFun b) := by
  rw [mem_nullSpace_iff]; ext i
  cases b <;> fin_cases i <;>
    simp only [prop1NullNuFun, prop1NullShatFun, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, ite_false, Bool.false_eq_true,
      PiLp.zero_apply] <;> norm_num

private lemma prop1NullNuFun_norm (b : Bool) : ‖prop1NullNuFun b‖ = 1 :=
  le_antisymm
    (le_of_sq_le_sq (by cases b <;> simp [prop1NullNuFun, EuclideanSpace.real_norm_sq_eq])
      zero_le_one)
    (le_of_sq_le_sq (by cases b <;> simp [prop1NullNuFun, EuclideanSpace.real_norm_sq_eq])
      (norm_nonneg _))

private lemma prop1Null_eta_pos_lt {q : EuclideanSpace ℝ (Fin 2)}
    (hq : ∀ i, -1 < q i ∧ q i < 1) :
    (∀ i, 0 < prop1NullEtaLo q i ∧
      prop1NullEtaLo q i < (1 / 2 : ℝ) * |(!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)) i - q i|) ∧
    (∀ i, 0 < prop1NullEtaHi q i ∧
      prop1NullEtaHi q i < (1 / 2 : ℝ) * |(!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) i - q i|) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · have hpos : (0 : ℝ) < |(-1 : ℝ) - q 0| := abs_pos.mpr (by linarith [(hq 0).1])
      change 0 < (1 / 8 : ℝ) * |(-1 : ℝ) - q 0| ∧
        (1 / 8 : ℝ) * |(-1 : ℝ) - q 0| < (1 / 2 : ℝ) * |(-1 : ℝ) - q 0|
      exact ⟨by positivity, by nlinarith⟩
    · have hpos : (0 : ℝ) < |(-1 : ℝ) - q 1| := abs_pos.mpr (by linarith [(hq 1).1])
      change 0 < (1 / 8 : ℝ) * |(-1 : ℝ) - q 1| ∧
        (1 / 8 : ℝ) * |(-1 : ℝ) - q 1| < (1 / 2 : ℝ) * |(-1 : ℝ) - q 1|
      exact ⟨by positivity, by nlinarith⟩
  · fin_cases i
    · have hpos : (0 : ℝ) < |(1 : ℝ) - q 0| := abs_pos.mpr (by linarith [(hq 0).2])
      change 0 < (1 / 8 : ℝ) * |(1 : ℝ) - q 0| ∧
        (1 / 8 : ℝ) * |(1 : ℝ) - q 0| < (1 / 2 : ℝ) * |(1 : ℝ) - q 0|
      exact ⟨by positivity, by nlinarith⟩
    · have hpos : (0 : ℝ) < |(1 : ℝ) - q 1| := abs_pos.mpr (by linarith [(hq 1).2])
      change 0 < (1 / 8 : ℝ) * |(1 : ℝ) - q 1| ∧
        (1 / 8 : ℝ) * |(1 : ℝ) - q 1| < (1 / 2 : ℝ) * |(1 : ℝ) - q 1|
      exact ⟨by positivity, by nlinarith⟩

private lemma prop1Null_active_clamp {q γ : ℝ} (hq : |q| ≤ 1 / 4) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1 / 8) :
    max (min (γ * -(2 * q)) (1 - q - (1 / 8 : ℝ) * |(1 : ℝ) - q|))
        (-1 - q + (1 / 8 : ℝ) * |(-1 : ℝ) - q|) = γ * -(2 * q) ∧
      -1 - q ≤ γ * -(2 * q) ∧ γ * -(2 * q) ≤ 1 - q := by
  have hqb := abs_le.mp hq
  have habs_lo : |(-1 : ℝ) - q| = 1 + q := by
    rw [abs_of_nonpos (by linarith)]; ring
  have habs_hi : |(1 : ℝ) - q| = 1 - q := abs_of_nonneg (by linarith)
  have hmul : |γ * -(2 * q)| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_pos hγ0, abs_neg, abs_mul, abs_of_pos (by norm_num)]; nlinarith
  have hmb := abs_le.mp hmul
  rw [habs_lo, habs_hi]
  exact ⟨by rw [min_eq_left (by linarith), max_eq_left (by linarith)], by linarith, by linarith⟩

private lemma prop1Null_null_clamp {q s : ℝ} (hq : |q| ≤ 1 / 4) (hs : -1 ≤ s ∧ s ≤ 1) :
    max (min (0 : ℝ) (1 - q - (1 / 8 : ℝ) * |(1 : ℝ) - q|))
        (-1 - q + (1 / 8 : ℝ) * |(-1 : ℝ) - q|) = 0 ∧
      -1 - q ≤ s * (1 / 2) ∧ s * (1 / 2) ≤ 1 - q := by
  have hqb := abs_le.mp hq
  have habs_lo : |(-1 : ℝ) - q| = 1 + q := by
    rw [abs_of_nonpos (by linarith)]; ring
  have habs_hi : |(1 : ℝ) - q| = 1 - q := abs_of_nonneg (by linarith)
  rw [habs_lo, habs_hi]
  exact ⟨by rw [min_eq_left (by linarith), max_eq_left (by linarith)], by linarith, by linarith⟩

private lemma prop1Null_step_box {q : EuclideanSpace ℝ (Fin 2)} {γ s : ℝ} (b : Bool)
    (hq : ‖q‖ ≤ 1 / 4) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 8) (hs : -1 ≤ s ∧ s ≤ 1) :
    modifiedStepTilde γ 0 (prop1NullShatFun b) (-q) 0 q (!₂[-1, -1]) (!₂[1, 1])
        (prop1NullEtaLo q) (prop1NullEtaHi q) +
      s • ((1 / 2 : ℝ) • prop1NullNuFun b) ∈
        reactivePowerBox (!₂[-1, -1] - q) (!₂[1, 1] - q) := by
  have ha0 := prop1Null_active_clamp ((PiLp.norm_apply_le q 0).trans hq) hγ0 hγ1
  have ha1 := prop1Null_active_clamp ((PiLp.norm_apply_le q 1).trans hq) hγ0 hγ1
  have hn0 := prop1Null_null_clamp ((PiLp.norm_apply_le q 0).trans hq) hs
  have hn1 := prop1Null_null_clamp ((PiLp.norm_apply_le q 1).trans hq) hs
  rw [mem_reactivePowerBox_iff]; intro i
  cases b <;> fin_cases i
  · have hval : (modifiedStepTilde γ 0 (prop1NullShatFun false) (-q) 0 q (!₂[-1, -1])
        (!₂[1, 1]) (prop1NullEtaLo q) (prop1NullEtaHi q) +
        s • ((1 / 2 : ℝ) • prop1NullNuFun false)) 0 = s * (1 / 2) := by
      simp only [Fin.isValue, prop1NullShatFun, Bool.false_eq_true, ↓reduceIte, prop1NullEtaLo,
        one_div, prop1NullEtaHi, prop1NullNuFun, PiLp.add_apply, modifiedStepTilde_apply,
        Matrix.toEuclideanLin, smul_zero, add_zero, Matrix.toLpLin_apply, WithLp.ofLp_neg,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, zero_ne_one, and_false,
        Pi.neg_apply, mul_neg, zero_mul, neg_zero, Finset.sum_const_zero, mul_zero,
        Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul, mul_one, add_eq_right]
      rw [← one_div, hn0.1]
    have hgoal : (-1 : ℝ) - q 0 ≤ s * (1 / 2) ∧ s * (1 / 2) ≤ (1 : ℝ) - q 0 :=
      ⟨by linarith [hn0.2.1], by linarith [hn0.2.2]⟩
    rw [← hval] at hgoal; exact hgoal
  · have hval : (modifiedStepTilde γ 0 (prop1NullShatFun false) (-q) 0 q (!₂[-1, -1])
        (!₂[1, 1]) (prop1NullEtaLo q) (prop1NullEtaHi q) +
        s • ((1 / 2 : ℝ) • prop1NullNuFun false)) 1 = γ * -(2 * q 1) := by
      simp only [Fin.isValue, prop1NullShatFun, Bool.false_eq_true, ↓reduceIte, prop1NullEtaLo,
        one_div, prop1NullEtaHi, prop1NullNuFun, PiLp.add_apply, modifiedStepTilde_apply,
        Matrix.toEuclideanLin, smul_zero, add_zero, Matrix.toLpLin_apply, WithLp.ofLp_neg,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, and_true, Pi.neg_apply,
        mul_neg, ite_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.smul_apply, smul_eq_mul, mul_zero]
      rw [← one_div, show -(γ * (2 * q 1)) = γ * -(2 * q 1) by ring, ha1.1]
    have hgoal : (-1 : ℝ) - q 1 ≤ γ * -(2 * q 1) ∧ γ * -(2 * q 1) ≤ (1 : ℝ) - q 1 :=
      ⟨by linarith [ha1.2.1], by linarith [ha1.2.2]⟩
    rw [← hval] at hgoal; exact hgoal
  · have hval : (modifiedStepTilde γ 0 (prop1NullShatFun true) (-q) 0 q (!₂[-1, -1])
        (!₂[1, 1]) (prop1NullEtaLo q) (prop1NullEtaHi q) +
        s • ((1 / 2 : ℝ) • prop1NullNuFun true)) 0 = γ * -(2 * q 0) := by
      simp only [Fin.isValue, prop1NullShatFun, ↓reduceIte, prop1NullEtaLo, one_div,
        prop1NullEtaHi, prop1NullNuFun, PiLp.add_apply, modifiedStepTilde_apply,
        Matrix.toEuclideanLin, smul_zero, add_zero, Matrix.toLpLin_apply, WithLp.ofLp_neg,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, and_true, Pi.neg_apply,
        mul_neg, ite_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul, mul_zero]
      rw [← one_div, show -(γ * (2 * q 0)) = γ * -(2 * q 0) by ring, ha0.1]
    have hgoal : (-1 : ℝ) - q 0 ≤ γ * -(2 * q 0) ∧ γ * -(2 * q 0) ≤ (1 : ℝ) - q 0 :=
      ⟨by linarith [ha0.2.1], by linarith [ha0.2.2]⟩
    rw [← hval] at hgoal; exact hgoal
  · have hval : (modifiedStepTilde γ 0 (prop1NullShatFun true) (-q) 0 q (!₂[-1, -1])
        (!₂[1, 1]) (prop1NullEtaLo q) (prop1NullEtaHi q) +
        s • ((1 / 2 : ℝ) • prop1NullNuFun true)) 1 = s * (1 / 2) := by
      simp only [Fin.isValue, prop1NullShatFun, ↓reduceIte, prop1NullEtaLo, one_div,
        prop1NullEtaHi, prop1NullNuFun, PiLp.add_apply, modifiedStepTilde_apply,
        Matrix.toEuclideanLin, smul_zero, add_zero, Matrix.toLpLin_apply, WithLp.ofLp_neg,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, one_ne_zero, and_false,
        Pi.neg_apply, mul_neg, zero_mul, neg_zero, Finset.sum_const_zero, mul_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.smul_apply, smul_eq_mul, mul_one,
        add_eq_right]
      rw [← one_div, hn1.1]
    have hgoal : (-1 : ℝ) - q 1 ≤ s * (1 / 2) ∧ s * (1 / 2) ≤ (1 : ℝ) - q 1 :=
      ⟨by linarith [hn1.2.1], by linarith [hn1.2.2]⟩
    rw [← hval] at hgoal; exact hgoal

private lemma prop1NullStep_interior {q : EuclideanSpace ℝ (Fin 2)} {γ : ℝ} (p : Bool × ℝ)
    (hq : ∀ i, -1 < q i ∧ q i < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 8) :
    ∀ i, -1 < prop1NullStep γ (prop1NullShatFun p.1) q p i ∧
      prop1NullStep γ (prop1NullShatFun p.1) q p i < 1 := by
  by_cases hnorm : ‖q‖ ≤ (1 / 4 : ℝ)
  · have ha0 := prop1Null_active_clamp ((PiLp.norm_apply_le q 0).trans hnorm) hγ0 hγ1
    have ha1 := prop1Null_active_clamp ((PiLp.norm_apply_le q 1).trans hnorm) hγ0 hγ1
    have hn0 := prop1Null_null_clamp ((PiLp.norm_apply_le q 0).trans hnorm)
      (abs_le.mp (abs_unitClamp_le_one p.2))
    have hn1 := prop1Null_null_clamp ((PiLp.norm_apply_le q 1).trans hnorm)
      (abs_le.mp (abs_unitClamp_le_one p.2))
    have hq0 := abs_le.mp ((PiLp.norm_apply_le q 0).trans hnorm)
    have hq1 := abs_le.mp ((PiLp.norm_apply_le q 1).trans hnorm)
    have huc := abs_le.mp (abs_unitClamp_le_one p.2)
    have hres :
        (-1 < prop1NullStep γ (prop1NullShatFun p.1) q p 0 ∧
          prop1NullStep γ (prop1NullShatFun p.1) q p 0 < 1) ∧
        (-1 < prop1NullStep γ (prop1NullShatFun p.1) q p 1 ∧
          prop1NullStep γ (prop1NullShatFun p.1) q p 1 < 1) := by
      cases hb : p.1
      · constructor
        · have hval : prop1NullStep γ (prop1NullShatFun false) q p 0 =
              q 0 + unitClamp p.2 * (1 / 2) := by
            simp only [prop1NullStep, onlineFeedbackNext_false]
            split_ifs with h
            · simp only [prop1NullShatFun, Bool.false_eq_true, ↓reduceIte, Fin.isValue,
                prop1NullEtaLo, one_div, prop1NullEtaHi, mul_inv_rev, prop1NullNuFun, hb,
                PiLp.add_apply, modifiedStepTilde_apply, Matrix.toEuclideanLin, smul_zero, add_zero,
                Matrix.toLpLin_apply, WithLp.ofLp_neg, Matrix.mulVec, dotProduct,
                Matrix.transpose_apply, Matrix.of_apply, zero_ne_one, and_false, Pi.neg_apply,
                mul_neg, zero_mul, neg_zero, Finset.sum_const_zero, mul_zero, Matrix.cons_val_zero,
                PiLp.smul_apply, smul_eq_mul, mul_one]
              rw [← one_div, hn0.1]; field_simp [hγ0.ne']; ring
            · exact absurd hnorm h
          rw [hval]; constructor <;> linarith
        · have hval : prop1NullStep γ (prop1NullShatFun false) q p 1 =
              q 1 + γ * -(2 * q 1) := by
            simp only [prop1NullStep, onlineFeedbackNext_false]
            split_ifs with h
            · simp only [prop1NullShatFun, Bool.false_eq_true, ↓reduceIte, Fin.isValue,
                prop1NullEtaLo, one_div, prop1NullEtaHi, mul_inv_rev, prop1NullNuFun, hb,
                PiLp.add_apply, modifiedStepTilde_apply, Matrix.toEuclideanLin, smul_zero, add_zero,
                Matrix.toLpLin_apply, WithLp.ofLp_neg, Matrix.mulVec, dotProduct,
                Matrix.transpose_apply, Matrix.of_apply, and_true, Pi.neg_apply, mul_neg, ite_mul,
                zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.smul_apply, smul_eq_mul,
                mul_zero, add_right_inj]
              rw [← one_div, show -(γ * (2 * q 1)) = γ * -(2 * q 1) by ring, ha1.1]
            · exact absurd hnorm h
          have hprod : q 1 + γ * -(2 * q 1) = (1 - 2 * γ) * q 1 := by ring
          rw [hval, hprod]; constructor <;> nlinarith
      · constructor
        · have hval : prop1NullStep γ (prop1NullShatFun true) q p 0 =
              q 0 + γ * -(2 * q 0) := by
            simp only [prop1NullStep, onlineFeedbackNext_false]
            split_ifs with h
            · simp only [prop1NullShatFun, ↓reduceIte, Fin.isValue, prop1NullEtaLo, one_div,
                prop1NullEtaHi, mul_inv_rev, prop1NullNuFun, hb, PiLp.add_apply,
                modifiedStepTilde_apply, Matrix.toEuclideanLin, smul_zero, add_zero,
                Matrix.toLpLin_apply, WithLp.ofLp_neg, Matrix.mulVec, dotProduct,
                Matrix.transpose_apply, Matrix.of_apply, and_true, Pi.neg_apply, mul_neg, ite_mul,
                zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul, mul_zero, add_right_inj]
              rw [← one_div, show -(γ * (2 * q 0)) = γ * -(2 * q 0) by ring, ha0.1]
            · exact absurd hnorm h
          have hprod : q 0 + γ * -(2 * q 0) = (1 - 2 * γ) * q 0 := by ring
          rw [hval, hprod]; constructor <;> nlinarith
        · have hval : prop1NullStep γ (prop1NullShatFun true) q p 1 =
              q 1 + unitClamp p.2 * (1 / 2) := by
            simp only [prop1NullStep, onlineFeedbackNext_false]
            split_ifs with h
            · simp only [prop1NullShatFun, ↓reduceIte, Fin.isValue, prop1NullEtaLo, one_div,
                prop1NullEtaHi, mul_inv_rev, prop1NullNuFun, hb, PiLp.add_apply,
                modifiedStepTilde_apply, Matrix.toEuclideanLin, smul_zero, add_zero,
                Matrix.toLpLin_apply, WithLp.ofLp_neg, Matrix.mulVec, dotProduct,
                Matrix.transpose_apply, Matrix.of_apply, one_ne_zero, and_false, Pi.neg_apply,
                mul_neg, zero_mul, neg_zero, Finset.sum_const_zero, mul_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one, PiLp.smul_apply, smul_eq_mul, mul_one]
              rw [← one_div, hn1.1]; field_simp [hγ0.ne']; ring
            · exact absurd hnorm h
          rw [hval]; constructor <;> linarith
    intro i; fin_cases i
    · exact hres.1
    · exact hres.2
  · have hbox : q ∈ reactivePowerBox (!₂[-1, -1]) (!₂[1, 1]) := by
      rw [mem_reactivePowerBox_iff]; intro i; fin_cases i
      · exact ⟨(hq 0).1.le, (hq 0).2.le⟩
      · exact ⟨(hq 1).1.le, (hq 1).2.le⟩
    have heta := prop1Null_eta_pos_lt hq
    have hshrunk := modifiedStepTilde_mem_shrunkBox γ 0 (prop1NullShatFun p.1) (-q) 0
      hbox (by norm_num : (1 / 2 : ℝ) < 1)
      (fun i ↦ ⟨(heta.1 i).1.le, (heta.1 i).2.le⟩)
      (fun i ↦ ⟨(heta.2 i).1.le, (heta.2 i).2.le⟩)
    rw [mem_reactivePowerBox_iff] at hshrunk
    have hstep_eq : ∀ j : Fin 2, prop1NullStep γ (prop1NullShatFun p.1) q p j =
        q j + modifiedStepTilde γ 0 (prop1NullShatFun p.1) (-q) 0 q (!₂[-1, -1]) (!₂[1, 1])
          (prop1NullEtaLo q) (prop1NullEtaHi q) j := by
      intro j
      simp only [prop1NullStep, onlineFeedbackNext_false]
      split_ifs with h
      · exact absurd h hnorm
      · simp
    have hi0 := hshrunk 0
    simp only [PiLp.add_apply, PiLp.sub_apply, Matrix.cons_val_zero, Fin.isValue] at hi0
    have hlo0 : 0 < prop1NullEtaLo q 0 := (heta.1 0).1
    have hhi0 : 0 < prop1NullEtaHi q 0 := (heta.2 0).1
    have res0 : -1 < prop1NullStep γ (prop1NullShatFun p.1) q p 0 ∧
        prop1NullStep γ (prop1NullShatFun p.1) q p 0 < 1 := by
      rw [hstep_eq 0]; exact ⟨by linarith, by linarith⟩
    have hi1 := hshrunk 1
    simp only [PiLp.add_apply, PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Fin.isValue] at hi1
    have hlo1 : 0 < prop1NullEtaLo q 1 := (heta.1 1).1
    have hhi1 : 0 < prop1NullEtaHi q 1 := (heta.2 1).1
    have res1 : -1 < prop1NullStep γ (prop1NullShatFun p.1) q p 1 ∧
        prop1NullStep γ (prop1NullShatFun p.1) q p 1 < 1 := by
      rw [hstep_eq 1]; exact ⟨by linarith, by linarith⟩
    intro i; fin_cases i
    · exact res0
    · exact res1

private lemma prop1NullQ_interior (k : ℕ) (ω : ℕ → Bool × ℝ) :
    ∀ i, -1 < prop1NullQ k ω i ∧ prop1NullQ k ω i < 1 := by
  induction k with
  | zero => intro i; fin_cases i <;> norm_num [prop1NullQ]
  | succ k ih =>
    have hγ0 : 0 < prop1NullGamma (k + 1) := by dsimp [prop1NullGamma]; positivity
    have hγ1 : prop1NullGamma (k + 1) ≤ 1 / 8 := by
      dsimp only [prop1NullGamma]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact prop1NullStep_interior (ω k) ih hγ0 hγ1

private lemma prop1NullQ_mem_box (k : ℕ) (ω : ℕ → Bool × ℝ) :
    prop1NullQ k ω ∈ reactivePowerBox (!₂[-1, -1]) (!₂[1, 1]) := by
  rw [mem_reactivePowerBox_iff]
  have hint := prop1NullQ_interior k ω
  intro i; fin_cases i
  · exact ⟨(hint 0).1.le, (hint 0).2.le⟩
  · exact ⟨(hint 1).1.le, (hint 1).2.le⟩

private lemma prop1NullQ_m3_bounds (k : ℕ) (ω : ℕ → Bool × ℝ) :
    0 ≤ prop1NullB (k + 1) ω ∧ |prop1NullAlpha (k + 1) ω| ≤ prop1NullB (k + 1) ω ∧
    modifiedStepTilde (prop1NullGamma (k + 1)) 0 (prop1NullShat k ω) (-prop1NullQ k ω) 0
      (prop1NullQ k ω) (!₂[-1, -1]) (!₂[1, 1]) (prop1NullEtaLo (prop1NullQ k ω))
      (prop1NullEtaHi (prop1NullQ k ω)) +
      (prop1NullGamma (k + 1) * prop1NullB (k + 1) ω) • prop1NullNu (k + 1) ω ∈
        reactivePowerBox (!₂[-1, -1] - prop1NullQ k ω) (!₂[1, 1] - prop1NullQ k ω) ∧
    modifiedStepTilde (prop1NullGamma (k + 1)) 0 (prop1NullShat k ω) (-prop1NullQ k ω) 0
      (prop1NullQ k ω) (!₂[-1, -1]) (!₂[1, 1]) (prop1NullEtaLo (prop1NullQ k ω))
      (prop1NullEtaHi (prop1NullQ k ω)) -
      (prop1NullGamma (k + 1) * prop1NullB (k + 1) ω) • prop1NullNu (k + 1) ω ∈
        reactivePowerBox (!₂[-1, -1] - prop1NullQ k ω) (!₂[1, 1] - prop1NullQ k ω) := by
  have hb_nn : 0 ≤ prop1NullB (k + 1) ω := by
    dsimp only [prop1NullB, prop1NullGamma]; split_ifs <;> positivity
  have hα_le : |prop1NullAlpha (k + 1) ω| ≤ prop1NullB (k + 1) ω := by
    dsimp only [prop1NullAlpha]
    rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero _)), abs_mul, abs_of_nonneg hb_nn]
    exact mul_le_of_le_one_right hb_nn (abs_unitClamp_le_one _)
  have hγ_pos : 0 < prop1NullGamma (k + 1) := by dsimp [prop1NullGamma]; positivity
  have hγ_le : prop1NullGamma (k + 1) ≤ 1 / 8 := by
    dsimp only [prop1NullGamma]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hboth : ∀ s ∈ ({1, -1} : Set ℝ),
      modifiedStepTilde (prop1NullGamma (k + 1)) 0 (prop1NullShat k ω)
        (-prop1NullQ k ω) 0 (prop1NullQ k ω) (!₂[-1, -1]) (!₂[1, 1])
        (prop1NullEtaLo (prop1NullQ k ω)) (prop1NullEtaHi (prop1NullQ k ω)) +
        s • ((prop1NullGamma (k + 1) * prop1NullB (k + 1) ω) • prop1NullNu (k + 1) ω) ∈
          reactivePowerBox (!₂[-1, -1] - prop1NullQ k ω)
            (!₂[1, 1] - prop1NullQ k ω) := by
    intro s hs
    by_cases hnorm : ‖prop1NullQ k ω‖ ≤ (1 / 4 : ℝ)
    · have hgb : prop1NullGamma (k + 1) * prop1NullB (k + 1) ω = 1 / 2 := by
        rw [prop1NullB_eq_of_le hnorm]; field_simp [hγ_pos.ne']
      rw [hgb]; dsimp only [prop1NullShat, prop1NullNu]
      exact prop1Null_step_box (ω k).1 hnorm hγ_pos hγ_le
        (by rcases hs with rfl | rfl <;> norm_num)
    · have hb_val : prop1NullB (k + 1) ω = 0 := by
        dsimp only [prop1NullB]
        rw [show k + 1 - 1 = k from rfl,
          ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero _))]
        split_ifs with h2
        · exact absurd h2 hnorm
        · rfl
      have heta := prop1Null_eta_pos_lt (prop1NullQ_interior k ω)
      have hmt := modifiedStepTilde_mem_incrementBox (prop1NullGamma (k + 1)) 0
        (prop1NullShat k ω) (-prop1NullQ k ω) 0 (prop1NullQ_mem_box k ω)
        (by norm_num : (1 / 2 : ℝ) < 1)
        (fun i ↦ ⟨(heta.1 i).1.le, (heta.1 i).2.le⟩)
        (fun i ↦ ⟨(heta.2 i).1.le, (heta.2 i).2.le⟩)
      rw [hb_val, mul_zero, zero_smul, smul_zero, add_zero]; exact hmt
  exact ⟨hb_nn, hα_le, by simpa using hboth 1 (by simp),
    by simpa [sub_eq_add_neg, neg_smul] using hboth (-1) (by simp)⟩

private lemma stronglyAdapted_prop1NullQ :
    StronglyAdapted (preFiltration (Bool × ℝ)) prop1NullQ := by
  intro k; induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    have heq : (fun qp : EuclideanSpace ℝ (Fin 2) × (Bool × ℝ) ↦
        prop1NullStep (prop1NullGamma (k + 1)) (prop1NullShatFun qp.2.1) qp.1 qp.2) =
        fun qp ↦
          let γ := prop1NullGamma (k + 1)
          let b : ℝ := if ‖qp.1‖ ≤ (1 / 4 : ℝ) then 1 / (2 * γ) else 0
          let ηLo0 : ℝ := (1 / 8 : ℝ) * |(-1 : ℝ) - qp.1 0|
          let ηLo1 : ℝ := (1 / 8 : ℝ) * |(-1 : ℝ) - qp.1 1|
          let ηHi0 : ℝ := (1 / 8 : ℝ) * |(1 : ℝ) - qp.1 0|
          let ηHi1 : ℝ := (1 / 8 : ℝ) * |(1 : ℝ) - qp.1 1|
          let s1 : ℝ := if qp.2.1 then
            max (min (γ * (-2 * qp.1 0)) (1 - qp.1 0 - ηHi0)) (-1 - qp.1 0 + ηLo0)
            else max (min 0 (1 - qp.1 0 - ηHi0)) (-1 - qp.1 0 + ηLo0)
          let s2 : ℝ := if qp.2.1 then
            max (min 0 (1 - qp.1 1 - ηHi1)) (-1 - qp.1 1 + ηLo1)
            else max (min (γ * (-2 * qp.1 1)) (1 - qp.1 1 - ηHi1)) (-1 - qp.1 1 + ηLo1)
          qp.1 + (s1 • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
            s2 • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) +
            (γ * (b * unitClamp qp.2.2)) • prop1NullNuFun qp.2.1 := by
      ext ⟨q, b, r⟩ i
      cases b <;> fin_cases i <;>
        simp [prop1NullStep, onlineFeedbackNext_false, modifiedStepTilde_apply, prop1NullShatFun,
          prop1NullNuFun, prop1NullEtaLo, prop1NullEtaHi, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hq0 : Measurable (fun qp : EuclideanSpace ℝ (Fin 2) × (Bool × ℝ) ↦ qp.1 0) :=
      ((PiLp.proj (p := 2) (fun _ : Fin 2 ↦ ℝ) 0 :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable).comp measurable_fst
    have hq1 : Measurable (fun qp : EuclideanSpace ℝ (Fin 2) × (Bool × ℝ) ↦ qp.1 1) :=
      ((PiLp.proj (p := 2) (fun _ : Fin 2 ↦ ℝ) 1 :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable).comp measurable_fst
    have hset : MeasurableSet
        {qp : EuclideanSpace ℝ (Fin 2) × (Bool × ℝ) | ‖qp.1‖ ≤ (1 / 4 : ℝ)} :=
      measurableSet_le (continuous_norm.measurable.comp measurable_fst) measurable_const
    have hset_b : MeasurableSet
        {qp : EuclideanSpace ℝ (Fin 2) × (Bool × ℝ) | qp.2.1 = true} :=
      (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
    have hm_pair : Measurable (fun qp : EuclideanSpace ℝ (Fin 2) × (Bool × ℝ) ↦
        prop1NullStep (prop1NullGamma (k + 1)) (prop1NullShatFun qp.2.1) qp.1 qp.2) := by
      rw [heq]
      have hb_m : Measurable (fun qp : EuclideanSpace ℝ (Fin 2) × (Bool × ℝ) ↦
          if ‖qp.1‖ ≤ (1 / 4 : ℝ) then 1 / (2 * prop1NullGamma (k + 1)) else 0) :=
        Measurable.ite hset measurable_const measurable_const
      have huc_m : Measurable (fun qp : EuclideanSpace ℝ (Fin 2) × (Bool × ℝ) ↦
          unitClamp qp.2.2) :=
        ((measurable_snd.comp measurable_snd).min measurable_const).max measurable_const
      have hηLo0 : Measurable (fun qp : EuclideanSpace ℝ (Fin 2) × (Bool × ℝ) ↦
          (1 / 8 : ℝ) * |(-1 : ℝ) - qp.1 0|) :=
        (continuous_abs.measurable.comp (measurable_const.sub hq0)).const_mul (1 / 8)
      have hηLo1 : Measurable (fun qp : EuclideanSpace ℝ (Fin 2) × (Bool × ℝ) ↦
          (1 / 8 : ℝ) * |(-1 : ℝ) - qp.1 1|) :=
        (continuous_abs.measurable.comp (measurable_const.sub hq1)).const_mul (1 / 8)
      have hηHi0 : Measurable (fun qp : EuclideanSpace ℝ (Fin 2) × (Bool × ℝ) ↦
          (1 / 8 : ℝ) * |(1 : ℝ) - qp.1 0|) :=
        (continuous_abs.measurable.comp (measurable_const.sub hq0)).const_mul (1 / 8)
      have hηHi1 : Measurable (fun qp : EuclideanSpace ℝ (Fin 2) × (Bool × ℝ) ↦
          (1 / 8 : ℝ) * |(1 : ℝ) - qp.1 1|) :=
        (continuous_abs.measurable.comp (measurable_const.sub hq1)).const_mul (1 / 8)
      have hs1_m : Measurable (fun qp : EuclideanSpace ℝ (Fin 2) × (Bool × ℝ) ↦
          if qp.2.1 then
            max (min (prop1NullGamma (k + 1) * (-2 * qp.1 0))
              (1 - qp.1 0 - (1 / 8 : ℝ) * |(1 : ℝ) - qp.1 0|))
              (-1 - qp.1 0 + (1 / 8 : ℝ) * |(-1 : ℝ) - qp.1 0|)
          else max (min 0 (1 - qp.1 0 - (1 / 8 : ℝ) * |(1 : ℝ) - qp.1 0|))
            (-1 - qp.1 0 + (1 / 8 : ℝ) * |(-1 : ℝ) - qp.1 0|)) :=
        Measurable.ite hset_b
          ((((hq0.const_mul (-2)).const_mul (prop1NullGamma (k + 1))).min
            ((measurable_const.sub hq0).sub hηHi0)).max
            (((measurable_const (a := (-1 : ℝ))).sub hq0).add hηLo0))
          ((measurable_const.min ((measurable_const.sub hq0).sub hηHi0)).max
            (((measurable_const (a := (-1 : ℝ))).sub hq0).add hηLo0))
      have hs2_m : Measurable (fun qp : EuclideanSpace ℝ (Fin 2) × (Bool × ℝ) ↦
          if qp.2.1 then max (min 0 (1 - qp.1 1 - (1 / 8 : ℝ) * |(1 : ℝ) - qp.1 1|))
            (-1 - qp.1 1 + (1 / 8 : ℝ) * |(-1 : ℝ) - qp.1 1|)
          else max (min (prop1NullGamma (k + 1) * (-2 * qp.1 1))
            (1 - qp.1 1 - (1 / 8 : ℝ) * |(1 : ℝ) - qp.1 1|))
            (-1 - qp.1 1 + (1 / 8 : ℝ) * |(-1 : ℝ) - qp.1 1|)) :=
        Measurable.ite hset_b
          ((measurable_const.min ((measurable_const.sub hq1).sub hηHi1)).max
            (((measurable_const (a := (-1 : ℝ))).sub hq1).add hηLo1))
          ((((hq1.const_mul (-2)).const_mul (prop1NullGamma (k + 1))).min
            ((measurable_const.sub hq1).sub hηHi1)).max
            (((measurable_const (a := (-1 : ℝ))).sub hq1).add hηLo1))
      exact (measurable_fst.add ((hs1_m.smul_const _).add (hs2_m.smul_const _))).add
        (((hb_m.mul huc_m).const_mul (prop1NullGamma (k + 1))).smul
          (Measurable.ite hset_b measurable_const measurable_const))
    rw [preFiltration_succ]
    exact (hm_pair.comp ((ih.mono (preFiltration_le_piLE (Bool × ℝ) k)).measurable.prodMk
      (measurable_eval_piLE le_rfl))).stronglyMeasurable

/-- **Proposition 1 unbounded null-space perturbation counterexample**: on a 2-bus, 2-DER linear
model (`η_k = 0`, `a₂ = 1 / 2`, positive `ηLo`, `ηHi`) with `Sφ = I`, `μc = !₂[1, 1]`,
`vStar = !₂[1, 1]`, `q₀ = 0`, `l = !₂[-1, -1]`, `u = !₂[1, 1]`, unbiased bounded-variance
sensitivity estimates `Shat_k`, Robbins–Monro step sizes, and conditional uniform null-space
excitations `α_{k+1} ~ U(-b_{k+1}, b_{k+1})` satisfying all Modification M3 box constraints, the
trajectory fails almost surely to converge to any optimal setpoint. -/
theorem exists_prop1_unbounded_nullspace_counterexample :
    ∃ (Sφ : Matrix (Fin 2) (Fin 2) ℝ) (Sw : Matrix (Fin 2) (Fin 1) ℝ)
      (μc vStar q₀ l u : EuclideanSpace ℝ (Fin 2)) (a₂ : ℝ) (γ : ℕ → ℝ)
      (μ : Measure (ℕ → Bool × ℝ)) (ℱ : Filtration ℕ MeasurableSpace.pi)
      (q v ηLo ηHi : ℕ → (ℕ → Bool × ℝ) → EuclideanSpace ℝ (Fin 2))
      (Shat : ℕ → (ℕ → Bool × ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (ν : ℕ → (ℕ → Bool × ℝ) → EuclideanSpace ℝ (Fin 2))
      (α b : ℕ → (ℕ → Bool × ℝ) → ℝ),
      Sφ = 1 ∧ Sw = 0 ∧ (∀ i, 0 < vStar i) ∧ q₀ = 0 ∧ l = !₂[-1, -1] ∧ u = !₂[1, 1] ∧
      linearVoltageMap Sφ Sw μc q₀ 0 = vStar ∧
      optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u = { !₂[0, 0] } ∧
      0 < a₂ ∧ a₂ < 1 ∧
      IsProbabilityMeasure μ ∧ (∀ k, 0 < γ (k + 1)) ∧ IsRobbinsMonroStepSize (fun k ↦ γ (k + 1)) ∧
      q 0 = (fun _ ↦ q₀) ∧ StronglyAdapted ℱ q ∧ StronglyAdapted ℱ v ∧
      (∀ k ω, q k ω ∈ reactivePowerBox l u) ∧
      (∀ k ω, v k ω = linearVoltageMap Sφ Sw μc (q k ω) 0) ∧
      (∀ k ω i, 0 < ηLo (k + 1) ω i ∧ ηLo (k + 1) ω i < a₂ * |l i - q k ω i|) ∧
      (∀ k ω i, 0 < ηHi (k + 1) ω i ∧ ηHi (k + 1) ω i < a₂ * |u i - q k ω i|) ∧
      (∀ k ω, q (k + 1) ω =
        onlineFeedbackNext false (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
          (ηLo (k + 1) ω) (ηHi (k + 1) ω) (α (k + 1) ω) (ν (k + 1) ω)) ∧
      (∀ k, MemLp (fun ω ↦ Shat k ω - Sφ) 2 μ) ∧
      (∀ k, μ[Shat k | ℱ k] =ᵐ[μ] fun _ ↦ Sφ) ∧
      (∀ k ω, ‖Shat k ω - Sφ‖ ≤ 1) ∧
      (∀ k, ∫ ω, ‖Shat k ω - Sφ‖ ^ 2 ∂μ ≤ 1) ∧
      (∀ k, μ[fun ω ↦ ‖Shat k ω - Sφ‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ 1) ∧
      (∀ k ω, ν (k + 1) ω ∈ nullSpace (Shat k ω) ∧ ‖ν (k + 1) ω‖ = 1) ∧
      (∀ k ω, 0 ≤ b (k + 1) ω ∧ |α (k + 1) ω| ≤ b (k + 1) ω ∧
        modifiedStepTilde (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
          (ηLo (k + 1) ω) (ηHi (k + 1) ω) + (γ (k + 1) * b (k + 1) ω) • ν (k + 1) ω ∈
            reactivePowerBox (l - q k ω) (u - q k ω) ∧
        modifiedStepTilde (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
          (ηLo (k + 1) ω) (ηHi (k + 1) ω) - (γ (k + 1) * b (k + 1) ω) • ν (k + 1) ω ∈
            reactivePowerBox (l - q k ω) (u - q k ω)) ∧
      (∀ k, MemLp (fun ω ↦ α (k + 1) ω • ν (k + 1) ω) 2 μ) ∧
      (∀ k, μ[(fun ω ↦ α (k + 1) ω • ν (k + 1) ω) | ℱ k] =ᵐ[μ] 0) ∧
      (∀ᵐ ω ∂μ, ¬ ∃ qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u,
        Tendsto (fun k ↦ q k ω) atTop (𝓝 qStar)) := by
  let Sφ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Sw : Matrix (Fin 2) (Fin 1) ℝ := 0
  let μc : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let vStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let q₀ : EuclideanSpace ℝ (Fin 2) := 0
  let l : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1]
  let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let a₂ : ℝ := 1 / 2
  let μ : Measure (ℕ → Bool × ℝ) := Measure.infinitePi (fun _ ↦ prop1NullPairMeasure)
  let ℱ : Filtration ℕ MeasurableSpace.pi := preFiltration (Bool × ℝ)
  let v : ℕ → (ℕ → Bool × ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun k ω ↦ linearVoltageMap Sφ Sw μc (prop1NullQ k ω) 0
  let ηLo : ℕ → (ℕ → Bool × ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun k ω ↦ if k = 0 then 0 else prop1NullEtaLo (prop1NullQ (k - 1) ω)
  let ηHi : ℕ → (ℕ → Bool × ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun k ω ↦ if k = 0 then 0 else prop1NullEtaHi (prop1NullQ (k - 1) ω)
  have hprob_coin : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  have hprob_unif : IsProbabilityMeasure unifIntervalMeasure :=
    isProbabilityMeasure_unifIntervalMeasure
  have hprob_pair : IsProbabilityMeasure prop1NullPairMeasure := by
    dsimp only [prop1NullPairMeasure]; infer_instance
  have hprob_μ : IsProbabilityMeasure μ := inferInstance
  have hopt : optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u = { !₂[0, 0] } := by
    have hsub_x : ∀ x : EuclideanSpace ℝ (Fin 2), vStar - (Sφ.toEuclideanLin x + μc) = -x := by
      intro x; ext i; fin_cases i <;> simp [Sφ, μc, vStar, Matrix.toEuclideanLin]
    have hx_obj : ∀ x, voltageRegMeanObj Sφ μc vStar x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := fun x ↦ by
      rw [voltageRegMeanObj_apply, hsub_x x, norm_neg]
    ext x; simp only [mem_optimalSetpointSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hmin⟩
      have hle := hmin 0
        (by rw [mem_reactivePowerBox_iff]; intro i; fin_cases i <;> norm_num [l, u])
      rw [hx_obj x, hx_obj 0, norm_zero] at hle
      have hx0 : x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖x‖]))
      rw [hx0]; ext i; fin_cases i <;> simp
    · rintro rfl
      refine ⟨by rw [mem_reactivePowerBox_iff]; intro i; fin_cases i <;> norm_num [l, u],
        fun φ _ ↦ ?_⟩
      have hzero : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> simp
      rw [hzero, hx_obj 0, hx_obj φ, norm_zero]; norm_num
  have hrm : IsRobbinsMonroStepSize (fun k ↦ prop1NullGamma (k + 1)) := by
    have h1 := isRobbinsMonroStepSize_const_div_add_two (by norm_num : (0 : ℝ) < 1 / 8)
    rw [show (fun k ↦ prop1NullGamma (k + 1)) = fun k : ℕ ↦ (1 / 8 : ℝ) / ((k : ℝ) + 2) from
      funext fun k ↦ by dsimp only [prop1NullGamma]; push_cast; field_simp; ring]; exact h1
  have hv_adp : StronglyAdapted ℱ v := fun k ↦ by
    have hv_eq : v k = fun ω ↦ prop1NullQ k ω + !₂[1, 1] := by
      ext ω i; fin_cases i <;> simp [v, linearVoltageMap_apply, Sφ, Sw, μc, Matrix.toEuclideanLin]
    exact hv_eq ▸ (stronglyAdapted_prop1NullQ k).add stronglyMeasurable_const
  have hShat_mem : ∀ k, MemLp (fun ω ↦ prop1NullShat k ω - Sφ) 2 μ := fun k ↦ by
    have hsm : StronglyMeasurable (fun ω : ℕ → Bool × ℝ ↦ prop1NullShat k ω - Sφ) :=
      (StronglyMeasurable.ite
        ((measurable_fst.comp (measurable_pi_apply k)) (measurableSet_singleton true))
        stronglyMeasurable_const stronglyMeasurable_const).sub stronglyMeasurable_const
    exact MemLp.of_bound hsm.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ prop1NullShat_norm_le_one (ω k).1)
  have hShat_cond : ∀ k, μ[prop1NullShat k | ℱ k] =ᵐ[μ] fun _ ↦ Sφ := fun k ↦ by
    let g : Bool × ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun p ↦ prop1NullShatFun p.1
    have hg_sm : StronglyMeasurable g :=
      StronglyMeasurable.ite (measurable_fst (measurableSet_singleton true))
        stronglyMeasurable_const stronglyMeasurable_const
    have hg_int : Integrable g prop1NullPairMeasure := by
      refine Integrable.of_bound hg_sm.aestronglyMeasurable 2 (ae_of_all _ fun p ↦ ?_)
      have h1 : ‖g p - Sφ‖ ≤ 1 := prop1NullShat_norm_le_one p.1
      have h2 : ‖Sφ‖ ≤ 1 := by
        rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
        have hid : Sφ.toEuclideanLin x = x := by
          ext i; fin_cases i <;> simp [Sφ, Matrix.toEuclideanLin]
        simp [hid]
      calc ‖g p‖ = ‖(g p - Sφ) + Sφ‖ := by simp
        _ ≤ ‖g p - Sφ‖ + ‖Sφ‖ := norm_add_le _ _
        _ ≤ 2 := by linarith
    have hint : ∫ p, g p ∂prop1NullPairMeasure = Sφ := by
      rw [prop1NullPairMeasure, integral_prod g hg_int]
      simp only [g, integral_const, probReal_univ, one_smul]; rw [integral_fairCoinMeasure]
      ext i j; fin_cases i <;> fin_cases j <;> simp [prop1NullShatFun, Sφ]
    have hcond := condExp_eval_preFiltration_general_ae_eq prop1NullPairMeasure hg_sm k
    rw [hint] at hcond; exact hcond
  have hShat_sq : ∀ k, ∫ ω, ‖prop1NullShat k ω - Sφ‖ ^ 2 ∂μ ≤ 1 := fun k ↦ by
    have hpt : ∀ ω, ‖prop1NullShat k ω - Sφ‖ ^ 2 ≤ 1 := fun ω ↦ by
      have h1 : ‖prop1NullShat k ω - Sφ‖ ≤ 1 := prop1NullShat_norm_le_one (ω k).1
      nlinarith [norm_nonneg (prop1NullShat k ω - Sφ)]
    have hint : Integrable (fun ω ↦ ‖prop1NullShat k ω - Sφ‖ ^ 2) μ :=
      (hShat_mem k).integrable_norm_pow (by norm_num)
    exact (integral_mono hint (integrable_const _) hpt).trans_eq (by simp)
  have hShat_cond_var :
      ∀ k, μ[fun ω ↦ ‖prop1NullShat k ω - Sφ‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ 1 := fun k ↦ by
    have hint : Integrable (fun ω ↦ ‖prop1NullShat k ω - Sφ‖ ^ 2) μ :=
      (hShat_mem k).integrable_norm_pow (by norm_num)
    have hpt : ∀ ω, ‖prop1NullShat k ω - Sφ‖ ^ 2 ≤ (1 : ℝ) := fun ω ↦ by
      have h1 : ‖prop1NullShat k ω - Sφ‖ ≤ 1 := prop1NullShat_norm_le_one (ω k).1
      nlinarith [norm_nonneg (prop1NullShat k ω - Sφ)]
    exact (condExp_mono hint (integrable_const (1 : ℝ)) (ae_of_all _ hpt)).trans_eq
      (EventuallyEq.of_eq (condExp_const (μ := μ) (ℱ.le k) (1 : ℝ)))
  have hnoise_prop : ∀ k, MemLp (fun ω ↦ prop1NullAlpha (k + 1) ω • prop1NullNu (k + 1) ω) 2 μ ∧
      μ[(fun ω ↦ prop1NullAlpha (k + 1) ω • prop1NullNu (k + 1) ω) | ℱ k] =ᵐ[μ] 0 := by
    intro k
    let g : Bool × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ unitClamp p.2 • prop1NullNuFun p.1
    have heq : (fun ω ↦ prop1NullAlpha (k + 1) ω • prop1NullNu (k + 1) ω) =
        prop1NullB (k + 1) • fun ω ↦ g (ω k) := by
      ext ω i; simp [prop1NullAlpha, prop1NullNu, g, smul_smul]
    have hg_meas : Measurable g :=
      ((measurable_snd.min measurable_const).max measurable_const).smul
        ((@Measurable.of_discrete Bool _ ⊤ _ _ prop1NullNuFun).comp measurable_fst)
    have hg_int : Integrable g prop1NullPairMeasure :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
        rw [norm_smul, Real.norm_eq_abs, prop1NullNuFun_norm, mul_one]
        exact abs_unitClamp_le_one _)
    have hg_mean : ∫ p, g p ∂prop1NullPairMeasure = 0 := by
      rw [prop1NullPairMeasure, integral_prod g hg_int]
      have hinner : ∀ b : Bool, ∫ r, unitClamp r • prop1NullNuFun b ∂unifIntervalMeasure = 0 :=
        fun b ↦ by rw [integral_smul_const, integral_unitClamp_eq_zero, zero_smul]
      simp only [g, hinner, integral_zero]
    have hg_cond0 : μ[fun ω ↦ g (ω k) | ℱ k] =ᵐ[μ] 0 := by
      have hcond :=
        condExp_eval_preFiltration_general_ae_eq prop1NullPairMeasure hg_meas.stronglyMeasurable k
      rw [hg_mean] at hcond; exact hcond
    have hb_meas : StronglyMeasurable[ℱ k] (prop1NullB (k + 1)) := by
      have hset : MeasurableSet[ℱ k] {ω | ‖prop1NullQ k ω‖ ≤ (1 / 4 : ℝ)} :=
        measurableSet_le ((stronglyAdapted_prop1NullQ k).norm.measurable) measurable_const
      exact (Measurable.ite hset measurable_const measurable_const).stronglyMeasurable
    have hgω_int : Integrable (fun ω ↦ g (ω k)) μ :=
      Integrable.of_bound (hg_meas.comp (measurable_pi_apply k)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by dsimp only [g]; rw [norm_smul, Real.norm_eq_abs,
          prop1NullNuFun_norm, mul_one]; exact abs_unitClamp_le_one _)
    have hb_bdd : ∀ ω, ‖prop1NullB (k + 1) ω‖ ≤ 1 / (2 * prop1NullGamma (k + 1)) := fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp only [prop1NullB]
      rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero _))]
      split_ifs
      · dsimp only [prop1NullGamma]; rw [abs_of_nonneg (by positivity)]
      · simp only [abs_zero]; dsimp only [prop1NullGamma]; positivity
    have hbg_int : Integrable (prop1NullB (k + 1) • fun ω ↦ g (ω k)) μ :=
      hgω_int.bdd_smul (1 / (2 * prop1NullGamma (k + 1)))
        ((hb_meas.mono (ℱ.le k)).aestronglyMeasurable) (ae_of_all _ hb_bdd)
    have hnoise_mem : MemLp (fun ω ↦ prop1NullAlpha (k + 1) ω • prop1NullNu (k + 1) ω) 2 μ := by
      rw [heq]
      refine MemLp.of_bound hbg_int.aestronglyMeasurable (1 / (2 * prop1NullGamma (k + 1)))
        (ae_of_all _ fun ω ↦ ?_)
      have hg_bdd : ‖g (ω k)‖ ≤ 1 := by
        dsimp only [g]; rw [norm_smul, Real.norm_eq_abs, prop1NullNuFun_norm, mul_one]
        exact abs_unitClamp_le_one _
      change ‖prop1NullB (k + 1) ω • g (ω k)‖ ≤ 1 / (2 * prop1NullGamma (k + 1))
      rw [norm_smul]
      calc ‖prop1NullB (k + 1) ω‖ * ‖g (ω k)‖
          ≤ (1 / (2 * prop1NullGamma (k + 1))) * 1 :=
            mul_le_mul (hb_bdd ω) hg_bdd (norm_nonneg _) (by dsimp [prop1NullGamma]; positivity)
        _ = 1 / (2 * prop1NullGamma (k + 1)) := mul_one _
    have hpull := condExp_smul_of_aestronglyMeasurable_left (m := ℱ k)
      hb_meas.aestronglyMeasurable hbg_int hgω_int
    refine ⟨hnoise_mem, ?_⟩
    rw [heq]
    filter_upwards [hpull, hg_cond0] with ω h1 h2
    simp only [Pi.zero_apply] at h2 ⊢
    change μ[prop1NullB (k + 1) • fun ω ↦ g (ω k) | ℱ k] ω = 0
    rw [h1]; change prop1NullB (k + 1) ω • μ[fun ω ↦ g (ω k) | ℱ k] ω = 0; rw [h2, smul_zero]
  have hnot_conv : ∀ᵐ ω ∂μ, ¬ ∃ qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u,
      Tendsto (fun k ↦ prop1NullQ k ω) atTop (𝓝 qStar) := by
    let E : ℕ → Set (ℕ → Bool × ℝ) := fun k ↦ {ω | (1 / 2 : ℝ) ≤ |(ω k).2|}
    have hs_meas : MeasurableSet {x : ℝ | (1 / 2 : ℝ) ≤ |x|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
      hs_meas.preimage (measurable_snd.comp (measurable_pi_apply k))
    have hE_indep : iIndepSet E μ := by
      have hind := iIndepFun_infinitePi (ι := ℕ) (P := fun _ ↦ prop1NullPairMeasure)
        (X := fun _ p ↦ p.2) (fun _ ↦ measurable_snd)
      rw [iIndepSet_iff_meas_biInter hE_meas]
      exact fun S ↦ hind.meas_biInter (S := S) (s := E) fun k _ ↦
        ⟨{x : ℝ | (1 / 2 : ℝ) ≤ |x|}, hs_meas, rfl⟩
    have hE_prob : ∀ k, μ (E k) = 1 / 2 := fun k ↦ by
      have hmap : Measure.map (fun ω : ℕ → Bool × ℝ ↦ (ω k).2) μ = unifIntervalMeasure := by
        rw [show (fun ω : ℕ → Bool × ℝ ↦ (ω k).2) = Prod.snd ∘ (fun ω ↦ ω k) by rfl,
          ← Measure.map_map measurable_snd (measurable_pi_apply k),
          Measure.infinitePi_map_eval (fun _ ↦ prop1NullPairMeasure) k]
        exact Measure.snd_prod
      have hpre : E k = (Prod.snd ∘ fun ω : ℕ → Bool × ℝ ↦ ω k) ⁻¹'
          {x : ℝ | (1 / 2 : ℝ) ≤ |x|} := rfl
      rw [hpre, ← Measure.map_apply (measurable_snd.comp (measurable_pi_apply k)) hs_meas]
      exact hmap ▸ unifIntervalMeasure_abs_ge_half
    have hlimsup : μ (limsup E atTop) = 1 :=
      measure_limsup_eq_one hE_meas hE_indep (by
        simp_rw [hE_prob]; exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num))
    have hlim_meas : MeasurableSet (limsup E atTop) := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦
        hE_meas _
    have hfreq : ∀ᵐ ω ∂μ, ∃ᶠ k in atTop, (1 / 2 : ℝ) ≤ |(ω k).2| := by
      have hae : (limsup E atTop : Set (ℕ → Bool × ℝ)) =ᵐ[μ] Set.univ := by
        rw [ae_eq_univ, measure_compl hlim_meas (measure_ne_top _ _), hlimsup, measure_univ]
        exact tsub_self 1
      filter_upwards [hae] with ω hω
      have hmem : ω ∈ limsup E atTop := by rw [hω]; trivial
      rw [Filter.limsup_eq_iInf_iSup_of_nat] at hmem
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
        exists_prop] at hmem
      exact Filter.frequently_atTop.mpr hmem
    filter_upwards [hfreq] with ω hfreq_ω ⟨qStar, hqStar, hlim⟩
    rw [hopt, Set.mem_singleton_iff] at hqStar; subst hqStar
    have hzero : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> simp
    rw [hzero] at hlim
    obtain ⟨N, hN⟩ := ((by simpa using hlim.norm : Tendsto (fun k ↦ ‖prop1NullQ k ω‖) atTop
      (𝓝 0)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).exists_forall_of_atTop
    obtain ⟨k, hkN, hk_half⟩ := hfreq_ω.forall_exists_of_atTop N
    have hqk_lt : ‖prop1NullQ k ω‖ < 1 / 8 := hN k hkN
    have hqk1_lt : ‖prop1NullQ (k + 1) ω‖ < 1 / 8 := hN (k + 1) (by omega)
    have hqk_le : ‖prop1NullQ k ω‖ ≤ 1 / 4 := by linarith
    have huc_ge : (1 / 2 : ℝ) ≤ |unitClamp (ω k).2| :=
      (abs_unitClamp_ge_half_iff (ω k).2).mpr hk_half
    have hγ_pos : 0 < prop1NullGamma (k + 1) := by dsimp [prop1NullGamma]; positivity
    have hb_val : prop1NullB (k + 1) ω = 1 / (2 * prop1NullGamma (k + 1)) :=
      prop1NullB_eq_of_le hqk_le
    have hga_abs : (1 / 4 : ℝ) ≤ |prop1NullGamma (k + 1) * prop1NullAlpha (k + 1) ω| := by
      have hEq : prop1NullGamma (k + 1) * prop1NullAlpha (k + 1) ω =
          (1 / 2 : ℝ) * unitClamp (ω k).2 := by
        simp only [prop1NullAlpha, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, hb_val]
        field_simp [hγ_pos.ne']
      rw [hEq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    have hstep_coord : ∀ j : Fin 2, |prop1NullQ k ω j| ≤ 1 / 4 →
        prop1NullQ k ω j + prop1NullGamma (k + 1) * prop1NullAlpha (k + 1) ω =
          prop1NullQ (k + 1) ω j → 1 / 8 < ‖prop1NullQ (k + 1) ω‖ := by
      intro j _ hqj
      have hqj_prev : |prop1NullQ k ω j| < 1 / 8 :=
        (PiLp.norm_apply_le (prop1NullQ k ω) j).trans_lt hqk_lt
      have htri := abs_sub_abs_le_abs_sub
        (prop1NullGamma (k + 1) * prop1NullAlpha (k + 1) ω) (-prop1NullQ k ω j)
      rw [sub_neg_eq_add, add_comm] at htri
      have hga' : |prop1NullGamma (k + 1) * prop1NullAlpha (k + 1) ω| =
          |prop1NullGamma (1 + k) * prop1NullAlpha (1 + k) ω| := by rw [Nat.add_comm]
      have hsum : |prop1NullGamma (1 + k) * prop1NullAlpha (1 + k) ω + prop1NullQ k ω j| =
          |prop1NullQ (k + 1) ω j| := by rw [add_comm, Nat.add_comm 1 k, hqj]
      rw [abs_neg] at htri
      exact (by linarith [htri, hga', hsum] : 1 / 8 < |prop1NullQ (k + 1) ω j|).trans_le
        (PiLp.norm_apply_le (prop1NullQ (k + 1) ω) j)
    have hbig : 1 / 8 < ‖prop1NullQ (k + 1) ω‖ := by
      cases hbool : (ω k).1
      · refine hstep_coord 0 ((PiLp.norm_apply_le (prop1NullQ k ω) 0).trans hqk_le) ?_
        have hclamp0 := (prop1Null_null_clamp
          ((PiLp.norm_apply_le (prop1NullQ k ω) 0).trans hqk_le)
          (by norm_num : (-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1)).1
        simp only [prop1NullQ, prop1NullStep, prop1NullShat, prop1NullShatFun, prop1NullNuFun,
          prop1NullEtaLo, prop1NullEtaHi, hbool, Bool.false_eq_true, ↓reduceIte,
          onlineFeedbackNext_false, modifiedStepTilde_apply, Matrix.transpose_apply,
          Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply, PiLp.neg_apply, PiLp.zero_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, prop1NullAlpha, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, Nat.add_sub_cancel, hb_val]
        norm_num
        split_ifs with h
        · rw [hclamp0]; ring
        · exact absurd hqk_le h
      · refine hstep_coord 1 ((PiLp.norm_apply_le (prop1NullQ k ω) 1).trans hqk_le) ?_
        have hclamp1 := (prop1Null_null_clamp
          ((PiLp.norm_apply_le (prop1NullQ k ω) 1).trans hqk_le)
          (by norm_num : (-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1)).1
        simp only [prop1NullQ, prop1NullStep, prop1NullShat, prop1NullShatFun, prop1NullNuFun,
          prop1NullEtaLo, prop1NullEtaHi, hbool, ↓reduceIte, onlineFeedbackNext_false,
          modifiedStepTilde_apply, Matrix.transpose_apply, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          PiLp.neg_apply, PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          prop1NullAlpha, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel, hb_val]
        norm_num
        split_ifs with h
        · rw [hclamp1]; ring
        · exact absurd hqk_le h
    linarith
  refine ⟨Sφ, Sw, μc, vStar, q₀, l, u, a₂, prop1NullGamma, μ, ℱ, prop1NullQ, v, ηLo, ηHi,
    prop1NullShat, prop1NullNu, prop1NullAlpha, prop1NullB,
    rfl, rfl, fun i ↦ by fin_cases i <;> norm_num [vStar], rfl, rfl, rfl,
    by simp [linearVoltageMap_apply, Sφ, Sw, μc, vStar, q₀], hopt,
    by norm_num [a₂], by norm_num [a₂], hprob_μ,
    fun k ↦ by dsimp only [prop1NullGamma]; positivity, hrm, rfl,
    stronglyAdapted_prop1NullQ, hv_adp, prop1NullQ_mem_box, fun _ _ ↦ rfl,
    fun k ω i ↦ (prop1Null_eta_pos_lt (prop1NullQ_interior k ω)).1 i,
    fun k ω i ↦ (prop1Null_eta_pos_lt (prop1NullQ_interior k ω)).2 i,
    fun k ω ↦ by
      dsimp only [v, Sφ, Sw, μc, vStar, l, u, ηLo, ηHi]
      rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero k)),
        ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero k)), Nat.add_sub_cancel]
      exact prop1NullQ_succ k ω,
    hShat_mem, hShat_cond, fun k ω ↦ prop1NullShat_norm_le_one (ω k).1, hShat_sq, hShat_cond_var,
    fun k ω ↦ ⟨prop1NullNuFun_mem_nullSpace (ω k).1, prop1NullNuFun_norm (ω k).1⟩,
    fun k ω ↦ ?_, fun k ↦ (hnoise_prop k).1, fun k ↦ (hnoise_prop k).2, hnot_conv⟩
  have hm3 := prop1NullQ_m3_bounds k ω
  have hv_sub : vStar - v k ω = -prop1NullQ k ω := by
    ext i; fin_cases i <;>
      simp [v, vStar, linearVoltageMap_apply, Sφ, Sw, μc, Matrix.toEuclideanLin]
  dsimp only [ηLo, ηHi, l, u]
  rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero k)),
    ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero k)), Nat.add_sub_cancel, hv_sub]
  exact hm3

end Prop1UnboundedNullSpace

end Papers.arxiv_2303_08164

end
