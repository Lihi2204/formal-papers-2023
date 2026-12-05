module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Monteiro Paes, Ananda Theertha
   Suresh, Alex Beutel, Flavio P. Calmon, Ahmad Beirami, "Multi-Group Fairness Evaluation via
   Conditional Value-at-Risk Testing", arXiv:2312.03867 (v2), https://arxiv.org/abs/2312.03867,
   DOI: https://doi.org/10.1109/JSAIT.2024.3397741. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03867.Definitions
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Converse (Sample Complexity Lower Bound) for Max-Gap Multi-Group Fairness Testing

Formalization of Appendix A (`lem:CloseDistributions_apx`), Section 3 (`prop:hyptest_lower_bound`),
and boundary and statement-discrepancy counterexamples for `arXiv:2312.03867v2`.

## Main results
1. **Product-measure bridges**: `toMeasure_iidProductPMF`,
   `one_sub_probTvDist_le_two_mul_testErrorProb`,
   `one_sub_sqrt_two_mul_one_sub_pow_le_two_mul_testErrorProb`.
2. **Close distributions (`lem:CloseDistributions_apx`, repaired)**: `auditBinaryPMF`,
   `maxGapPerturbedCond`, `maxGapPerturbedPMF`, and `closeDistributions_maxGap_of_le` under
   `(3 ≤ |𝒢| ∧ ε ∈ [0, 1/2]) ∨ (2 ≤ |𝒢| ∧ ε ∈ [0, 495/1000])`.
3. **Max-gap converse (`prop:hyptest_lower_bound`, repaired)**: `prop_maxGap_error_lower_bound`
   for all `2 ≤ |𝒢|` and `ε ∈ [0, 1/2]`, `prop_maxGap_sample_complexity`
   (`maxGap_sample_complexity_const_pos`), and `prop_maxGap_sample_complexity_eo`.
4. **Boundary and statement-discrepancy counterexamples**: `erratum_closeDistributions_card_one`,
   `erratum_closeDistributions_card_two_half`, `erratum_closeDistributions_asymmetric_formula`,
   and `erratum_prop2_zero_weight_counterexample`.
-/

public section

namespace Papers.arxiv_2312_03867

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset InformationTheory

section ProductMeasureBridge
variable {Z : Type*}

/-- The measure associated to `iidProductPMF P n` is `Measure.pi (fun _ : Fin n ↦ P.toMeasure)`. -/
theorem toMeasure_iidProductPMF [Finite Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (P : PMF Z) (n : ℕ) :
    (iidProductPMF P n).toMeasure = Measure.pi fun _ : Fin n ↦ P.toMeasure := by
  refine Measure.ext_of_singleton fun ω ↦ ?_
  rw [(iidProductPMF P n).toMeasure_apply_singleton ω (measurableSet_singleton ω),
    iidProductPMF_apply, Measure.pi_singleton]
  exact Finset.prod_congr rfl fun i _ ↦
    (P.toMeasure_apply_singleton (ω i) (measurableSet_singleton (ω i))).symm

/-- Le Cam's two-point testing lower bound: `1 - probTvDist (P₀^n) (P₁^n) ≤ 2 * testErrorProb`. -/
theorem one_sub_probTvDist_le_two_mul_testErrorProb [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (P₀ P₁ : PMF Z) (n : ℕ) (ψ : DecisionRule Z n) :
    1 - probTvDist (Measure.pi fun _ : Fin n ↦ P₀.toMeasure)
        (Measure.pi fun _ : Fin n ↦ P₁.toMeasure) ≤ 2 * testErrorProb P₀ P₁ n ψ := by
  set μ : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ P₀.toMeasure
  set ν : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ P₁.toMeasure
  have hsing (Q : PMF Z) (ω : Fin n → Z) :
      (iidProductPMF Q n ω).toReal = (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real {ω} := by
    rw [← toMeasure_iidProductPMF Q n, measureReal_def,
      (iidProductPMF Q n).toMeasure_apply_singleton ω (measurableSet_singleton ω)]
  rw [probTvDist_eq_one_sub_sum_min μ ν, sub_sub_cancel, testErrorProb_def,
    mul_div_cancel₀ _ (by norm_num), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  rw [hsing P₀ ω, hsing P₁ ω]; cases ψ ω <;> simp [μ, ν]

/-- Product-Hellinger testing lower bound via `hellingerAffinity ^ n`. -/
theorem one_sub_sqrt_two_mul_one_sub_pow_le_two_mul_testErrorProb [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (P₀ P₁ : PMF Z) (n : ℕ) (ψ : DecisionRule Z n) :
    1 - √(2 * (1 - hellingerAffinity P₀.toMeasure P₁.toMeasure ^ n)) ≤
      2 * testErrorProb P₀ P₁ n ψ := by
  have htv := probTvDist_pi_le_sqrt_two_mul_one_sub_pow P₀.toMeasure P₁.toMeasure n
  linarith [one_sub_probTvDist_le_two_mul_testErrorProb P₀ P₁ n ψ]

end ProductMeasureBridge

section CloseDistributions

/-- Explicit audit distribution supported on `{x₀} × 𝒢 × {false} × Bool` with uniform group
marginal `1 / |𝒢|` and conditional positive-prediction probability `Pr(Ŷ = 1 | G = g) = p g`. -/
noncomputable def auditBinaryPMF {X G : Type*} [Fintype X] [Fintype G] [Nonempty G]
    (x₀ : X) (p : G → ℝ) (hp : ∀ g : G, p g ∈ Set.Icc (0 : ℝ) 1) : PMF (AuditOutcome X G) := by
  classical
  let f : AuditOutcome X G → ℝ := fun z ↦ if z.feat = x₀ ∧ z.label = false then
    (Fintype.card G : ℝ)⁻¹ * (if z.pred then p z.group else 1 - p z.group) else 0
  have hf_nn : ∀ z, 0 ≤ f z := fun z ↦ by
    dsimp [f]; split_ifs
    · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hp z.group).1
    · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sub_nonneg.mpr (hp z.group).2)
    · exact le_rfl
  have hf_sum : ∑ z : AuditOutcome X G, ENNReal.ofReal (f z) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hf_nn z]
    have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    rw [show ∑ z : AuditOutcome X G, f z = 1 by
      simp_rw [f, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x₀ _ (fun hx0 ↦ absurd (Finset.mem_univ x₀) hx0)]
      · simp only [AuditOutcome.feat_apply, AuditOutcome.label_apply, AuditOutcome.pred_apply,
          AuditOutcome.group_apply, Fintype.sum_bool, true_and, Bool.true_eq_false, ↓reduceIte,
          Bool.false_eq_true, add_zero, zero_add]
        simp_rw [show ∀ g : G, (Fintype.card G : ℝ)⁻¹ * p g + (Fintype.card G : ℝ)⁻¹ * (1 - p g) =
          (Fintype.card G : ℝ)⁻¹ from fun _ ↦ by ring, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
      · exact fun x _ hx ↦ by simp [hx], ENNReal.ofReal_one]
  exact PMF.ofFintype (fun z ↦ ENNReal.ofReal (f z)) hf_sum

lemma toReal_auditBinaryPMF_apply {X G : Type*} [Fintype X] [Fintype G] [Nonempty G]
    [DecidableEq X] (x₀ : X) (p : G → ℝ) (hp : ∀ g : G, p g ∈ Set.Icc (0 : ℝ) 1)
    (z : AuditOutcome X G) : (auditBinaryPMF x₀ p hp z).toReal = if z.feat = x₀ ∧ z.label = false
      then (Fintype.card G : ℝ)⁻¹ * (if z.pred then p z.group else 1 - p z.group) else 0 := by
  classical
  unfold auditBinaryPMF; simp only [PMF.ofFintype_apply]; rw [ENNReal.toReal_ofReal]
  · split_ifs <;> rfl
  · split_ifs
    · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hp z.group).1
    · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sub_nonneg.mpr (hp z.group).2)
    · exact le_rfl

lemma toReal_auditBinaryPMF_of_label_true {X G : Type*} [Fintype X] [Fintype G] [Nonempty G]
    (x₀ : X) (p : G → ℝ) (hp : ∀ g : G, p g ∈ Set.Icc (0 : ℝ) 1)
    {z : AuditOutcome X G} (hy : z.label = true) : (auditBinaryPMF x₀ p hp z).toReal = 0 := by
  classical
  rw [toReal_auditBinaryPMF_apply, ite_eq_right]
  exact fun h ↦ absurd (hy.symm.trans h.2) (by decide)

lemma groupMarginal_auditBinaryPMF {X G : Type*} [Fintype X] [Fintype G] [Nonempty G]
    (x₀ : X) (p : G → ℝ) (hp : ∀ g : G, p g ∈ Set.Icc (0 : ℝ) 1) (g : G) :
    groupMarginal (auditBinaryPMF x₀ p hp) AuditOutcome.group g = (Fintype.card G : ℝ)⁻¹ := by
  classical
  rw [groupMarginal_apply]; simp_rw [toReal_auditBinaryPMF_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x₀ _ (fun hx0 ↦ absurd (Finset.mem_univ x₀) hx0),
    Finset.sum_eq_single g _ (fun hg ↦ absurd (Finset.mem_univ g) hg)]
  · simp only [AuditOutcome.feat_apply, AuditOutcome.group_apply, AuditOutcome.label_apply,
      AuditOutcome.pred_apply, true_and, Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true,
      add_zero, zero_add, Fintype.sum_bool]; ring
  · exact fun g' _ hg' ↦ by simp [hg']
  · exact fun x _ hx ↦ by simp [hx]

lemma condGroupQoS_auditBinaryPMF {X G : Type*} [Fintype X] [Fintype G] [Nonempty G]
    (x₀ : X) (p : G → ℝ) (hp : ∀ g : G, p g ∈ Set.Icc (0 : ℝ) 1) (g : G) :
    condGroupQoS (auditBinaryPMF x₀ p hp) AuditOutcome.group predIndicator g = p g := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hmarg : groupMarginal (auditBinaryPMF x₀ p hp) AuditOutcome.group g ≠ 0 := by
    rw [groupMarginal_auditBinaryPMF]; exact inv_ne_zero hcard_pos.ne'
  rw [condGroupQoS_eq_div hmarg, groupMarginal_auditBinaryPMF]
  simp_rw [toReal_auditBinaryPMF_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x₀ _ (fun hx0 ↦ absurd (Finset.mem_univ x₀) hx0),
    Finset.sum_eq_single g _ (fun hg ↦ absurd (Finset.mem_univ g) hg)]
  · simp only [AuditOutcome.feat_apply, AuditOutcome.group_apply, AuditOutcome.label_apply,
      AuditOutcome.pred_apply, predIndicator_apply, true_and, Bool.true_eq_false, ↓reduceIte,
      Bool.false_eq_true, mul_one, mul_zero, add_zero, zero_add, Fintype.sum_bool]
    field_simp [hcard_pos.ne']
  · exact fun g' _ hg' ↦ by simp [hg']
  · exact fun x _ hx ↦ by simp [hx]

private lemma sum_label_false_auditBinaryPMF {X G : Type*} [Fintype X] [Fintype G] [Nonempty G]
    (x₀ : X) (p : G → ℝ) (hp : ∀ g : G, p g ∈ Set.Icc (0 : ℝ) 1) :
    (∑ z : AuditOutcome X G, if z.label = false then (auditBinaryPMF x₀ p hp z).toReal else 0) =
      1 := by
  rw [← (auditBinaryPMF x₀ p hp).sum_toReal_eq_one]
  exact Finset.sum_congr rfl fun z _ ↦ by
    cases hy : z.label <;> simp [hy, toReal_auditBinaryPMF_of_label_true x₀ p hp]

lemma label_false_prob_pos_auditBinaryPMF {X G : Type*} [Fintype X] [Fintype G] [Nonempty G]
    (x₀ : X) (p : G → ℝ) (hp : ∀ g : G, p g ∈ Set.Icc (0 : ℝ) 1) :
    0 < ∑ z : AuditOutcome X G,
      if z.label = false then (auditBinaryPMF x₀ p hp z).toReal else 0 := by
  linarith [sum_label_false_auditBinaryPMF x₀ p hp]

lemma condLabelPMF_false_auditBinaryPMF {X G : Type*} [Fintype X] [Fintype G] [Nonempty G]
    (x₀ : X) (p : G → ℝ) (hp : ∀ g : G, p g ∈ Set.Icc (0 : ℝ) 1)
    (hy₀ : 0 < ∑ z : AuditOutcome X G,
      if z.label = false then (auditBinaryPMF x₀ p hp z).toReal else 0) :
    condLabelPMF (auditBinaryPMF x₀ p hp) false hy₀ = auditBinaryPMF x₀ p hp := by
  ext z; rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ z) (PMF.apply_ne_top _ z),
    condLabelPMF_apply, sum_label_false_auditBinaryPMF, div_one]
  cases hy : z.label <;> simp [hy, toReal_auditBinaryPMF_of_label_true x₀ p hp]

lemma hellingerAffinity_auditBinaryPMF {X G : Type*} [Fintype X] [Fintype G] [Nonempty G]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace G]
    [MeasurableSingletonClass G] (x₀ : X) (p q : G → ℝ)
    (hp : ∀ g : G, p g ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ g : G, q g ∈ Set.Icc (0 : ℝ) 1) :
    hellingerAffinity (auditBinaryPMF x₀ p hp).toMeasure (auditBinaryPMF x₀ q hq).toMeasure =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, (√(p g * q g) + √((1 - p g) * (1 - q g))) := by
  classical
  rw [hellingerAffinity_eq_sum_sqrt]
  have hreal (r : G → ℝ) (hr : ∀ g, r g ∈ Set.Icc (0 : ℝ) 1) (z : AuditOutcome X G) :
      (auditBinaryPMF x₀ r hr).toMeasure.real {z} = (auditBinaryPMF x₀ r hr z).toReal := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z)]
  simp_rw [hreal p hp, hreal q hq, toReal_auditBinaryPMF_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x₀ _ (fun hx0 ↦ absurd (Finset.mem_univ x₀) hx0), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [AuditOutcome.feat_apply, AuditOutcome.label_apply, AuditOutcome.pred_apply,
      AuditOutcome.group_apply, Fintype.sum_bool, true_and, Bool.true_eq_false, ↓reduceIte,
      Bool.false_eq_true, mul_zero, Real.sqrt_zero, add_zero, zero_add]
    have hscale (a b : ℝ) : √(((Fintype.card G : ℝ)⁻¹ * a) * ((Fintype.card G : ℝ)⁻¹ * b)) =
        (Fintype.card G : ℝ)⁻¹ * √(a * b) := by
      rw [show ((Fintype.card G : ℝ)⁻¹ * a) * ((Fintype.card G : ℝ)⁻¹ * b) =
          (Fintype.card G : ℝ)⁻¹ ^ 2 * (a * b) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (Nat.cast_nonneg _))]
    rw [hscale, hscale, ← mul_add]
  · exact fun x _ hx ↦ by simp [hx]

/-- Symmetric conditional prediction profile for repaired Lemma 1 (`lem:CloseDistributions_apx`):
`1/2 + ε` on `g₀` and `1/2 - ε / (|𝒢| - 1)` on `g ≠ g₀`. -/
noncomputable def maxGapPerturbedCond {G : Type*} [Fintype G] [DecidableEq G]
    (g₀ : G) (ε : ℝ) (g : G) : ℝ :=
  if g = g₀ then 1 / 2 + ε else 1 / 2 - ε / ((Fintype.card G : ℝ) - 1)

lemma maxGapPerturbedCond_def {G : Type*} [Fintype G] [DecidableEq G] (g₀ : G) (ε : ℝ) :
    maxGapPerturbedCond g₀ ε =
      fun g ↦ if g = g₀ then 1 / 2 + ε else 1 / 2 - ε / ((Fintype.card G : ℝ) - 1) := by rfl

@[simp] lemma maxGapPerturbedCond_apply {G : Type*} [Fintype G] [DecidableEq G]
    (g₀ : G) (ε : ℝ) (g : G) : maxGapPerturbedCond g₀ ε g =
      if g = g₀ then 1 / 2 + ε else 1 / 2 - ε / ((Fintype.card G : ℝ) - 1) := by rfl

lemma maxGapPerturbedCond_mem_Icc {G : Type*} [Fintype G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) (g₀ : G) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (g : G) :
    maxGapPerturbedCond g₀ ε g ∈ Set.Icc (0 : ℝ) 1 := by
  rw [maxGapPerturbedCond_apply]; split_ifs
  · exact ⟨by linarith, by linarith⟩
  · have hGm1 : (1 : ℝ) ≤ (Fintype.card G : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hG
      linarith
    have hdiv_le : ε / ((Fintype.card G : ℝ) - 1) ≤ 1 / 2 :=
      (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    have hdiv_nn : 0 ≤ ε / ((Fintype.card G : ℝ) - 1) := div_nonneg hε0 (by linarith)
    exact ⟨by linarith, by linarith⟩

/-- Symmetric perturbed audit distribution realizing `F_MaxGap = ε` under uniform weights. -/
noncomputable def maxGapPerturbedPMF {X G : Type*} [Fintype X] [Fintype G] [Nonempty G]
    [DecidableEq G] (hG : 2 ≤ Fintype.card G) (x₀ : X) (g₀ : G) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 2) : PMF (AuditOutcome X G) :=
  auditBinaryPMF x₀ (maxGapPerturbedCond g₀ ε) (maxGapPerturbedCond_mem_Icc hG g₀ hε0 hε1)

lemma maxGapPerturbedPMF_def {X G : Type*} [Fintype X] [Fintype G] [Nonempty G]
    [DecidableEq G] (hG : 2 ≤ Fintype.card G) (x₀ : X) (g₀ : G) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 2) : maxGapPerturbedPMF hG x₀ g₀ hε0 hε1 =
      auditBinaryPMF x₀ (maxGapPerturbedCond g₀ ε)
        (maxGapPerturbedCond_mem_Icc hG g₀ hε0 hε1) := by rfl

lemma maxGapFairness_maxGapPerturbedPMF {X G : Type*} [Fintype X] [Fintype G] [Nonempty G]
    [DecidableEq G] (hG : 2 ≤ Fintype.card G) (x₀ : X) (g₀ : G) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 2) {w : G → ℝ} (hw : ∀ g : G, w g = (Fintype.card G : ℝ)⁻¹) :
    maxGapFairness (maxGapPerturbedPMF hG x₀ g₀ hε0 hε1) AuditOutcome.group predIndicator w =
      ε := by
  have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr (by omega)
  have hGm1_ge : (1 : ℝ) ≤ (Fintype.card G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hG
    linarith
  have havg : avgQualityOfService (maxGapPerturbedPMF hG x₀ g₀ hε0 hε1)
      AuditOutcome.group predIndicator w = 1 / 2 := by
    rw [avgQualityOfService_def]
    simp_rw [hw, maxGapPerturbedPMF_def, condGroupQoS_auditBinaryPMF, maxGapPerturbedCond_apply]
    rw [← Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ g₀),
      ite_eq_left rfl]
    have hother : ∑ g ∈ Finset.univ.erase g₀,
        (if g = g₀ then 1 / 2 + ε else 1 / 2 - ε / ((Fintype.card G : ℝ) - 1)) =
        ((Fintype.card G : ℝ) - 1) * (1 / 2 - ε / ((Fintype.card G : ℝ) - 1)) := by
      rw [Finset.sum_congr rfl fun g hg ↦ ite_eq_right (Finset.ne_of_mem_erase hg),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ g₀), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hother]; field_simp [hcard_pos.ne', show (Fintype.card G : ℝ) - 1 ≠ 0 by linarith]; ring
  have hgap (g : G) : groupFairnessGap (maxGapPerturbedPMF hG x₀ g₀ hε0 hε1)
      AuditOutcome.group predIndicator w g =
      if g = g₀ then ε else ε / ((Fintype.card G : ℝ) - 1) := by
    rw [groupFairnessGap_def, havg, maxGapPerturbedPMF_def, condGroupQoS_auditBinaryPMF,
      maxGapPerturbedCond_apply]
    split_ifs
    · rw [show 1 / 2 + ε - 1 / 2 = ε by ring, abs_of_nonneg hε0]
    · rw [show 1 / 2 - ε / ((Fintype.card G : ℝ) - 1) - 1 / 2 =
        -(ε / ((Fintype.card G : ℝ) - 1)) by ring, abs_neg,
        abs_of_nonneg (div_nonneg hε0 (by linarith))]
  have hge := le_maxGapFairness (maxGapPerturbedPMF hG x₀ g₀ hε0 hε1)
    AuditOutcome.group predIndicator w g₀
  rw [hgap g₀, ite_eq_left rfl] at hge
  refine le_antisymm ((maxGapFairness_le_iff _ _ _ _ ε).mpr fun g ↦ ?_) hge
  rw [hgap g]; split_ifs <;> [exact le_rfl; exact div_le_self hε0 hGm1_ge]

private lemma sqrt_one_add_add_sqrt_one_sub_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((√(1 + x) + √(1 - x)) / 2) ^ 2 = (1 + √(1 - x ^ 2)) / 2 := by
  rw [div_pow, add_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
    show 2 * √(1 + x) * √(1 - x) = 2 * √((1 + x) * (1 - x)) by
      rw [mul_assoc, ← Real.sqrt_mul (by linarith)],
    show (1 + x) * (1 - x) = 1 - x ^ 2 by ring]; ring

private lemma sqrt_one_add_add_sqrt_one_sub_ge_large {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (3 / 10 : ℝ) * x ^ 2 ≤ (√(1 + x) + √(1 - x)) / 2 := by
  set u : ℝ := √(1 - x ^ 2)
  have hu2 : u ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  have hu1 : u ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  refine (sq_le_sq₀ (by nlinarith) (by positivity)).mp ?_
  rw [sqrt_one_add_add_sqrt_one_sub_sq hx0 hx1]
  nlinarith [hu2, mul_nonneg (sub_nonneg.mpr hu1)
    (by positivity : 0 ≤ 1 + 51 * u + 9 * u ^ 2 + 9 * u ^ 3)]

private lemma sqrt_one_add_add_sqrt_one_sub_ge_small {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hu_min : (141 / 1000 : ℝ) ^ 2 ≤ 1 - x ^ 2) :
    1 - (1 / 4 : ℝ) * x ^ 2 ≤ (√(1 + x) + √(1 - x)) / 2 := by
  set u : ℝ := √(1 - x ^ 2)
  have hu_ge : (141 / 1000 : ℝ) ≤ u := by
    rw [show (141 / 1000 : ℝ) = √((141 / 1000 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hu_min
  have hu2 : u ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  have hu1 : u ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  refine (sq_le_sq₀ (by nlinarith) (by positivity)).mp ?_
  rw [sqrt_one_add_add_sqrt_one_sub_sq hx0 hx1]
  nlinarith [hu2, mul_nonneg (sub_nonneg.mpr hu1) (by nlinarith : 0 ≤ u ^ 3 + u ^ 2 + 7 * u - 1)]

private lemma maxGapPerturbed_affinity_ge_of_bound {G : Type*} [Fintype G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) (g₀ : G) {ε c₀ : ℝ}
    (hg0 : 1 - c₀ * (2 * ε) ^ 2 ≤ (√(1 + 2 * (maxGapPerturbedCond g₀ ε g₀ - 1 / 2)) +
      √(1 - 2 * (maxGapPerturbedCond g₀ ε g₀ - 1 / 2))) / 2)
    (hother : ∀ g : G, g ≠ g₀ → 1 - (1 / 4 : ℝ) * (2 * ε / ((Fintype.card G : ℝ) - 1)) ^ 2 ≤
      (√(1 + 2 * (maxGapPerturbedCond g₀ ε g - 1 / 2)) +
        √(1 - 2 * (maxGapPerturbedCond g₀ ε g - 1 / 2))) / 2)
    (hcoeff : 4 * c₀ + 1 / ((Fintype.card G : ℝ) - 1) ≤ 2) :
    1 - 2 * ε ^ 2 / Fintype.card G ≤ (Fintype.card G : ℝ)⁻¹ * ∑ g : G,
      (√(1 + 2 * (maxGapPerturbedCond g₀ ε g - 1 / 2)) +
        √(1 - 2 * (maxGapPerturbedCond g₀ ε g - 1 / 2))) / 2 := by
  have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr (by omega)
  have hGm1_pos : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hG
    linarith
  set y : ℝ := 2 * ε / ((Fintype.card G : ℝ) - 1)
  have hsum_ge : (1 - c₀ * (2 * ε) ^ 2) + ((Fintype.card G : ℝ) - 1) * (1 - (1 / 4 : ℝ) * y ^ 2) ≤
      ∑ g : G, (√(1 + 2 * (maxGapPerturbedCond g₀ ε g - 1 / 2)) +
        √(1 - 2 * (maxGapPerturbedCond g₀ ε g - 1 / 2))) / 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ g₀)]; refine add_le_add hg0 ?_
    have hcard_er : (((Finset.univ.erase g₀).card : ℕ) : ℝ) = (Fintype.card G : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ g₀), Finset.card_univ,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hcard_er, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun g hg ↦ hother g (Finset.ne_of_mem_erase hg)
  have hident : ((1 - c₀ * (2 * ε) ^ 2) + ((Fintype.card G : ℝ) - 1) * (1 - (1 / 4 : ℝ) * y ^ 2)) /
      Fintype.card G =
      1 - (ε ^ 2 / Fintype.card G) * (4 * c₀ + 1 / ((Fintype.card G : ℝ) - 1)) := by
    dsimp [y]; field_simp [hcard_pos.ne', hGm1_pos.ne']; ring
  rw [← div_eq_inv_mul]; refine le_trans ?_ (div_le_div_of_nonneg_right hsum_ge hcard_pos.le)
  rw [hident, show 2 * ε ^ 2 / (Fintype.card G : ℝ) = (ε ^ 2 / Fintype.card G) * 2 by ring]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hcoeff (div_nonneg (sq_nonneg _) hcard_pos.le)) 1

/-- **Repaired Appendix A Lemma 1 (`lem:CloseDistributions_apx`)**: Under uniform weights
`w_g = 1 / |𝒢|`, whenever `(3 ≤ |𝒢| ∧ ε ∈ [0, 1/2])` or `(2 ≤ |𝒢| ∧ ε ∈ [0, 495/1000])`, there
exist `P₀ ∈ 𝒫₀` and `P₁ ∈ 𝒫₁(ε)` with uniform group marginals `1 / |𝒢|` and `P(Y = 0) = 1`
satisfying `hellingerSq P₀.toMeasure P₁.toMeasure ≤ 2 - 2 * (1 - 2 * ε ^ 2 / |𝒢|)`. -/
theorem closeDistributions_maxGap_of_le {X G : Type*} [Fintype X] [Nonempty X] [Fintype G]
    [Nonempty G] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace G]
    [MeasurableSingletonClass G] {ε : ℝ}
    (hreg : (3 ≤ Fintype.card G ∧ ε ∈ Set.Icc (0 : ℝ) (1 / 2)) ∨
      (2 ≤ Fintype.card G ∧ ε ∈ Set.Icc (0 : ℝ) (495 / 1000)))
    {w : G → ℝ} (hw : ∀ g : G, w g = (Fintype.card G : ℝ)⁻¹) :
    ∃ P₀ P₁ : PMF (AuditOutcome X G),
      (∀ g : G, groupMarginal P₀ AuditOutcome.group g = (Fintype.card G : ℝ)⁻¹) ∧
      (∀ g : G, groupMarginal P₁ AuditOutcome.group g = (Fintype.card G : ℝ)⁻¹) ∧
      P₀ ∈ nullRegion (fun P ↦ maxGapFairness P AuditOutcome.group predIndicator w) ∧
      P₁ ∈ altRegion (fun P ↦ maxGapFairness P AuditOutcome.group predIndicator w) ε ∧
      (∃ hy₀ : 0 < ∑ z : AuditOutcome X G, if z.label = false then (P₀ z).toReal else 0,
        condLabelPMF P₀ false hy₀ = P₀) ∧
      (∃ hy₁ : 0 < ∑ z : AuditOutcome X G, if z.label = false then (P₁ z).toReal else 0,
        condLabelPMF P₁ false hy₁ = P₁) ∧
      hellingerSq P₀.toMeasure P₁.toMeasure ≤ 2 - 2 * (1 - 2 * ε ^ 2 / Fintype.card G) := by
  classical
  have hG : 2 ≤ Fintype.card G := by rcases hreg with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hε0 : 0 ≤ ε := by rcases hreg with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h.1
  have hε1 : ε ≤ 1 / 2 := by rcases hreg with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h.2; linarith [h.2]]
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨g₀⟩ := ‹Nonempty G›
  set P₀ := maxGapPerturbedPMF hG x₀ g₀ le_rfl (by norm_num)
  set P₁ := maxGapPerturbedPMF hG x₀ g₀ hε0 hε1
  refine ⟨P₀, P₁, fun g ↦ groupMarginal_auditBinaryPMF x₀ _ _ g,
    fun g ↦ groupMarginal_auditBinaryPMF x₀ _ _ g,
    (mem_nullRegion_iff).mpr (maxGapFairness_maxGapPerturbedPMF hG x₀ g₀ le_rfl (by norm_num) hw),
    (mem_altRegion_iff).mpr (maxGapFairness_maxGapPerturbedPMF hG x₀ g₀ hε0 hε1 hw).ge,
    ⟨label_false_prob_pos_auditBinaryPMF x₀ _ _, condLabelPMF_false_auditBinaryPMF x₀ _ _ _⟩,
    ⟨label_false_prob_pos_auditBinaryPMF x₀ _ _, condLabelPMF_false_auditBinaryPMF x₀ _ _ _⟩, ?_⟩
  rw [hellingerSq_eq_two_mul_one_sub_hellingerAffinity]
  have haff_eq : hellingerAffinity P₀.toMeasure P₁.toMeasure = (Fintype.card G : ℝ)⁻¹ * ∑ g : G,
      (√(1 + 2 * (maxGapPerturbedCond g₀ ε g - 1 / 2)) +
        √(1 - 2 * (maxGapPerturbedCond g₀ ε g - 1 / 2))) / 2 := by
    dsimp [P₀, P₁]
    rw [maxGapPerturbedPMF_def, maxGapPerturbedPMF_def, hellingerAffinity_auditBinaryPMF]
    congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hq := maxGapPerturbedCond_mem_Icc hG g₀ hε0 hε1 g
    rw [show maxGapPerturbedCond g₀ (0 : ℝ) g = 1 / 2 by simp [maxGapPerturbedCond_apply],
      show (1 / 2 : ℝ) * maxGapPerturbedCond g₀ ε g =
        (1 + 2 * (maxGapPerturbedCond g₀ ε g - 1 / 2)) / 4 by ring,
      show (1 - (1 / 2 : ℝ)) * (1 - maxGapPerturbedCond g₀ ε g) =
        (1 - 2 * (maxGapPerturbedCond g₀ ε g - 1 / 2)) / 4 by ring,
      Real.sqrt_div (by linarith [hq.1]), Real.sqrt_div (by linarith [hq.2]),
      show √4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ← add_div]
  have hGm1_ge1 : (1 : ℝ) ≤ (Fintype.card G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hG
    linarith
  have hGm1_pos : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by linarith
  have haff_ge : 1 - 2 * ε ^ 2 / Fintype.card G ≤ hellingerAffinity P₀.toMeasure P₁.toMeasure := by
    rw [haff_eq]; set y : ℝ := 2 * ε / ((Fintype.card G : ℝ) - 1)
    have hy0 : 0 ≤ y := div_nonneg (by linarith) hGm1_pos.le
    have hy_half : y ≤ 1 := (div_le_one hGm1_pos).mpr (by linarith)
    have hy_small : (141 / 1000 : ℝ) ^ 2 ≤ 1 - y ^ 2 := by
      have hy_le : y ≤ 2 * (495 / 1000 : ℝ) := by
        rcases hreg with ⟨hG3, _⟩ | ⟨_, hε495⟩
        · have : (3 : ℝ) ≤ Fintype.card G := by exact_mod_cast hG3
          have hy12 : y ≤ 1 / 2 := (div_le_iff₀ hGm1_pos).mpr (by nlinarith)
          linarith
        · exact (div_le_iff₀ hGm1_pos).mpr (by nlinarith [hε495.2])
      linarith [sq_le_sq' (by linarith) hy_le,
        show (141 / 1000 : ℝ) ^ 2 ≤ 1 - (2 * (495 / 1000 : ℝ)) ^ 2 by norm_num]
    have hother (g : G) (hg : g ≠ g₀) : 1 - (1 / 4 : ℝ) * y ^ 2 ≤
        (√(1 + 2 * (maxGapPerturbedCond g₀ ε g - 1 / 2)) +
          √(1 - 2 * (maxGapPerturbedCond g₀ ε g - 1 / 2))) / 2 := by
      rw [maxGapPerturbedCond_apply, ite_eq_right hg,
        show 2 * (1 / 2 - ε / ((Fintype.card G : ℝ) - 1) - 1 / 2) = -y by dsimp [y]; ring,
        ← sub_eq_add_neg, sub_neg_eq_add, add_comm]
      exact sqrt_one_add_add_sqrt_one_sub_ge_small hy0 hy_half hy_small
    have hg0_arg : 2 * (maxGapPerturbedCond g₀ ε g₀ - 1 / 2) = 2 * ε := by
      rw [maxGapPerturbedCond_apply, ite_eq_left rfl]; ring
    rcases hreg with ⟨hG3, _⟩ | ⟨_, hε495⟩
    · refine maxGapPerturbed_affinity_ge_of_bound hG g₀ (c₀ := 3 / 10) ?_ hother ?_
      · rw [hg0_arg]; exact sqrt_one_add_add_sqrt_one_sub_ge_large (by linarith) (by linarith)
      · have hGm1_ge2 : (2 : ℝ) ≤ (Fintype.card G : ℝ) - 1 := by
          have : (3 : ℝ) ≤ Fintype.card G := by exact_mod_cast hG3
          linarith
        linarith [one_div_le_one_div_of_le (by norm_num) hGm1_ge2]
    · refine maxGapPerturbed_affinity_ge_of_bound hG g₀ (c₀ := 1 / 4) ?_ hother ?_
      · rw [hg0_arg]
        have := sq_le_sq' (by linarith) (by linarith [hε495.2] : 2 * ε ≤ 2 * (495 / 1000 : ℝ))
        exact sqrt_one_add_add_sqrt_one_sub_ge_small (by linarith) (by linarith)
          (by linarith [show (141 / 1000 : ℝ) ^ 2 ≤ 1 - (2 * (495 / 1000 : ℝ)) ^ 2 by norm_num])
      · linarith [(one_div_le_one_div_of_le (by norm_num) hGm1_ge1).trans_eq one_div_one]
  linarith

end CloseDistributions

section MaxGapConverse

private lemma one_sub_sqrt_two_mul_one_sub_four_fifths_pow_le (n : ℕ) :
    1 - √(2 * (1 - (4 / 5 : ℝ) ^ n)) ≤ (1 / 2 : ℝ) ^ n := by
  have hle : 1 - (1 / 2 : ℝ) ^ n ≤ √(2 * (1 - (4 / 5 : ℝ) ^ n)) := by
    have hcase : ∀ k ∈ ({1, 2, 3} : Finset ℕ),
        1 - (1 / 2 : ℝ) ^ k ≤ √(2 * (1 - (4 / 5 : ℝ) ^ k)) := by
      intro k hk; fin_cases hk <;>
        exact (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
          (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    rcases n with _ | _ | _ | _ | n
    · norm_num
    · exact hcase 1 (by decide)
    · exact hcase 2 (by decide)
    · exact hcase 3 (by decide)
    · have hpow4 : (4 / 5 : ℝ) ^ (n + 4) ≤ (4 / 5 : ℝ) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hlhs_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ (n + 4) := by
        linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := n + 4)]
      have hlhs_le : 1 - (1 / 2 : ℝ) ^ (n + 4) ≤ 1 := by
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 4)]
      refine (sq_le_sq₀ hlhs_nn (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (by linarith [show (4 / 5 : ℝ) ^ 4 ≤ 1 / 2 by norm_num])]; nlinarith
  linarith

/-- **Section 3 Proposition 1 (`prop:hyptest_lower_bound`, error lower bound)**: For all `2 ≤ |𝒢|`,
all `ε ∈ [0, 1/2]`, and uniform weights `w_g = 1 / |𝒢|`, there exist `P₀ ∈ 𝒫₀` and `P₁ ∈ 𝒫₁(ε)`
with uniform group marginals `1 / |𝒢|` (witnessing both Statistical Parity and Equal Opportunity)
such that for every sample size `n` and decision rule `ψ`,
`1 - √(2 * (1 - (1 - 2 * ε ^ 2 / |𝒢|) ^ n)) ≤ 2 * testErrorProb P₀ P₁ n ψ`. -/
theorem prop_maxGap_error_lower_bound {X G : Type*} [Fintype X] [Nonempty X] [Fintype G]
    [Nonempty G] (hG : 2 ≤ Fintype.card G) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    {w : G → ℝ} (hw : ∀ g : G, w g = (Fintype.card G : ℝ)⁻¹) :
    ∃ P₀ P₁ : PMF (AuditOutcome X G),
      (∀ g : G, groupMarginal P₀ AuditOutcome.group g = (Fintype.card G : ℝ)⁻¹) ∧
      (∀ g : G, groupMarginal P₁ AuditOutcome.group g = (Fintype.card G : ℝ)⁻¹) ∧
      P₀ ∈ nullRegion (fun P ↦ maxGapFairness P AuditOutcome.group predIndicator w) ∧
      P₁ ∈ altRegion (fun P ↦ maxGapFairness P AuditOutcome.group predIndicator w) ε ∧
      (∃ hy₀ : 0 < ∑ z : AuditOutcome X G, if z.label = false then (P₀ z).toReal else 0,
        condLabelPMF P₀ false hy₀ = P₀) ∧
      (∃ hy₁ : 0 < ∑ z : AuditOutcome X G, if z.label = false then (P₁ z).toReal else 0,
        condLabelPMF P₁ false hy₁ = P₁) ∧
      ∀ (n : ℕ) (ψ : DecisionRule (AuditOutcome X G) n),
        1 - √(2 * (1 - (1 - 2 * ε ^ 2 / Fintype.card G) ^ n)) ≤ 2 * testErrorProb P₀ P₁ n ψ := by
  classical
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace G := ⊤; let _ : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  by_cases hreg : 3 ≤ Fintype.card G ∨ ε ≤ 495 / 1000
  · obtain ⟨P₀, P₁, hm₀, hm₁, hnull, halt, hy₀, hy₁, hhell⟩ :=
      closeDistributions_maxGap_of_le (X := X) (G := G)
        (hreg.elim (fun h ↦ Or.inl ⟨h, hε0, hε1⟩) (fun h ↦ Or.inr ⟨hG, hε0, h⟩)) hw
    refine ⟨P₀, P₁, hm₀, hm₁, hnull, halt, hy₀, hy₁, fun n ψ ↦ ?_⟩
    rw [hellingerSq_eq_two_mul_one_sub_hellingerAffinity] at hhell
    have h1m_nn : 0 ≤ 1 - 2 * ε ^ 2 / Fintype.card G := by
      have hG2 : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hG
      have : 2 * ε ^ 2 / Fintype.card G ≤ 1 := (div_le_one (by linarith)).mpr (by nlinarith)
      linarith
    have hsqrt := Real.sqrt_le_sqrt (by
      have := pow_le_pow_left₀ h1m_nn (by linarith :
        1 - 2 * ε ^ 2 / Fintype.card G ≤ hellingerAffinity P₀.toMeasure P₁.toMeasure) n
      linarith : 2 * (1 - hellingerAffinity P₀.toMeasure P₁.toMeasure ^ n) ≤
        2 * (1 - (1 - 2 * ε ^ 2 / Fintype.card G) ^ n))
    linarith [one_sub_sqrt_two_mul_one_sub_pow_le_two_mul_testErrorProb P₀ P₁ n ψ]
  · push Not at hreg
    have hG2 : Fintype.card G = 2 := by omega
    obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨g₀⟩ := ‹Nonempty G›
    set P₀ := maxGapPerturbedPMF hG x₀ g₀ le_rfl (by norm_num)
    set P₁ := maxGapPerturbedPMF hG x₀ g₀ (by norm_num) le_rfl
    refine ⟨P₀, P₁, fun g ↦ groupMarginal_auditBinaryPMF x₀ _ _ g,
      fun g ↦ groupMarginal_auditBinaryPMF x₀ _ _ g,
      (mem_nullRegion_iff).mpr (maxGapFairness_maxGapPerturbedPMF hG x₀ g₀ le_rfl (by norm_num) hw),
      (mem_altRegion_iff).mpr (hε1.trans
        (maxGapFairness_maxGapPerturbedPMF hG x₀ g₀ (by norm_num) le_rfl hw).ge),
      ⟨label_false_prob_pos_auditBinaryPMF x₀ _ _, condLabelPMF_false_auditBinaryPMF x₀ _ _ _⟩,
      ⟨label_false_prob_pos_auditBinaryPMF x₀ _ _, condLabelPMF_false_auditBinaryPMF x₀ _ _ _⟩,
      fun n ψ ↦ ?_⟩
    have hpt (z : AuditOutcome X G) : (1 / 2 : ℝ) * (P₁ z).toReal ≤ (P₀ z).toReal := by
      dsimp [P₀, P₁]
      rw [maxGapPerturbedPMF_def, maxGapPerturbedPMF_def,
        toReal_auditBinaryPMF_apply, toReal_auditBinaryPMF_apply]
      by_cases hfl : z.feat = x₀ ∧ z.label = false
      · rw [ite_eq_left hfl, ite_eq_left hfl]
        have hq := maxGapPerturbedCond_mem_Icc hG g₀ (by norm_num) le_rfl z.group
        have h0 : maxGapPerturbedCond g₀ 0 z.group = 1 / 2 := by simp [maxGapPerturbedCond_apply]
        have hcard_nn : (0 : ℝ) ≤ (Fintype.card G : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
        rw [h0]; cases hzp : z.pred
        · rw [ite_eq_right (by decide), ite_eq_right (by decide)]; nlinarith [hq.1]
        · rw [ite_eq_left rfl, ite_eq_left rfl]; nlinarith [hq.2]
      · rw [ite_eq_right hfl, ite_eq_right hfl, mul_zero]
    have htv_bound : (1 / 2 : ℝ) ^ n ≤ 1 - probTvDist (Measure.pi fun _ : Fin n ↦ P₀.toMeasure)
        (Measure.pi fun _ : Fin n ↦ P₁.toMeasure) := by
      set μ : Measure (Fin n → AuditOutcome X G) := Measure.pi fun _ : Fin n ↦ P₀.toMeasure
      set ν : Measure (Fin n → AuditOutcome X G) := Measure.pi fun _ : Fin n ↦ P₁.toMeasure
      rw [probTvDist_eq_one_sub_sum_min μ ν, sub_sub_cancel]
      have hsing (Q : PMF (AuditOutcome X G)) (ω : Fin n → AuditOutcome X G) :
          (Measure.pi fun _ : Fin n ↦ Q.toMeasure).real {ω} = (iidProductPMF Q n ω).toReal := by
        rw [← toMeasure_iidProductPMF Q n, measureReal_def,
          (iidProductPMF Q n).toMeasure_apply_singleton ω (measurableSet_singleton ω)]
      calc (1 / 2 : ℝ) ^ n
          = ∑ ω : Fin n → AuditOutcome X G, (1 / 2 : ℝ) ^ n * ν.real {ω} := by
            simp_rw [show ∀ ω, ν.real {ω} = (iidProductPMF P₁ n ω).toReal from hsing P₁]
            rw [← Finset.mul_sum, (iidProductPMF P₁ n).sum_toReal_eq_one, mul_one]
        _ ≤ ∑ ω : Fin n → AuditOutcome X G, min (μ.real {ω}) (ν.real {ω}) := by
            refine Finset.sum_le_sum fun ω _ ↦ le_min ?_ (mul_le_of_le_one_left measureReal_nonneg
              (pow_le_one₀ (by norm_num) (by norm_num)))
            rw [hsing P₀ ω, hsing P₁ ω, iidProductPMF_apply, iidProductPMF_apply,
              ENNReal.toReal_prod, ENNReal.toReal_prod,
              show (1 / 2 : ℝ) ^ n = ∏ _ : Fin n, (1 / 2 : ℝ) by simp, ← Finset.prod_mul_distrib]
            gcongr with i _; exact hpt (ω i)
    have heps_pow : (1 - 2 * ε ^ 2 / Fintype.card G) ^ n ≤ (4 / 5 : ℝ) ^ n := by
      rw [hG2]; exact pow_le_pow_left₀ (by nlinarith) (by nlinarith [hreg.2]) n
    have hsqrt_cmp : 1 - √(2 * (1 - (1 - 2 * ε ^ 2 / Fintype.card G) ^ n)) ≤ (1 / 2 : ℝ) ^ n := by
      have := Real.sqrt_le_sqrt (by linarith :
        2 * (1 - (4 / 5 : ℝ) ^ n) ≤ 2 * (1 - (1 - 2 * ε ^ 2 / Fintype.card G) ^ n))
      linarith [one_sub_sqrt_two_mul_one_sub_four_fifths_pow_le n]
    exact hsqrt_cmp.trans (htv_bound.trans (one_sub_probTvDist_le_two_mul_testErrorProb P₀ P₁ n ψ))

/-- Positivity of the explicit sample-complexity prefactor in `prop_maxGap_sample_complexity`. -/
lemma maxGap_sample_complexity_const_pos :
    0 < (3 / 8 : ℝ) * (-Real.log (1 - (49 / 50 : ℝ) ^ 2 / 2)) := by
  linarith [Real.log_neg (by norm_num : (0 : ℝ) < 1 - (49 / 50 : ℝ) ^ 2 / 2) (by norm_num)]

private lemma sample_complexity_algebra {G : Type*} [Fintype G] (hG : 2 ≤ Fintype.card G)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (n : ℕ)
    (hlb : 1 - √(2 * (1 - (1 - 2 * ε ^ 2 / Fintype.card G) ^ n)) ≤ 2 * (1 / 100 : ℝ)) :
    (3 / 8 : ℝ) * (-Real.log (1 - (49 / 50 : ℝ) ^ 2 / 2)) * ((Fintype.card G : ℝ) / ε ^ 2) ≤
      (n : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr (by omega)
  have hG2 : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hG
  set x : ℝ := 2 * ε ^ 2 / Fintype.card G
  have hx_pos : 0 < x := div_pos (by positivity) hcard_pos
  have hx_le : x ≤ 1 / 4 := (div_le_iff₀ hcard_pos).mpr (by nlinarith)
  have h1mx_pos : 0 < 1 - x := by linarith
  have hsq : (49 / 50 : ℝ) ^ 2 ≤ 2 * (1 - (1 - x) ^ n) := by
    have := (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mpr
      (by linarith : (49 / 50 : ℝ) ≤ √(2 * (1 - (1 - x) ^ n)))
    rwa [Real.sq_sqrt (by linarith [pow_le_one₀ h1mx_pos.le (by linarith : 1 - x ≤ 1) (n := n)])]
      at this
  have hlog_le : (n : ℝ) * Real.log (1 - x) ≤ Real.log (1 - (49 / 50 : ℝ) ^ 2 / 2) := by
    rw [← Real.log_pow]; exact Real.log_le_log (pow_pos h1mx_pos n) (by linarith)
  have hlog_inv : -Real.log (1 - x) ≤ (4 / 3 : ℝ) * x := by
    rw [← Real.log_inv]
    refine (Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx_pos)).trans ?_
    rw [show (1 - x)⁻¹ - 1 = x / (1 - x) by field_simp [h1mx_pos.ne']; ring]
    exact (div_le_iff₀ h1mx_pos).mpr (by nlinarith)
  have hmul : -Real.log (1 - (49 / 50 : ℝ) ^ 2 / 2) ≤ (n : ℝ) * ((4 / 3 : ℝ) * x) :=
    (by linarith : -Real.log (1 - (49 / 50 : ℝ) ^ 2 / 2) ≤ (n : ℝ) * (-Real.log (1 - x))).trans
      (mul_le_mul_of_nonneg_left hlog_inv (Nat.cast_nonneg n))
  have hfactor_pos : 0 < (3 / 8 : ℝ) * ((Fintype.card G : ℝ) / ε ^ 2) := by positivity
  calc (3 / 8 : ℝ) * (-Real.log (1 - (49 / 50 : ℝ) ^ 2 / 2)) * ((Fintype.card G : ℝ) / ε ^ 2)
      = ((3 / 8 : ℝ) * ((Fintype.card G : ℝ) / ε ^ 2)) *
          (-Real.log (1 - (49 / 50 : ℝ) ^ 2 / 2)) := by ring
    _ ≤ ((3 / 8 : ℝ) * ((Fintype.card G : ℝ) / ε ^ 2)) * ((n : ℝ) * ((4 / 3 : ℝ) * x)) :=
        mul_le_mul_of_nonneg_left hmul hfactor_pos.le
    _ = (n : ℝ) := by dsimp [x]; field_simp [hcard_pos.ne', hε0.ne']; ring

/-- **Section 3 Proposition 1 (`prop:hyptest_lower_bound`, sample complexity)**: Any `n`-sample
decision rule achieving error `≤ 1 / 100` for testing max-gap fairness over all uniform-marginal
distributions in `𝒫₀` and `𝒫₁(ε)` (for `2 ≤ |𝒢|` and `0 < ε ≤ 1/2`) requires
`n ≥ c * |𝒢| / ε ^ 2` with `c = (3 / 8) * (-log (1 - (49 / 50)^2 / 2)) > 0`. -/
theorem prop_maxGap_sample_complexity {X G : Type*} [Fintype X] [Nonempty X] [Fintype G]
    [Nonempty G] (hG : 2 ≤ Fintype.card G) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {w : G → ℝ} (hw : ∀ g : G, w g = (Fintype.card G : ℝ)⁻¹) (n : ℕ)
    (htest : ∀ P₀ P₁ : PMF (AuditOutcome X G),
      (∀ g : G, groupMarginal P₀ AuditOutcome.group g = (Fintype.card G : ℝ)⁻¹) →
      (∀ g : G, groupMarginal P₁ AuditOutcome.group g = (Fintype.card G : ℝ)⁻¹) →
      P₀ ∈ nullRegion (fun P ↦ maxGapFairness P AuditOutcome.group predIndicator w) →
      P₁ ∈ altRegion (fun P ↦ maxGapFairness P AuditOutcome.group predIndicator w) ε →
      ∃ ψ : DecisionRule (AuditOutcome X G) n, testErrorProb P₀ P₁ n ψ ≤ 1 / 100) :
    (3 / 8 : ℝ) * (-Real.log (1 - (49 / 50 : ℝ) ^ 2 / 2)) * ((Fintype.card G : ℝ) / ε ^ 2) ≤
      (n : ℝ) := by
  obtain ⟨P₀, P₁, hm₀, hm₁, hnull, halt, _, _, hlb⟩ :=
    prop_maxGap_error_lower_bound (X := X) (G := G) hG hε0.le hε1 hw
  obtain ⟨ψ, hψ⟩ := htest P₀ P₁ hm₀ hm₁ hnull halt
  exact sample_complexity_algebra hG hε0 hε1 n ((hlb n ψ).trans (by linarith))

/-- Equal Opportunity corollary of `prop_maxGap_sample_complexity`: testing Equal Opportunity on
i.i.d. samples from `condLabelPMF · false` (`P_{·|Y=0}`) requires `n ≥ c * |𝒢| / ε ^ 2`. -/
theorem prop_maxGap_sample_complexity_eo {X G : Type*} [Fintype X] [Nonempty X] [Fintype G]
    [Nonempty G] (hG : 2 ≤ Fintype.card G) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {w : G → ℝ} (hw : ∀ g : G, w g = (Fintype.card G : ℝ)⁻¹) (n : ℕ)
    (htest : ∀ (P₀ P₁ : PMF (AuditOutcome X G))
      (hy₀ : 0 < ∑ z : AuditOutcome X G, if z.label = false then (P₀ z).toReal else 0)
      (hy₁ : 0 < ∑ z : AuditOutcome X G, if z.label = false then (P₁ z).toReal else 0),
      (∀ g : G, groupMarginal (condLabelPMF P₀ false hy₀) AuditOutcome.group g =
        (Fintype.card G : ℝ)⁻¹) →
      (∀ g : G, groupMarginal (condLabelPMF P₁ false hy₁) AuditOutcome.group g =
        (Fintype.card G : ℝ)⁻¹) →
      condLabelPMF P₀ false hy₀ ∈
        nullRegion (fun P ↦ maxGapFairness P AuditOutcome.group predIndicator w) →
      condLabelPMF P₁ false hy₁ ∈
        altRegion (fun P ↦ maxGapFairness P AuditOutcome.group predIndicator w) ε →
      ∃ ψ : DecisionRule (AuditOutcome X G) n,
        testErrorProb (condLabelPMF P₀ false hy₀) (condLabelPMF P₁ false hy₁) n ψ ≤ 1 / 100) :
    (3 / 8 : ℝ) * (-Real.log (1 - (49 / 50 : ℝ) ^ 2 / 2)) * ((Fintype.card G : ℝ) / ε ^ 2) ≤
      (n : ℝ) := by
  obtain ⟨P₀, P₁, hm₀, hm₁, hnull, halt, ⟨hy₀, hcond₀⟩, ⟨hy₁, hcond₁⟩, hlb⟩ :=
    prop_maxGap_error_lower_bound (X := X) (G := G) hG hε0.le hε1 hw
  obtain ⟨ψ, hψ⟩ := htest P₀ P₁ hy₀ hy₁ (hcond₀.symm ▸ hm₀) (hcond₁.symm ▸ hm₁)
    (hcond₀.symm ▸ hnull) (hcond₁.symm ▸ halt)
  rw [hcond₀, hcond₁] at hψ
  exact sample_complexity_algebra hG hε0 hε1 n ((hlb n ψ).trans (by linarith))

end MaxGapConverse

section Counterexamples

/-- **Single-group boundary observation (`|𝒢| = 1`)**: When `|𝒢| = 1` (`Unique G`), every
`IsProbDist w` satisfies `maxGapFairness = 0`, so `altRegion ... ε = ∅` for all `ε > 0`,
explaining the standing `2 ≤ |𝒢|` hypothesis in Lemma 1 and Proposition 1. -/
theorem erratum_closeDistributions_card_one {X G : Type*} [Fintype X] [Fintype G] [Unique G]
    {w : G → ℝ} (hw : IsProbDist w) {ε : ℝ} (hε : 0 < ε) :
    altRegion (fun P : PMF (AuditOutcome X G) ↦
      maxGapFairness P AuditOutcome.group predIndicator w) ε = ∅ := by
  ext P; simp only [mem_altRegion_iff, Set.mem_empty_iff_false, iff_false, not_le]
  have hmax : maxGapFairness P AuditOutcome.group predIndicator w = 0 := by
    refine le_antisymm ((maxGapFairness_le_iff _ _ _ _ 0).mpr fun g ↦ ?_)
      ((groupFairnessGap_nonneg _ _ _ _ default).trans (le_maxGapFairness _ _ _ _ default))
    have hw1 : w default = 1 := by simpa using hw.sum_eq_one
    rw [groupFairnessGap_def, avgQualityOfService_def, Fintype.sum_unique, hw1, one_mul,
      Unique.eq_default g, sub_self, abs_zero]
  linarith

private lemma fin2_eq_zero_or_one (g : Fin 2) : g = 0 ∨ g = 1 := by fin_cases g <;> simp

private lemma sum_group_pred_fin2 {X : Type*} [Fintype X] (P : PMF (AuditOutcome X (Fin 2)))
    (hm : ∀ g : Fin 2, groupMarginal P AuditOutcome.group g = 1 / 2) (g : Fin 2) (b : Bool) :
    (∑ z : AuditOutcome X (Fin 2), if z.group = g ∧ z.pred = b then (P z).toReal else 0) =
      if b then (1 / 2 : ℝ) * condGroupQoS P AuditOutcome.group predIndicator g
      else 1 / 2 - (1 / 2 : ℝ) * condGroupQoS P AuditOutcome.group predIndicator g := by
  have htrue : (∑ z : AuditOutcome X (Fin 2),
      if z.group = g ∧ z.pred = true then (P z).toReal else 0) =
      (1 / 2 : ℝ) * condGroupQoS P AuditOutcome.group predIndicator g := by
    rw [condGroupQoS_eq_div (by rw [hm g]; norm_num), hm g]
    rw [show (∑ z : AuditOutcome X (Fin 2),
        if z.group = g then (P z).toReal * predIndicator z else 0) =
        ∑ z : AuditOutcome X (Fin 2),
          if z.group = g ∧ z.pred = true then (P z).toReal else 0 from
      Finset.sum_congr rfl fun z _ ↦ by
        rw [predIndicator_apply]
        by_cases hg : z.group = g <;> by_cases hp : z.pred <;> simp [hg, hp]]; ring
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsplit : (∑ z : AuditOutcome X (Fin 2),
        if z.group = g ∧ z.pred = true then (P z).toReal else 0) +
        (∑ z : AuditOutcome X (Fin 2),
          if z.group = g ∧ z.pred = false then (P z).toReal else 0) = 1 / 2 := by
      rw [← Finset.sum_add_distrib, ← hm g, groupMarginal_apply]
      exact Finset.sum_congr rfl fun z _ ↦ by
        by_cases hg : z.group = g <;> cases hp : z.pred <;> simp [hg]
    linarith
  · simpa using htrue

/-- **Boundary counterexample (`|𝒢| = 2, ε = 1/2`, `lem:CloseDistributions_apx`)**: On `Fin 2`
with uniform weights and marginals `1 / 2`, every `P₀ ∈ 𝒫₀` and `P₁ ∈ 𝒫₁(1/2)` satisfies
`2 - √2 ≤ H²(P₀ || P₁)`, strictly exceeding the bound `2 - 2(1 - 2(1/2)²/2) = 1/2`. -/
theorem erratum_closeDistributions_card_two_half {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {w : Fin 2 → ℝ} (hw : ∀ g : Fin 2, w g = 1 / 2)
    {P₀ P₁ : PMF (AuditOutcome X (Fin 2))}
    (hm₀ : ∀ g : Fin 2, groupMarginal P₀ AuditOutcome.group g = 1 / 2)
    (hm₁ : ∀ g : Fin 2, groupMarginal P₁ AuditOutcome.group g = 1 / 2)
    (hP₀ : P₀ ∈ nullRegion (fun P ↦ maxGapFairness P AuditOutcome.group predIndicator w))
    (hP₁ : P₁ ∈ altRegion (fun P ↦ maxGapFairness P AuditOutcome.group predIndicator w) (1 / 2)) :
    2 - √2 ≤ hellingerSq P₀.toMeasure P₁.toMeasure ∧ (1 / 2 : ℝ) < 2 - √2 := by
  refine ⟨?_, by
    have := (sq_lt_sq₀ (Real.sqrt_nonneg 2) (by norm_num : (0 : ℝ) ≤ 3 / 2)).mp
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    linarith⟩
  let q₀ := condGroupQoS P₀ AuditOutcome.group predIndicator 0
  let q₁ := condGroupQoS P₀ AuditOutcome.group predIndicator 1
  have hgap0 (g : Fin 2) : groupFairnessGap P₀ AuditOutcome.group predIndicator w g = 0 :=
    le_antisymm ((le_maxGapFairness _ _ _ _ g).trans (mem_nullRegion_iff.mp hP₀).le)
      (groupFairnessGap_nonneg _ _ _ _ g)
  have hq_eq : q₀ = q₁ := by
    have hg0 : q₀ - avgQualityOfService P₀ AuditOutcome.group predIndicator w = 0 :=
      abs_eq_zero.mp (by rw [← groupFairnessGap_def]; exact hgap0 0)
    have hg1 : q₁ - avgQualityOfService P₀ AuditOutcome.group predIndicator w = 0 :=
      abs_eq_zero.mp (by rw [← groupFairnessGap_def]; exact hgap0 1)
    linarith
  let r₀ := condGroupQoS P₁ AuditOutcome.group predIndicator 0
  let r₁ := condGroupQoS P₁ AuditOutcome.group predIndicator 1
  have hr0 : r₀ ∈ Set.Icc (0 : ℝ) 1 := condGroupQoS_mem_Icc predIndicator_mem_Icc 0
  have hr1 : r₁ ∈ Set.Icc (0 : ℝ) 1 := condGroupQoS_mem_Icc predIndicator_mem_Icc 1
  have havg1 : avgQualityOfService P₁ AuditOutcome.group predIndicator w = (r₀ + r₁) / 2 := by
    rw [avgQualityOfService_def, Fin.sum_univ_two, hw 0, hw 1]; ring
  have habs_ge : 1 ≤ |r₀ - r₁| := by
    have hmg1 : maxGapFairness P₁ AuditOutcome.group predIndicator w ≤ |r₀ - r₁| / 2 := by
      rw [maxGapFairness_le_iff, Fin.forall_fin_two]
      exact ⟨by rw [groupFairnessGap_def, havg1, show r₀ - (r₀ + r₁) / 2 = (r₀ - r₁) / 2 by ring,
        abs_div]; norm_num,
        by rw [groupFairnessGap_def, havg1, show r₁ - (r₀ + r₁) / 2 = -(r₀ - r₁) / 2 by ring,
          abs_div, abs_neg]; norm_num⟩
    linarith [mem_altRegion_iff.mp hP₁]
  have hcases : ∃ b₀ b₁ : Bool, b₁ = !b₀ ∧
      r₀ = (if b₀ then 1 else 0) ∧ r₁ = (if b₁ then 1 else 0) := by
    rcases le_total r₁ r₀ with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at habs_ge
      exact ⟨true, false, rfl, by simp; linarith [hr0.2, hr1.1], by simp; linarith [hr0.2, hr1.1]⟩
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at habs_ge
      exact ⟨false, true, rfl, by simp; linarith [hr0.1, hr1.2], by simp; linarith [hr0.1, hr1.2]⟩
  obtain ⟨b₀, b₁, hb, hr0_eq, hr1_eq⟩ := hcases
  let S : Finset (AuditOutcome X (Fin 2)) :=
    Finset.univ.filter fun z ↦ (z.group = 0 ∧ z.pred = b₀) ∨ (z.group = 1 ∧ z.pred = b₁)
  have hP1_zero : ∀ z ∉ S, (P₁ z).toReal = 0 := by
    have hsum_neg (g : Fin 2) (b : Bool)
        (hval : condGroupQoS P₁ AuditOutcome.group predIndicator g = if !b then 1 else 0)
        (z : AuditOutcome X (Fin 2)) (hz : z.group = g ∧ z.pred = b) : (P₁ z).toReal = 0 := by
      have hsum0 : (∑ u : AuditOutcome X (Fin 2),
          if u.group = g ∧ u.pred = b then (P₁ u).toReal else 0) = 0 := by
        rw [sum_group_pred_fin2 P₁ hm₁ g b, hval]; cases b <;> norm_num
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]).mp hsum0
      simpa [hz] using hall z (Finset.mem_univ z)
    intro z hz
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and] at hz
    rcases fin2_eq_zero_or_one z.group with hg | hg
    · exact hsum_neg 0 (!b₀) (by simpa [r₀] using hr0_eq) z
        ⟨hg, by have h := hz.1 hg; revert h; cases z.pred <;> cases b₀ <;> decide⟩
    · exact hsum_neg 1 (!b₁) (by simpa [r₁] using hr1_eq) z
        ⟨hg, by have h := hz.2 hg; revert h; cases z.pred <;> cases b₁ <;> decide⟩
  have hreal (Q : PMF (AuditOutcome X (Fin 2))) (z : AuditOutcome X (Fin 2)) :
      Q.toMeasure.real {z} = (Q z).toReal := by
    rw [measureReal_def, Q.toMeasure_apply_singleton z (measurableSet_singleton z)]
  have haff_eq : hellingerAffinity P₀.toMeasure P₁.toMeasure =
      ∑ z ∈ S, √((P₀ z).toReal) * √((P₁ z).toReal) := by
    rw [hellingerAffinity_eq_sum_sqrt, ← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun z _ ↦ by
        rw [hreal P₀ z, hreal P₁ z, Real.sqrt_mul ENNReal.toReal_nonneg]
    · intro z _ hz; rw [hreal P₀ z, hreal P₁ z, hP1_zero z hz, mul_zero, Real.sqrt_zero]
  have hS0 : (∑ z ∈ S, (√((P₀ z).toReal)) ^ 2) = 1 / 2 := by
    rw [Finset.sum_congr rfl fun z _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg, Finset.sum_filter,
      show (∑ z : AuditOutcome X (Fin 2),
          if (z.group = 0 ∧ z.pred = b₀) ∨ (z.group = 1 ∧ z.pred = b₁)
          then (P₀ z).toReal else 0) =
        (∑ z : AuditOutcome X (Fin 2), if z.group = 0 ∧ z.pred = b₀ then (P₀ z).toReal else 0) +
        (∑ z : AuditOutcome X (Fin 2),
          if z.group = 1 ∧ z.pred = b₁ then (P₀ z).toReal else 0) by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ ↦ by
          rcases fin2_eq_zero_or_one z.group with hg | hg <;>
            cases z.pred <;> cases b₀ <;> cases b₁ <;> simp [hg],
      sum_group_pred_fin2 P₀ hm₀ 0 b₀, sum_group_pred_fin2 P₀ hm₀ 1 b₁, hb]
    change (if b₀ then (1 / 2 : ℝ) * q₀ else 1 / 2 - (1 / 2 : ℝ) * q₀) +
        (if !b₀ then (1 / 2 : ℝ) * q₁ else 1 / 2 - (1 / 2 : ℝ) * q₁) = 1 / 2
    cases b₀ <;> simp [hq_eq]
  have hS1 : (∑ z ∈ S, (√((P₁ z).toReal)) ^ 2) ≤ 1 := by
    rw [Finset.sum_congr rfl fun z _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg, ← P₁.sum_toReal_eq_one]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
  have haff_sq : hellingerAffinity P₀.toMeasure P₁.toMeasure ^ 2 ≤ 1 / 2 := by
    rw [haff_eq]; exact (Finset.sum_mul_sq_le_sq_mul_sq S _ _).trans (by rw [hS0]; linarith)
  have htwo_aff : 2 * hellingerAffinity P₀.toMeasure P₁.toMeasure ≤ √2 := by
    refine (sq_le_sq₀ (mul_nonneg (by norm_num) (hellingerAffinity_nonneg _ _))
      (Real.sqrt_nonneg 2)).mp ?_
    rw [Real.sq_sqrt (by norm_num), mul_pow]; norm_num at haff_sq ⊢; linarith
  rw [hellingerSq_eq_two_mul_one_sub_hellingerAffinity]; linarith

/-- **Statement-discrepancy counterexample (`theoretical.tex`, line 111)**: For all `n = |𝒢| ≥ 2`
and `ε > (n - 1) / (2n)` (which intersects `(0, 1/2]`), `1 / 2 + ε * n / (n - 1)` strictly exceeds
`1` and `1 / 2 - ε * n / (n - 1)` is strictly negative. -/
theorem erratum_closeDistributions_asymmetric_formula {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε : ((n : ℝ) - 1) / (2 * (n : ℝ)) < ε) :
    1 < 1 / 2 + ε * (n : ℝ) / ((n : ℝ) - 1) ∧ 1 / 2 - ε * (n : ℝ) / ((n : ℝ) - 1) < 0 := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmul : ((n : ℝ) - 1) / 2 < ε * n := by
    linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mp hε]
  have hgt : 1 / 2 < ε * (n : ℝ) / ((n : ℝ) - 1) := (lt_div_iff₀ hn1_pos).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- **Boundary counterexample (zero-weight edge case for `prop:recover_fairness_knwing_g`)**: On
`Fin 2` with probability distribution `w = ![1, 0]` (`w 1 = 0`), `F_MaxGap = 1` whereas
`F_CVaR_α(w) = 0` for every `α ∈ [0, 1)`. -/
theorem erratum_prop2_zero_weight_counterexample :
    let w : Fin 2 → ℝ := ![1, 0]
    ∃ P : PMF (AuditOutcome Unit (Fin 2)), IsProbDist w ∧
      maxGapFairness P AuditOutcome.group predIndicator w = 1 ∧
      ∀ α ∈ Set.Ico (0 : ℝ) 1, cvarFairness α w P AuditOutcome.group predIndicator = 0 := by
  intro w; let p : Fin 2 → ℝ := ![1, 0]
  have hp : ∀ g : Fin 2, p g ∈ Set.Icc (0 : ℝ) 1 := fun g ↦ by fin_cases g <;> simp [p]
  let P := auditBinaryPMF () p hp
  have hq (g : Fin 2) : condGroupQoS P AuditOutcome.group predIndicator g = p g :=
    condGroupQoS_auditBinaryPMF () p hp g
  have hw_prob : IsProbDist w := isProbDist_iff.mpr ⟨fun g ↦ by fin_cases g <;> simp [w],
    by dsimp [w]; rw [Fin.sum_univ_two]; simp⟩
  have havg : avgQualityOfService P AuditOutcome.group predIndicator w = 1 := by
    rw [avgQualityOfService_def, Fin.sum_univ_two]; simp_rw [hq]; simp [w, p]
  have hgap0 : groupFairnessGap P AuditOutcome.group predIndicator w 0 = 0 := by
    rw [groupFairnessGap_def, havg, hq]; simp [p]
  have hgap1 : groupFairnessGap P AuditOutcome.group predIndicator w 1 = 1 := by
    rw [groupFairnessGap_def, havg, hq]; simp [p]
  have hmax : maxGapFairness P AuditOutcome.group predIndicator w = 1 := by
    refine le_antisymm ((maxGapFairness_le_iff _ _ _ _ 1).mpr ?_)
      (hgap1 ▸ le_maxGapFairness P AuditOutcome.group predIndicator w 1)
    rw [Fin.forall_fin_two]; exact ⟨by linarith [hgap0], by linarith [hgap1]⟩
  refine ⟨P, hw_prob, hmax, fun α hα ↦ ?_⟩; rw [cvarFairness_eq_of_lt_one hα.2]
  have hterm : ∀ g : Fin 2, w g * groupFairnessGap P AuditOutcome.group predIndicator w g = 0 :=
    fun g ↦ by fin_cases g <;> simp [w, hgap0]
  have hsup : (cvarFeasibleSubsets w α).sup' (cvarFeasibleSubsets_nonempty w hα.2.le)
      (fun Q ↦ ∑ g ∈ Q, w g * groupFairnessGap P AuditOutcome.group predIndicator w g) = 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun Q _ ↦ by simp [hterm]) ?_
    simpa only [Finset.sum_empty] using Finset.le_sup' (fun Q : Finset (Fin 2) ↦
      ∑ g ∈ Q, w g * groupFairnessGap P AuditOutcome.group predIndicator w g)
      (empty_mem_cvarFeasibleSubsets w hα.2.le)
  rw [hsup, mul_zero]
end Counterexamples
end Papers.arxiv_2312_03867
