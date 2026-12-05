module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio D Palomo, Jamol Pender, "Overlap
   Times in the $GI^B/GI/\infty$ Queue", arXiv:2302.07410, https://arxiv.org/abs/2302.07410v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_07410/README.md.
-/

public import Papers.arxiv_2302_07410.Defs
import Papers.arxiv_2302_07410.BatchTuple
import Papers.arxiv_2302_07410.Witnesses
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Section 4 Statement Counterexamples (`arXiv:2302.07410v1`)

This module formalizes counterexamples to the literal printed sign, single-batch, and exponential
formulas in Section  of `main.tex`
(`arXiv:2302.07410v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2302_07410.counterexample_batch_first_tuple_minus_sign`,
  `Papers.arxiv_2302_07410.counterexample_batch_first_tuple_single_batch`,
  `Papers.arxiv_2302_07410.counterexample_batch_first_tuple_exp_single_batch`,
  `Papers.arxiv_2302_07410.counterexample_batch_first_tuple_integral_exp_single_batch`:
  counterexamples to literal printed equations (21)–(23) (`main.tex:448,466,486`).
- `Papers.arxiv_2302_07410.counterexample_batch_last_tuple_minus_sign`,
  `Papers.arxiv_2302_07410.counterexample_batch_last_tuple_single_batch`,
  `Papers.arxiv_2302_07410.counterexample_batch_last_tuple_exp_formula`: counterexamples to
  literal printed equations (24)–(25) (`main.tex:506,525`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_07410

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal

section Helpers

private def pairIdx : Fin 2 → ℕ := ![0, 1]

private lemma strictMono_pairIdx : StrictMono pairIdx := fun a b hab ↦ by
  fin_cases a <;> fin_cases b <;> simp_all [pairIdx]

private lemma ae_xi0_eq_one_of_dirac {Ω : Type*} [MeasurableSpace Ω]
    {μS : Measure ℝ} {μB : Measure ℕ} {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    {B : ℕ → Ω → ℕ} {P : Measure Ω} (hQ : IsGIBInfQueue (Measure.dirac 1) μS μB ξ S B P) :
    ∀ᵐ ω ∂P, ξ 0 ω = 1 := by
  rw [ae_iff]
  have hpre : {ω | ¬ ξ 0 ω = 1} = ξ 0 ⁻¹' ({(1 : ℝ)}ᶜ) := rfl
  rw [hpre, ← Measure.map_apply (hQ.measurable_interarrival 0)
      (measurableSet_singleton (1 : ℝ)).compl,
    (hQ.hasLaw_interarrival 0).map_eq,
    Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)).compl]
  simp

private lemma cdf_expMeasure_one_of_nonpos {x : ℝ} (hx : x ≤ 0) : cdf (expMeasure 1) x = 0 := by
  rw [cdf_expMeasure_eq zero_lt_one]
  split_ifs with h0
  · simp [le_antisymm hx h0]
  · rfl

private lemma integral_exp_neg_xi0_mmInf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hξ0 : HasLaw (ξ 0) (expMeasure 1) P) :
    ∫ ω, Real.exp (-ξ 0 ω) ∂P = 1 / 2 := by
  have hmgf : ∫ ω, Real.exp (-ξ 0 ω) ∂P = mgf id (expMeasure 1) (-1) := by
    simp only [mgf, id_eq]
    rw [← hξ0.map_eq, integral_map hξ0.aemeasurable]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only; congr 1; ring
    · exact (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  rw [hmgf, TauCeti.Probability.mgf_id_expMeasure one_pos (by norm_num)]; norm_num

private lemma integral_batchFirstTuple_mmInf_t0 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μS : Measure ℝ} {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ}
    (hQ : IsGIBInfQueue (expMeasure 1) μS μB ξ S B P) :
    (∫ ω, (∏ i : Fin 2, ∫ b : ℕ, Real.exp (-(1 * (0 +
      (arrivalTime ξ (pairIdx (Fin.last 1)) ω - arrivalTime ξ (pairIdx i) ω)) * (b : ℝ)))
      ∂(Measure.dirac 1)) ∂P) = 1 / 2 := by
  have hcongr : (fun ω ↦ ∏ i : Fin 2, ∫ b : ℕ, Real.exp (-(1 * (0 +
      (arrivalTime ξ (pairIdx (Fin.last 1)) ω - arrivalTime ξ (pairIdx i) ω)) * (b : ℝ)))
      ∂(Measure.dirac 1)) = fun ω ↦ Real.exp (-ξ 0 ω) := by
    ext ω; rw [Fin.prod_univ_two]; simp [pairIdx]
  rw [hcongr]
  exact integral_exp_neg_xi0_mmInf (hQ.hasLaw_interarrival 0)

private lemma integral_batchLastTuple_mmInf_t0 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μS : Measure ℝ} {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ}
    (hQ : IsGIBInfQueue (expMeasure 1) μS μB ξ S B P) :
    (∫ ω, (∏ i : Fin 2, (1 - ∫ b : ℕ, (1 - Real.exp (-(1 * (0 +
      (arrivalTime ξ (pairIdx (Fin.last 1)) ω - arrivalTime ξ (pairIdx i) ω))))) ^ b
      ∂(Measure.dirac 1))) ∂P) = 1 / 2 := by
  have hcongr : (fun ω ↦ ∏ i : Fin 2, (1 - ∫ b : ℕ, (1 - Real.exp (-(1 * (0 +
      (arrivalTime ξ (pairIdx (Fin.last 1)) ω - arrivalTime ξ (pairIdx i) ω))))) ^ b
      ∂(Measure.dirac 1))) = fun ω ↦ Real.exp (-ξ 0 ω) := by
    ext ω; rw [Fin.prod_univ_two]; simp [pairIdx]
  rw [hcongr]
  exact integral_exp_neg_xi0_mmInf (hQ.hasLaw_interarrival 0)

private lemma exists_twoPointBatch_detArrival :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ),
      IsGIBInfQueue (Measure.dirac 1) (expMeasure 1)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) ξ S B P :=
  have _ : IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℕ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) :=
    isProbabilityMeasure_twoPointBatch
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exists_isGIBInfQueue (Measure.dirac 1) (expMeasure 1)
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2)
    (by simp) (expMeasure_Iio_zero 1) (by simp)

private lemma pairIdx_arrival_gap {Ω : Type*} {ξ : ℕ → Ω → ℝ} {ω : Ω} (hω : ξ 0 ω = 1) :
    arrivalTime ξ (pairIdx (Fin.last 1)) ω - arrivalTime ξ (pairIdx 0) ω = 1 ∧
      arrivalTime ξ (pairIdx (Fin.last 1)) ω - arrivalTime ξ (pairIdx 1) ω = 0 := by
  have hlast : pairIdx (Fin.last 1) = 1 := rfl
  have h0 : pairIdx 0 = 0 := rfl
  have h1 : pairIdx 1 = 1 := rfl
  rw [hlast, h0, h1]; simp [hω]

private lemma ae_const_integral_twoPoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {c : ℝ}
    (h : f =ᵐ[P] fun _ ↦ c) : ∫ ω, f ω ∂P = c := by
  rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]

private lemma twoPoint_exp_ne_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ((1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * (x ^ 2) ^ 2) *
      ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * x ^ 2) ≠
      (1 / 2 : ℝ) * (x ^ 2 * x) + (1 / 2 : ℝ) * ((x ^ 2) ^ 2 * x ^ 2) := by
  intro heq
  have hdiff : ((1 / 2 : ℝ) * (x ^ 2 * x) + (1 / 2 : ℝ) * ((x ^ 2) ^ 2 * x ^ 2)) -
      (((1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * (x ^ 2) ^ 2) *
        ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * x ^ 2)) =
      (1 / 4 : ℝ) * x ^ 3 * (1 - x) * (1 - x ^ 2) := by ring
  have hpos : 0 < (1 / 4 : ℝ) * x ^ 3 * (1 - x) * (1 - x ^ 2) := by
    have h1 : 0 < 1 - x := sub_pos.mpr hx1
    have h2 : 0 < 1 - x ^ 2 := by nlinarith
    positivity
  linarith

private lemma twoPoint_cdf_ne {y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₀' : y₀ < 1)
    (hy₁ : 0 < y₁) (hy₁' : y₁ < 1) :
    (1 - ((1 / 2 : ℝ) * y₀ + (1 / 2 : ℝ) * y₀ ^ 2)) *
      (1 - ((1 / 2 : ℝ) * y₁ + (1 / 2 : ℝ) * y₁ ^ 2)) ≠
      (1 / 2 : ℝ) * ((1 - y₀) * (1 - y₁)) + (1 / 2 : ℝ) * ((1 - y₀ ^ 2) * (1 - y₁ ^ 2)) := by
  intro heq
  have hdiff : ((1 / 2 : ℝ) * ((1 - y₀) * (1 - y₁)) +
      (1 / 2 : ℝ) * ((1 - y₀ ^ 2) * (1 - y₁ ^ 2))) -
      ((1 - ((1 / 2 : ℝ) * y₀ + (1 / 2 : ℝ) * y₀ ^ 2)) *
        (1 - ((1 / 2 : ℝ) * y₁ + (1 / 2 : ℝ) * y₁ ^ 2))) =
      (1 / 4 : ℝ) * y₀ * (1 - y₀) * y₁ * (1 - y₁) := by ring
  have hpos : 0 < (1 / 4 : ℝ) * y₀ * (1 - y₀) * y₁ * (1 - y₁) := by
    have h1 : 0 < 1 - y₀ := sub_pos.mpr hy₀'
    have h2 : 0 < 1 - y₁ := sub_pos.mpr hy₁'
    positivity
  linarith

private lemma integral_minus_sign_rhs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ_nn : ∀ n ω, 0 ≤ ξ n ω) {g : ℝ → ℝ} (hg0 : g 0 = 1)
    (hg_nonpos : ∀ x ≤ 0, g x = 1) :
    (∫ ω, (∏ i : Fin 2, ∫ b : ℕ, (g (0 -
      (arrivalTime ξ (pairIdx (Fin.last 1)) ω - arrivalTime ξ (pairIdx i) ω))) ^ b
      ∂(Measure.dirac 1)) ∂P) = 1 := by
  have h1 : ∀ ω : Ω, (∏ i : Fin 2, ∫ b : ℕ, (g (0 -
      (arrivalTime ξ (pairIdx (Fin.last 1)) ω - arrivalTime ξ (pairIdx i) ω))) ^ b
      ∂(Measure.dirac 1)) = 1 := fun ω ↦ by
    have h0 := hg_nonpos _ (neg_nonpos.mpr (hξ_nn 0 ω))
    rw [Fin.prod_univ_two]; simp [pairIdx, h0, hg0]
  simp_rw [h1]; simp

private lemma integral_twoPoint_prod_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hae : ∀ᵐ ω ∂P, ξ 0 ω = 1) (f : ℝ → ℕ → ℝ) :
    (∫ ω, (∏ i : Fin 2, ∫ b : ℕ, f (1 +
      (arrivalTime ξ (pairIdx (Fin.last 1)) ω - arrivalTime ξ (pairIdx i) ω)) b
      ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2)) ∂P) =
      ((1 / 2 : ℝ) * f 2 1 + (1 / 2 : ℝ) * f 2 2) *
        ((1 / 2 : ℝ) * f 1 1 + (1 / 2 : ℝ) * f 1 2) := by
  refine ae_const_integral_twoPoint ?_
  filter_upwards [hae] with ω hω
  obtain ⟨hgap0, hgap1⟩ := pairIdx_arrival_gap hω
  rw [Fin.prod_univ_two, hgap0, hgap1, integral_twoPointBatch, integral_twoPointBatch]; norm_num

private lemma integral_twoPoint_single_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hae : ∀ᵐ ω ∂P, ξ 0 ω = 1) (f : ℝ → ℕ → ℝ) :
    (∫ ω, ∫ b : ℕ, (∏ i : Fin 2, f (1 +
      (arrivalTime ξ (pairIdx (Fin.last 1)) ω - arrivalTime ξ (pairIdx i) ω)) b)
      ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) ∂P) =
      (1 / 2 : ℝ) * (f 2 1 * f 1 1) + (1 / 2 : ℝ) * (f 2 2 * f 1 2) := by
  refine ae_const_integral_twoPoint ?_
  filter_upwards [hae] with ω hω
  obtain ⟨hgap0, hgap1⟩ := pairIdx_arrival_gap hω
  rw [integral_twoPointBatch, Fin.prod_univ_two, Fin.prod_univ_two, hgap0, hgap1]; norm_num

private lemma integral_twoPoint_one_sub_prod_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hae : ∀ᵐ ω ∂P, ξ 0 ω = 1) (f : ℝ → ℝ) :
    (∫ ω, (∏ i : Fin 2, (1 - ∫ b : ℕ, (f (1 +
      (arrivalTime ξ (pairIdx (Fin.last 1)) ω - arrivalTime ξ (pairIdx i) ω))) ^ b
      ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2))) ∂P) =
      (1 - ((1 / 2 : ℝ) * f 2 + (1 / 2 : ℝ) * f 2 ^ 2)) *
        (1 - ((1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f 1 ^ 2)) := by
  refine ae_const_integral_twoPoint ?_
  filter_upwards [hae] with ω hω
  obtain ⟨hgap0, hgap1⟩ := pairIdx_arrival_gap hω
  rw [Fin.prod_univ_two, hgap0, hgap1, integral_twoPointBatch, integral_twoPointBatch]
  norm_num

private lemma integral_twoPoint_castSucc_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hae : ∀ᵐ ω ∂P, ξ 0 ω = 1) (f : ℝ → ℕ → ℝ) :
    (∫ ω, ∫ b : ℕ, f (arrivalTime ξ (pairIdx (Fin.last 1)) ω -
      arrivalTime ξ (pairIdx (0 : Fin 1).castSucc) ω) b
      ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) ∂P) =
      (1 / 2 : ℝ) * f 1 1 + (1 / 2 : ℝ) * f 1 2 := by
  refine ae_const_integral_twoPoint ?_
  filter_upwards [hae] with ω hω
  obtain ⟨hgap0, _⟩ := pairIdx_arrival_gap hω
  change (∫ b : ℕ, f (arrivalTime ξ (pairIdx (Fin.last 1)) ω -
      arrivalTime ξ (pairIdx 0) ω) b ∂_) = _
  rw [hgap0, integral_twoPointBatch]

end Helpers

/-! ### Formal Counterexamples to Printed Section 4 Formulas -/

/-- **Counterexample to literal equation (21) (`main.tex:448`) sign slip**: Replacing
$t + (A_{n_k} - A_{n_i})$ by $t - (A_{n_k} - A_{n_i})$ yields $1$ instead of $1/2$ at $t = 0$
for $k = 2$ batches in the $M^1/M/\infty$ queue. -/
theorem counterexample_batch_first_tuple_minus_sign :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ)
      (idx : Fin 2 → ℕ) (t : ℝ),
      IsGIBInfQueue (expMeasure 1) (expMeasure 1) (Measure.dirac 1) ξ S B P ∧
      StrictMono idx ∧ 0 ≤ t ∧
      P.real {ω | t < batchFirstTupleOverlap
        (fun i ↦ arrivalTime ξ (idx i)) (fun i ↦ S (idx i)) (fun i ↦ B (idx i)) ω} ≠
        ∫ ω, (∏ i : Fin 2, ∫ b, (survivalFun (expMeasure 1)
          (t - (arrivalTime ξ (idx (Fin.last 1)) ω - arrivalTime ξ (idx i) ω))) ^ b
          ∂(Measure.dirac 1)) ∂P := by
  obtain ⟨Ω, _, P, _, ξ, S, B, hQ⟩ := exists_isGIBInfQueue_mmInf
  refine ⟨Ω, inferInstance, P, inferInstance, ξ, S, B, pairIdx, 0, hQ,
    strictMono_pairIdx, le_rfl, ?_⟩
  rw [batchFirstTupleOverlap_prob_gt_exp one_pos hQ strictMono_pairIdx le_rfl,
    integral_batchFirstTuple_mmInf_t0 hQ]
  have hS0 : survivalFun (expMeasure 1) 0 = 1 := by
    simp [survivalFun_def, cdf_expMeasure_one_of_nonpos le_rfl]
  have hS_nonpos : ∀ x ≤ 0, survivalFun (expMeasure 1) x = 1 := fun x hx ↦ by
    simp [survivalFun_def, cdf_expMeasure_one_of_nonpos hx]
  rw [integral_minus_sign_rhs hQ.interarrival_nonneg hS0 hS_nonpos]; norm_num

/-- **Counterexample to literal equation (21) (`main.tex:448`) single-`B` formula**: Under
i.i.d. two-point batch sizes on `{1, 2}`, pulling the batch-size expectation outside the
$k$-fold product yields a strictly larger value than the true tail probability. -/
theorem counterexample_batch_first_tuple_single_batch :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ)
      (idx : Fin 2 → ℕ) (t : ℝ),
      IsGIBInfQueue (Measure.dirac 1) (expMeasure 1)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) ξ S B P ∧
      StrictMono idx ∧ 0 ≤ t ∧
      P.real {ω | t < batchFirstTupleOverlap
        (fun i ↦ arrivalTime ξ (idx i)) (fun i ↦ S (idx i)) (fun i ↦ B (idx i)) ω} ≠
        ∫ ω, ∫ b, (∏ i : Fin 2, (survivalFun (expMeasure 1)
          (t + (arrivalTime ξ (idx (Fin.last 1)) ω - arrivalTime ξ (idx i) ω))) ^ b)
          ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) ∂P := by
  obtain ⟨Ω, _, P, _, ξ, S, B, hQ⟩ := exists_twoPointBatch_detArrival
  refine ⟨Ω, inferInstance, P, inferInstance, ξ, S, B, pairIdx, 1, hQ,
    strictMono_pairIdx, zero_le_one, ?_⟩
  rw [batchFirstTupleOverlap_prob_gt hQ strictMono_pairIdx zero_le_one]
  have hae := ae_xi0_eq_one_of_dirac hQ
  set x : ℝ := Real.exp (-1)
  have hs1 : survivalFun (expMeasure 1) 1 = x := by
    rw [survivalFun_expMeasure_of_nonneg one_pos zero_le_one, neg_one_mul]
  have hs2 : survivalFun (expMeasure 1) 2 = x ^ 2 := by
    rw [survivalFun_expMeasure_of_nonneg one_pos (by norm_num), ← Real.exp_nat_mul]; ring_nf
  rw [integral_twoPoint_prod_eval hae (fun y b ↦ (survivalFun (expMeasure 1) y) ^ b),
    integral_twoPoint_single_eval hae (fun y b ↦ (survivalFun (expMeasure 1) y) ^ b), hs1, hs2]
  simp only [pow_one]
  exact twoPoint_exp_ne_of_lt_one (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by norm_num))

/-- **Counterexample to literal equation (22) (`main.tex:466`) single-`B` formula**: Under
i.i.d. two-point batch sizes on `{1, 2}`, the single-`B` exponential tail formula disagrees with
the true tail probability. -/
theorem counterexample_batch_first_tuple_exp_single_batch :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ)
      (idx : Fin 2 → ℕ) (t : ℝ),
      IsGIBInfQueue (Measure.dirac 1) (expMeasure 1)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) ξ S B P ∧
      StrictMono idx ∧ 0 ≤ t ∧
      P.real {ω | t < batchFirstTupleOverlap
        (fun i ↦ arrivalTime ξ (idx i)) (fun i ↦ S (idx i)) (fun i ↦ B (idx i)) ω} ≠
        ∫ ω, ∫ b : ℕ, Real.exp (-(1 * (1 + 1) * t * (b : ℝ))) *
          (∏ i : Fin 1, Real.exp (-(1 * (b : ℝ) *
            (arrivalTime ξ (idx (Fin.last 1)) ω - arrivalTime ξ (idx i.castSucc) ω))))
          ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) ∂P := by
  obtain ⟨Ω, _, P, _, ξ, S, B, hQ⟩ := exists_twoPointBatch_detArrival
  refine ⟨Ω, inferInstance, P, inferInstance, ξ, S, B, pairIdx, 1, hQ,
    strictMono_pairIdx, zero_le_one, ?_⟩
  rw [batchFirstTupleOverlap_prob_gt_exp one_pos hQ strictMono_pairIdx zero_le_one]
  have hae := ae_xi0_eq_one_of_dirac hQ
  set x : ℝ := Real.exp (-1)
  have hexp1 : Real.exp (-1) = x := rfl
  have hexp2 : Real.exp (-2) = x ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have hexp3 : Real.exp (-3) = x ^ 3 := by rw [← Real.exp_nat_mul]; ring_nf
  have hexp4 : Real.exp (-4) = x ^ 4 := by rw [← Real.exp_nat_mul]; ring_nf
  have hexp6 : Real.exp (-6) = x ^ 6 := by rw [← Real.exp_nat_mul]; ring_nf
  have hLHS : (∫ ω, (∏ i : Fin 2, ∫ b : ℕ, Real.exp (-(1 * (1 +
      (arrivalTime ξ (pairIdx (Fin.last 1)) ω - arrivalTime ξ (pairIdx i) ω)) * (b : ℝ)))
      ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2)) ∂P) =
      ((1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * (x ^ 2) ^ 2) *
        ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * x ^ 2) := by
    rw [integral_twoPoint_prod_eval hae (fun y b ↦ Real.exp (-(1 * y * (b : ℝ))))]
    norm_num; rw [hexp1, hexp2, hexp4]; ring
  have hRHS : (∫ ω, ∫ b : ℕ, Real.exp (-(1 * (1 + 1) * 1 * (b : ℝ))) *
      (∏ i : Fin 1, Real.exp (-(1 * (b : ℝ) *
        (arrivalTime ξ (pairIdx (Fin.last 1)) ω - arrivalTime ξ (pairIdx i.castSucc) ω))))
      ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) ∂P) =
      (1 / 2 : ℝ) * (x ^ 2 * x) + (1 / 2 : ℝ) * ((x ^ 2) ^ 2 * x ^ 2) := by
    simp_rw [Fin.prod_univ_one]
    rw [integral_twoPoint_castSucc_eval hae
      (fun g b ↦ Real.exp (-(1 * (1 + 1) * 1 * (b : ℝ))) * Real.exp (-(1 * (b : ℝ) * g)))]
    norm_num; rw [← Real.exp_add, ← Real.exp_add]; norm_num [hexp3, hexp6]; ring
  rw [hLHS, hRHS]
  have hne := twoPoint_exp_ne_of_lt_one (Real.exp_pos (-1)) (Real.exp_lt_one_iff.mpr (by norm_num))
  convert hne using 1

/-- **Counterexample to literal equation (23) (`main.tex:486`) single-`B` mean formula**: Under
i.i.d. two-point batch sizes on `{1, 2}`, replacing $(B_{n_1} + B_{n_2})^{-1}$ by
$(2\mathcal{B})^{-1}$ yields a strictly larger mean overlap than the true expectation. -/
theorem counterexample_batch_first_tuple_integral_exp_single_batch :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ) (idx : Fin 2 → ℕ),
      IsGIBInfQueue (Measure.dirac 1) (expMeasure 1)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) ξ S B P ∧
      StrictMono idx ∧
      ∫ ω, batchFirstTupleOverlap
        (fun i ↦ arrivalTime ξ (idx i)) (fun i ↦ S (idx i)) (fun i ↦ B (idx i)) ω ∂P ≠
        (1 / (1 * (1 + 1))) * ∫ ω, ∫ b : ℕ, (b : ℝ)⁻¹ *
          (∏ i : Fin 1, Real.exp (-(1 * (b : ℝ) *
            (arrivalTime ξ (idx (Fin.last 1)) ω - arrivalTime ξ (idx i.castSucc) ω))))
          ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) ∂P := by
  have _ : IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℕ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) :=
    isProbabilityMeasure_twoPointBatch
  let μB : Measure ℕ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
  obtain ⟨Ω, _, P, _, ξ, S, B, hQ⟩ := exists_twoPointBatch_detArrival
  refine ⟨Ω, inferInstance, P, inferInstance, ξ, S, B, pairIdx, hQ, strictMono_pairIdx, ?_⟩
  rw [batchFirstTupleOverlap_integral_exp one_pos hQ strictMono_pairIdx]
  have hae := ae_xi0_eq_one_of_dirac hQ
  set x : ℝ := Real.exp (-1)
  have hexp1 : Real.exp (-1) = x := rfl
  have hexp2 : Real.exp (-2) = x ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  let g : ℕ → ℕ → ℝ := fun b₀ b₁ ↦ ((b₀ : ℝ) + (b₁ : ℝ))⁻¹ * Real.exp (-(b₀ : ℝ))
  have hLHS_congr :
      (fun ω ↦ (∑ i : Fin 2, (B (pairIdx i) ω : ℝ))⁻¹ *
        (∏ i : Fin 1, Real.exp (-(1 * (B (pairIdx i.castSucc) ω : ℝ) *
          (arrivalTime ξ (pairIdx (Fin.last 1)) ω -
            arrivalTime ξ (pairIdx i.castSucc) ω))))) =ᵐ[P]
      fun ω ↦ g (B 0 ω) (B 1 ω) := by
    filter_upwards [hae] with ω hω; simp [g, pairIdx, Fin.sum_univ_two, hω]
  have hpair : P.map (fun ω ↦ (B 0 ω, B 1 ω)) = μB.prod μB := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hQ.measurable_batch 0).aemeasurable
      (hQ.measurable_batch 1).aemeasurable).mp (hQ.iIndepFun_batch.indepFun zero_ne_one),
      (hQ.hasLaw_batch 0).map_eq, (hQ.hasLaw_batch 1).map_eq]
  have hg_int : Integrable (Function.uncurry g) (μB.prod μB) := by
    refine Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rcases Nat.eq_zero_or_pos (p.1 + p.2) with h0 | hpos
    · have hp : p.1 = 0 ∧ p.2 = 0 := by omega
      rw [Function.uncurry_apply_pair, hp.1, hp.2]; norm_num [g]
    · have hinv : ((p.1 : ℝ) + (p.2 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hpos)
      have hexp_le : Real.exp (-(p.1 : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
      have hnn : 0 ≤ g p.1 p.2 := mul_nonneg (inv_nonneg.mpr (by positivity)) (Real.exp_nonneg _)
      rw [Function.uncurry_apply_pair, Real.norm_of_nonneg hnn]
      nlinarith [Real.exp_nonneg (-(p.1 : ℝ))]
  have hLHS : (1 / 1 : ℝ) * (∫ ω, (∑ i : Fin 2, (B (pairIdx i) ω : ℝ))⁻¹ *
      (∏ i : Fin 1, Real.exp (-(1 * (B (pairIdx i.castSucc) ω : ℝ) *
        (arrivalTime ξ (pairIdx (Fin.last 1)) ω -
          arrivalTime ξ (pairIdx i.castSucc) ω)))) ∂P) =
      (5 / 24 : ℝ) * x + (7 / 48 : ℝ) * x ^ 2 := by
    rw [one_div_one, one_mul, integral_congr_ae hLHS_congr]
    have hmap : ∫ ω, g (B 0 ω) (B 1 ω) ∂P =
        ∫ p : ℕ × ℕ, Function.uncurry g p ∂(μB.prod μB) := by
      rw [← hpair, integral_map ((hQ.measurable_batch 0).prodMk
        (hQ.measurable_batch 1)).aemeasurable
        (Measurable.of_discrete).aestronglyMeasurable]; rfl
    rw [hmap, integral_prod _ hg_int]
    simp only [Function.uncurry_apply_pair, μB, integral_twoPointBatch, g, Nat.cast_one,
      Nat.cast_ofNat]
    norm_num [hexp1, hexp2]; ring
  have hRHS : (∫ ω, ∫ b : ℕ, (b : ℝ)⁻¹ *
      (∏ i : Fin 1, Real.exp (-(1 * (b : ℝ) *
        (arrivalTime ξ (pairIdx (Fin.last 1)) ω - arrivalTime ξ (pairIdx i.castSucc) ω))))
      ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) ∂P) =
      (1 / 2 : ℝ) * x + (1 / 4 : ℝ) * x ^ 2 := by
    simp_rw [Fin.prod_univ_one]
    rw [integral_twoPoint_castSucc_eval hae
      (fun g b ↦ (b : ℝ)⁻¹ * Real.exp (-(1 * (b : ℝ) * g)))]
    norm_num [hexp1, hexp2]; ring
  rw [hLHS, hRHS]
  intro heq
  have hdiff : (1 / (1 * (1 + 1))) * ((1 / 2 : ℝ) * x + (1 / 4 : ℝ) * x ^ 2) -
      ((5 / 24 : ℝ) * x + (7 / 48 : ℝ) * x ^ 2) = (1 / 48 : ℝ) * x * (2 - x) := by ring
  have hpos : 0 < (1 / 48 : ℝ) * x * (2 - x) := by
    have hx0 : 0 < x := Real.exp_pos (-1)
    have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    nlinarith
  linarith

/-- **Counterexample to literal equation (24) (`main.tex:506`) sign slip**: Replacing
$t + (A_{n_k} - A_{n_i})$ by $t - (A_{n_k} - A_{n_i})$ yields $1$ instead of $1/2$ at $t = 0$
for $k = 2$ batches in the $M^1/M/\infty$ queue. -/
theorem counterexample_batch_last_tuple_minus_sign :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ)
      (idx : Fin 2 → ℕ) (t : ℝ),
      IsGIBInfQueue (expMeasure 1) (expMeasure 1) (Measure.dirac 1) ξ S B P ∧
      StrictMono idx ∧ 0 ≤ t ∧
      P.real {ω | t < batchLastTupleOverlap
        (fun i ↦ arrivalTime ξ (idx i)) (fun i ↦ S (idx i)) (fun i ↦ B (idx i)) ω} ≠
        ∫ ω, (∏ i : Fin 2, (1 - ∫ b, (cdf (expMeasure 1)
          (t - (arrivalTime ξ (idx (Fin.last 1)) ω - arrivalTime ξ (idx i) ω))) ^ b
          ∂(Measure.dirac 1))) ∂P := by
  obtain ⟨Ω, _, P, _, ξ, S, B, hQ⟩ := exists_isGIBInfQueue_mmInf
  refine ⟨Ω, inferInstance, P, inferInstance, ξ, S, B, pairIdx, 0, hQ,
    strictMono_pairIdx, le_rfl, ?_⟩
  rw [batchLastTupleOverlap_prob_gt_exp one_pos hQ strictMono_pairIdx le_rfl,
    integral_batchLastTuple_mmInf_t0 hQ]
  have hC0 : 1 - cdf (expMeasure 1) 0 = 1 := by
    simp [cdf_expMeasure_one_of_nonpos le_rfl]
  have hC_nonpos : ∀ x ≤ 0, 1 - cdf (expMeasure 1) x = 1 := fun x hx ↦ by
    simp [cdf_expMeasure_one_of_nonpos hx]
  have hcongr : (fun ω ↦ ∏ i : Fin 2, (1 - ∫ b : ℕ, (cdf (expMeasure 1)
      (0 - (arrivalTime ξ (pairIdx (Fin.last 1)) ω - arrivalTime ξ (pairIdx i) ω))) ^ b
      ∂(Measure.dirac 1))) = fun ω ↦ ∏ i : Fin 2, ∫ b : ℕ, ((1 : ℝ) - cdf (expMeasure 1)
      (0 - (arrivalTime ξ (pairIdx (Fin.last 1)) ω - arrivalTime ξ (pairIdx i) ω))) ^ b
      ∂(Measure.dirac 1) := by
    ext ω; refine Finset.prod_congr rfl fun i _ ↦ by simp
  rw [hcongr, integral_minus_sign_rhs hQ.interarrival_nonneg hC0 hC_nonpos]; norm_num

/-- **Counterexample to literal equation (24) (`main.tex:506`) single-`B` formula**: Under
i.i.d. two-point batch sizes on `{1, 2}`, pulling the batch-size expectation outside the
$k$-fold product yields a strictly larger value than the true tail probability. -/
theorem counterexample_batch_last_tuple_single_batch :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ)
      (idx : Fin 2 → ℕ) (t : ℝ),
      IsGIBInfQueue (Measure.dirac 1) (expMeasure 1)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) ξ S B P ∧
      StrictMono idx ∧ 0 ≤ t ∧
      P.real {ω | t < batchLastTupleOverlap
        (fun i ↦ arrivalTime ξ (idx i)) (fun i ↦ S (idx i)) (fun i ↦ B (idx i)) ω} ≠
        ∫ ω, ∫ b, (∏ i : Fin 2, (1 - (cdf (expMeasure 1)
          (t + (arrivalTime ξ (idx (Fin.last 1)) ω - arrivalTime ξ (idx i) ω))) ^ b))
          ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) ∂P := by
  obtain ⟨Ω, _, P, _, ξ, S, B, hQ⟩ := exists_twoPointBatch_detArrival
  refine ⟨Ω, inferInstance, P, inferInstance, ξ, S, B, pairIdx, 1, hQ,
    strictMono_pairIdx, zero_le_one, ?_⟩
  rw [batchLastTupleOverlap_prob_gt hQ strictMono_pairIdx zero_le_one]
  have hae := ae_xi0_eq_one_of_dirac hQ
  set y₀ : ℝ := cdf (expMeasure 1) 2
  set y₁ : ℝ := cdf (expMeasure 1) 1
  have hy₀_pos : 0 < y₀ := by
    have h : y₀ = 1 - Real.exp (-2) := by
      dsimp only [y₀]; rw [cdf_expMeasure_eq one_pos]; norm_num
    rw [h]; linarith [Real.exp_lt_one_iff.mpr (show (-2 : ℝ) < 0 by norm_num)]
  have hy₀_lt : y₀ < 1 := TauCeti.Probability.cdf_expMeasure_lt_one one_pos 2
  have hy₁_pos : 0 < y₁ := by
    have h : y₁ = 1 - Real.exp (-1) := by
      dsimp only [y₁]; rw [cdf_expMeasure_eq one_pos]; norm_num
    rw [h]; linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]
  have hy₁_lt : y₁ < 1 := TauCeti.Probability.cdf_expMeasure_lt_one one_pos 1
  rw [integral_twoPoint_one_sub_prod_eval hae (fun y ↦ cdf (expMeasure 1) y),
    integral_twoPoint_single_eval hae (fun y b ↦ 1 - (cdf (expMeasure 1) y) ^ b)]
  simp only [pow_one]
  exact twoPoint_cdf_ne hy₀_pos hy₀_lt hy₁_pos hy₁_lt

/-- **Counterexample to literal equation (25) (`main.tex:525`)**: The printed formula
$1 - \mathbb{E}[\prod_{i=1}^k (1 - e^{-\mu \mathcal{B}(t + A_{n_k} - A_{n_i})})]$ vanishes in
its $i = k$ factor at $t = 0$ and thus evaluates to $1$ instead of $1/2$ for $k = 2$ batches in
the $M^1/M/\infty$ queue. -/
theorem counterexample_batch_last_tuple_exp_formula :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ)
      (idx : Fin 2 → ℕ) (t : ℝ),
      IsGIBInfQueue (expMeasure 1) (expMeasure 1) (Measure.dirac 1) ξ S B P ∧
      StrictMono idx ∧ 0 ≤ t ∧
      P.real {ω | t < batchLastTupleOverlap
        (fun i ↦ arrivalTime ξ (idx i)) (fun i ↦ S (idx i)) (fun i ↦ B (idx i)) ω} ≠
        1 - ∫ ω, ∫ b : ℕ, (∏ i : Fin 2, (1 - Real.exp (-(1 * (b : ℝ) *
          (t + (arrivalTime ξ (idx (Fin.last 1)) ω - arrivalTime ξ (idx i) ω))))))
          ∂(Measure.dirac 1) ∂P := by
  obtain ⟨Ω, _, P, _, ξ, S, B, hQ⟩ := exists_isGIBInfQueue_mmInf
  refine ⟨Ω, inferInstance, P, inferInstance, ξ, S, B, pairIdx, 0, hQ,
    strictMono_pairIdx, le_rfl, ?_⟩
  rw [batchLastTupleOverlap_prob_gt_exp one_pos hQ strictMono_pairIdx le_rfl,
    integral_batchLastTuple_mmInf_t0 hQ]
  have h0 : ∀ ω : Ω, (∫ b : ℕ, (∏ i : Fin 2, (1 - Real.exp (-(1 * (b : ℝ) *
      (0 + (arrivalTime ξ (pairIdx (Fin.last 1)) ω - arrivalTime ξ (pairIdx i) ω))))))
      ∂(Measure.dirac 1)) = 0 := fun ω ↦ by
    rw [integral_dirac, Fin.prod_univ_two]; simp [pairIdx]
  simp_rw [h0]; simp

end Papers.arxiv_2302_07410
