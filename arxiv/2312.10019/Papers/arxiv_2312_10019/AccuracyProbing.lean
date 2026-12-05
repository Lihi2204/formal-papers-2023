module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwanghee Choi, Jee-weon Jung, Shinji
   Watanabe, "Understanding Probe Behaviors through Variational Bounds of Mutual Information",
   arXiv:2312.10019 (v1), https://arxiv.org/abs/2312.10019v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10019.ProbingPrimitives

/-!
# Accuracy versus Cross-Entropy Mutual Information Bounds

This module formalizes Section 3.5 of Choi–Jung–Watanabe
(`arXiv:2312.10019v1`), comparing classification accuracy against cross-entropy variational mutual
information estimates:

* **Accuracy and argmax probability bounds**: `classifierAccuracy`, `classifierAccuracy_def`,
  `classifierAccuracy_nonneg`, `classifierAccuracy_le_one`, `one_sub_classifierAccuracy`,
  `IsArgmaxPred`, `isArgmaxPred_def`, `argmax_prob_bounds`.
* **Accuracy-vs-MI bounds**: `crossEntropyMI_acc_bounds`, `crossEntropyMI_acc_strict_bounds`,
  and `softmax_crossEntropyMI_acc_bounds`.
* **Sharpness counterexamples and divergence witness**:
  `erratum_mi_vs_acc_strict_lower_counterexample`,
  `erratum_mi_vs_acc_strict_upper_counterexample`, and `same_accuracy_different_mi_witness`.

## Source correspondence

* `sections/3_method.tex`:
  * `\label{eq:prob_bound}`: `IsArgmaxPred`, `argmax_prob_bounds`.
  * `\label{thm:mi_vs_acc}`, `\label{eq:mi_acc_bound}`: `crossEntropyMI_acc_bounds`,
    `crossEntropyMI_acc_strict_bounds`, `softmax_crossEntropyMI_acc_bounds`,
    `erratum_mi_vs_acc_strict_lower_counterexample`,
    `erratum_mi_vs_acc_strict_upper_counterexample`.
  * Accuracy-vs-MI divergence remark (line 168): `same_accuracy_different_mi_witness`.

## Formalization Notes

* `sections/3_method.tex` (`\label{thm:mi_vs_acc}`, Eqs. `(17)` and `(19)` in
  `arXiv:2312.10019v1`): strict inequalities `<` fail at equality configurations with
  $\hat{P}_\theta(y \mid x) = \epsilon$, $\hat{P}_\theta(y \mid x) = 1/2$, or
  $\hat{P}_\theta(y \mid x) = 1$; repaired with $\le$ in `argmax_prob_bounds` and
  `crossEntropyMI_acc_bounds` (with the exact strict `<` regime under $C \ge 2$, unique argmax,
  and $0 < \hat{a} < 1$ proved in `crossEntropyMI_acc_strict_bounds`), alongside compiling
  counterexamples in `erratum_mi_vs_acc_strict_lower_counterexample` and
  `erratum_mi_vs_acc_strict_upper_counterexample`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2312_10019

section AccuracyVsMutualInformation

variable {Ω α β : Type*} [MeasurableSpace Ω]

/-- Classification accuracy $\hat{a} = \mathbb{P}(\hat{y}(H) = Y)$ for predictor
`pred : α → β`. -/
noncomputable def classifierAccuracy (Y : Ω → β) (H : Ω → α) (P : Measure Ω)
    (pred : α → β) : ℝ :=
  P.real {ω | pred (H ω) = Y ω}

/-- Definitional unfolding of `classifierAccuracy`. -/
lemma classifierAccuracy_def (Y : Ω → β) (H : Ω → α) (P : Measure Ω) (pred : α → β) :
    classifierAccuracy Y H P pred = P.real {ω | pred (H ω) = Y ω} := rfl

/-- Accuracy is nonnegative. -/
theorem classifierAccuracy_nonneg (Y : Ω → β) (H : Ω → α) (P : Measure Ω) (pred : α → β) :
    0 ≤ classifierAccuracy Y H P pred := measureReal_nonneg

/-- Accuracy is at most `1` on a probability space. -/
theorem classifierAccuracy_le_one (Y : Ω → β) (H : Ω → α) (P : Measure Ω) [IsProbabilityMeasure P]
    (pred : α → β) : classifierAccuracy Y H P pred ≤ 1 := by
  simp [classifierAccuracy_def]

/-- Misclassification probability $1 - \hat{a} = \mathbb{P}(\hat{y}(H) \neq Y)$. -/
theorem one_sub_classifierAccuracy [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β} {H : Ω → α}
    (hY : Measurable Y) (hH : Measurable H) {pred : α → β} (hpred : Measurable pred) :
    1 - classifierAccuracy Y H P pred = P.real {ω | pred (H ω) ≠ Y ω} := by
  have hm : MeasurableSet {ω | pred (H ω) = Y ω} :=
    measurableSet_eq_fun (hpred.comp hH) hY
  have hc : {ω | pred (H ω) ≠ Y ω} = {ω | pred (H ω) = Y ω}ᶜ := by ext; simp
  rw [classifierAccuracy_def, hc, measureReal_compl hm, probReal_univ]

/-- Argmax prediction property: `pred a` maximizes the conditional distribution `q a`. -/
def IsArgmaxPred (q : α → β → ℝ) (pred : α → β) : Prop :=
  ∀ a : α, ∀ b : β, q a b ≤ q a (pred a)

/-- Definitional unfolding of `IsArgmaxPred`. -/
lemma isArgmaxPred_def (q : α → β → ℝ) (pred : α → β) :
    IsArgmaxPred q pred ↔ ∀ a : α, ∀ b : β, q a b ≤ q a (pred a) := Iff.rfl

/-- **Argmax probability bounds**: for any family of distributions `q : α → β → ℝ` on a finite
type `β` (with `C := Fintype.card β ≥ 1` since `y : β`) satisfying `0 ≤ q a b`, `∑ b, q a b = 1`,
and argmax predictor `pred : α → β`:
1. On a correct prediction `pred a = y`, $C^{-1} \le q(a, y) \le 1$.
2. On an incorrect prediction `pred a ≠ y`, $q(a, y) \le 2^{-1}$. -/
theorem argmax_prob_bounds [Fintype β] {q : α → β → ℝ} {pred : α → β}
    (hq_nn : ∀ a b, 0 ≤ q a b) (hq_sum : ∀ a, ∑ b : β, q a b = 1) (harg : IsArgmaxPred q pred)
    (a : α) (y : β) :
    (pred a = y → ((Fintype.card β : ℝ)⁻¹ ≤ q a y ∧ q a y ≤ 1)) ∧
      (pred a ≠ y → q a y ≤ 2⁻¹) := by
  classical
  have hy_le1 : q a y ≤ 1 := by
    calc q a y ≤ ∑ b : β, q a b :=
          Finset.single_le_sum (fun b _ ↦ hq_nn a b) (Finset.mem_univ y)
      _ = 1 := hq_sum a
  refine ⟨fun hcorr ↦ ⟨?_, hy_le1⟩, fun hwrong ↦ ?_⟩
  · have hC_pos : (0 : ℝ) < Fintype.card β :=
      Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨y⟩)
    have hsum_le : ∑ _ : β, q a (pred a) ≥ 1 := by
      rw [← hq_sum a]
      exact Finset.sum_le_sum fun b _ ↦ harg a b
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcorr] at hsum_le
    exact (inv_le_iff_one_le_mul₀' hC_pos).2 hsum_le
  · have hpair : q a y + q a (pred a) ≤ ∑ b : β, q a b := by
      have hsub : ({y, pred a} : Finset β) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ hq_nn a b
      rw [Finset.sum_pair hwrong.symm] at hle
      exact hle
    rw [hq_sum a] at hpair
    have h2 : 2 * q a y ≤ 1 := by linarith [harg a y]
    linarith

/-- **Accuracy-vs-MI bounds**: for measurable `Y : Ω → β` and `H : Ω → α` with `β` finite,
nonempty, and discrete (`C := Fintype.card β ≥ 1`), any `q : α → β → ℝ` measurable in its first
argument with `0 ≤ q a b`, `∑ b, q a b = 1`, and $0 < \epsilon \le q(H(\omega), Y(\omega)) \le 1$,
and any measurable argmax predictor `pred`, letting `acc := classifierAccuracy Y H P pred`
($\hat{a}$) and $\hat{I}_q := \mathrm{crossEntropyMI}\; Y\; H\; P\; q$,
$H_P(Y) - \hat{a}\log C + (1 - \hat{a})\log \epsilon \le \hat{I}_q \le
H_P(Y) - (1 - \hat{a})\log 2$. -/
theorem crossEntropyMI_acc_bounds [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Nonempty β] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {H : Ω → α} (hY : Measurable Y) (hH : Measurable H)
    {q : α → β → ℝ} (hq_meas : ∀ b : β, Measurable fun a ↦ q a b)
    (hq_nn : ∀ a b, 0 ≤ q a b) (hq_sum : ∀ a, ∑ b : β, q a b = 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hq_bd : ∀ ω, ε ≤ q (H ω) (Y ω) ∧ q (H ω) (Y ω) ≤ 1)
    {pred : α → β} (hpred : Measurable pred) (harg : IsArgmaxPred q pred) :
    let acc := classifierAccuracy Y H P pred
    shannonEntropyRVReal Y P - acc * Real.log (Fintype.card β : ℝ) +
        (1 - acc) * Real.log ε ≤ crossEntropyMI Y H P q ∧
      crossEntropyMI Y H P q ≤
        shannonEntropyRVReal Y P - (1 - acc) * Real.log 2 := by
  intro acc
  let A : Set Ω := {ω | pred (H ω) = Y ω}
  have hA_meas : MeasurableSet A := measurableSet_eq_fun (hpred.comp hH) hY
  have hqHY_meas : Measurable fun ω ↦ q (H ω) (Y ω) := by
    have hm : Measurable fun z : β × α ↦ q z.2 z.1 := by
      intro s hs
      have heq : (fun z : β × α ↦ q z.2 z.1) ⁻¹' s =
          ⋃ b : β, ({b} : Set β) ×ˢ ((fun a ↦ q a b) ⁻¹' s) := by ext ⟨b, a⟩; simp
      rw [heq]; exact MeasurableSet.iUnion fun b ↦ (measurableSet_singleton b).prod ((hq_meas b) hs)
    exact hm.comp (hY.prodMk hH)
  have hlogq_meas : Measurable fun ω ↦ Real.log (q (H ω) (Y ω)) :=
    Real.measurable_log.comp hqHY_meas
  have hlogq_int : Integrable (fun ω ↦ Real.log (q (H ω) (Y ω))) P := by
    refine .of_bound hlogq_meas.aestronglyMeasurable (-Real.log ε) (ae_of_all _ fun ω ↦ ?_)
    have hb := hq_bd ω
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by simpa using Real.log_le_log hε_pos hb.1,
      (Real.log_nonpos (hε_pos.trans_le hb.1).le hb.2).trans
        (neg_nonneg.2 (Real.log_nonpos hε_pos.le (hb.1.trans hb.2)))⟩
  have hC_pos : (0 : ℝ) < Fintype.card β :=
    Nat.cast_pos.2 (Fintype.card_pos_iff.2 ‹Nonempty β›)
  have hlo_pt : ∀ ω, A.indicator (fun _ ↦ -Real.log (Fintype.card β : ℝ)) ω +
      Aᶜ.indicator (fun _ ↦ Real.log ε) ω ≤ Real.log (q (H ω) (Y ω)) := fun ω ↦ by
    by_cases hω : ω ∈ A
    · have hbd1 := (argmax_prob_bounds hq_nn hq_sum harg (H ω) (Y ω)).1 hω
      simp only [Set.indicator_of_mem hω, Set.notMem_compl_iff.2 hω, Set.indicator_of_notMem,
        not_false_eq_true, add_zero]
      rw [← Real.log_inv]
      exact Real.log_le_log (inv_pos.2 hC_pos) hbd1.1
    · simp only [Set.indicator_of_notMem hω, Set.mem_compl_iff, hω, not_false_eq_true,
        Set.indicator_of_mem, zero_add]
      exact Real.log_le_log hε_pos (hq_bd ω).1
  have hhi_pt : ∀ ω, Real.log (q (H ω) (Y ω)) ≤
      Aᶜ.indicator (fun _ ↦ -Real.log 2) ω := fun ω ↦ by
    by_cases hω : ω ∈ A
    · simp only [Set.mem_compl_iff, hω, not_true_eq_false, Set.indicator_of_notMem,
        not_false_eq_true]
      exact Real.log_nonpos (hε_pos.trans_le (hq_bd ω).1).le (hq_bd ω).2
    · have hbd2 := (argmax_prob_bounds hq_nn hq_sum harg (H ω) (Y ω)).2 hω
      simp only [Set.mem_compl_iff, hω, not_false_eq_true, Set.indicator_of_mem]
      rw [← Real.log_inv]
      exact Real.log_le_log (hε_pos.trans_le (hq_bd ω).1) hbd2
  have hi_lo_int : Integrable (fun ω ↦ A.indicator (fun _ ↦ -Real.log (Fintype.card β : ℝ)) ω +
      Aᶜ.indicator (fun _ ↦ Real.log ε) ω) P :=
    ((integrable_const _).indicator hA_meas).add ((integrable_const _).indicator hA_meas.compl)
  have hi_hi_int : Integrable (fun ω ↦ Aᶜ.indicator (fun _ ↦ -Real.log 2) ω) P :=
    (integrable_const _).indicator hA_meas.compl
  have hlo := integral_mono hi_lo_int hlogq_int hlo_pt
  have hhi := integral_mono hlogq_int hi_hi_int hhi_pt
  rw [integral_add ((integrable_const _).indicator hA_meas)
      ((integrable_const _).indicator hA_meas.compl),
    integral_indicator hA_meas, integral_indicator hA_meas.compl,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    show P.real A = acc from rfl,
    show P.real Aᶜ = 1 - acc by rw [measureReal_compl hA_meas, probReal_univ]; rfl] at hlo
  rw [integral_indicator hA_meas.compl, setIntegral_const, smul_eq_mul,
    show P.real Aᶜ = 1 - acc by rw [measureReal_compl hA_meas, probReal_univ]; rfl] at hhi
  rw [crossEntropyMI_def]
  constructor <;> linarith

/-- **Strict accuracy-vs-MI bounds under non-degenerate unique argmax**: when $C \ge 2$, `pred` is
strictly unique (`b ≠ pred a → q a b < q a (pred a)`), and accuracy lies strictly in $(0, 1)$,
both inequalities in `crossEntropyMI_acc_bounds` hold strictly:
$H_P(Y) - \hat{a}\log C + (1 - \hat{a})\log \epsilon < \hat{I}_q <
H_P(Y) - (1 - \hat{a})\log 2$. -/
theorem crossEntropyMI_acc_strict_bounds [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (hC : 2 ≤ Fintype.card β) {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → β} {H : Ω → α} (hY : Measurable Y) (hH : Measurable H)
    {q : α → β → ℝ} (hq_meas : ∀ b : β, Measurable fun a ↦ q a b)
    (hq_nn : ∀ a b, 0 ≤ q a b) (hq_sum : ∀ a, ∑ b : β, q a b = 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hq_bd : ∀ ω, ε ≤ q (H ω) (Y ω) ∧ q (H ω) (Y ω) ≤ 1)
    {pred : α → β} (hpred : Measurable pred)
    (huniq : ∀ a b, b ≠ pred a → q a b < q a (pred a))
    (hacc_pos : 0 < classifierAccuracy Y H P pred)
    (hacc_lt1 : classifierAccuracy Y H P pred < 1) :
    let acc := classifierAccuracy Y H P pred
    shannonEntropyRVReal Y P - acc * Real.log (Fintype.card β : ℝ) +
        (1 - acc) * Real.log ε < crossEntropyMI Y H P q ∧
      crossEntropyMI Y H P q <
        shannonEntropyRVReal Y P - (1 - acc) * Real.log 2 := by
  classical
  intro acc
  let A : Set Ω := {ω | pred (H ω) = Y ω}
  have hA_meas : MeasurableSet A := measurableSet_eq_fun (hpred.comp hH) hY
  have harg : IsArgmaxPred q pred := fun a b ↦
    if hb : b = pred a then hb ▸ le_rfl else (huniq a b hb).le
  have hC_pos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.2 (by omega)
  have hqHY_meas : Measurable fun ω ↦ q (H ω) (Y ω) := by
    have hm : Measurable fun z : β × α ↦ q z.2 z.1 := by
      intro s hs
      have heq : (fun z : β × α ↦ q z.2 z.1) ⁻¹' s =
          ⋃ b : β, ({b} : Set β) ×ˢ ((fun a ↦ q a b) ⁻¹' s) := by ext ⟨b, a⟩; simp
      rw [heq]; exact MeasurableSet.iUnion fun b ↦ (measurableSet_singleton b).prod ((hq_meas b) hs)
    exact hm.comp (hY.prodMk hH)
  have hlogq_int : Integrable (fun ω ↦ Real.log (q (H ω) (Y ω))) P := by
    refine .of_bound (Real.measurable_log.comp hqHY_meas).aestronglyMeasurable
      (-Real.log ε) (ae_of_all _ fun ω ↦ ?_)
    have hb := hq_bd ω
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by simpa using Real.log_le_log hε_pos hb.1,
      (Real.log_nonpos (hε_pos.trans_le hb.1).le hb.2).trans
        (neg_nonneg.2 (Real.log_nonpos hε_pos.le (hb.1.trans hb.2)))⟩
  have hlo_str : ∀ ω ∈ A, -Real.log (Fintype.card β : ℝ) < Real.log (q (H ω) (Y ω)) := by
    intro ω hω
    have hcard : 1 < (Finset.univ : Finset β).card := by rw [Finset.card_univ]; omega
    obtain ⟨b₀, _, hb₀⟩ := Finset.exists_mem_ne hcard (Y ω)
    have hsum_lt : ∑ b : β, q (H ω) b < ∑ _ : β, q (H ω) (Y ω) := by
      refine Finset.sum_lt_sum (fun b _ ↦ ?_) ⟨b₀, Finset.mem_univ _, ?_⟩
      · have := harg (H ω) b; rwa [hω] at this
      · have := huniq (H ω) b₀ (by rwa [hω]); rwa [hω] at this
    rw [hq_sum (H ω), Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
    have hinv_lt : (Fintype.card β : ℝ)⁻¹ < q (H ω) (Y ω) :=
      (inv_lt_iff_one_lt_mul₀' hC_pos).2 hsum_lt
    rw [← Real.log_inv]
    exact Real.log_lt_log (inv_pos.2 hC_pos) hinv_lt
  have hhi_str : ∀ ω ∈ Aᶜ, Real.log (q (H ω) (Y ω)) < -Real.log 2 := by
    intro ω hω
    have hne : Y ω ≠ pred (H ω) := Ne.symm hω
    have hlt := huniq (H ω) (Y ω) hne
    have hpair : q (H ω) (Y ω) + q (H ω) (pred (H ω)) ≤ ∑ b : β, q (H ω) b := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({Y ω, pred (H ω)} : Finset β)) (fun b _ _ ↦ hq_nn (H ω) b)
      rwa [Finset.sum_pair hne] at hle
    rw [hq_sum (H ω)] at hpair
    have hq_lt : q (H ω) (Y ω) < 2⁻¹ := by linarith
    rw [← Real.log_inv]
    exact Real.log_lt_log (hε_pos.trans_le (hq_bd ω).1) hq_lt
  let fLo : Ω → ℝ := fun ω ↦ A.indicator (fun _ ↦ -Real.log (Fintype.card β : ℝ)) ω +
    Aᶜ.indicator (fun _ ↦ Real.log ε) ω
  have hfLo_int : Integrable fLo P :=
    ((integrable_const _).indicator hA_meas).add ((integrable_const _).indicator hA_meas.compl)
  have hdiffLo_nn : ∀ ω, 0 ≤ Real.log (q (H ω) (Y ω)) - fLo ω := fun ω ↦ by
    dsimp only [fLo]
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, Set.notMem_compl_iff.2 hω, Set.indicator_of_notMem,
        not_false_eq_true, add_zero]
      linarith [hlo_str ω hω]
    · simp only [Set.indicator_of_notMem hω, Set.mem_compl_iff, hω, not_false_eq_true,
        Set.indicator_of_mem, zero_add]
      linarith [Real.log_le_log hε_pos (hq_bd ω).1]
  have hPA_pos : 0 < P A := by
    have hne : P A ≠ 0 := fun h0 ↦ by
      have : acc = 0 := by simp [acc, classifierAccuracy_def, A, Measure.real, h0]
      linarith
    exact pos_iff_ne_zero.2 hne
  have hdiffLo_pos : 0 < ∫ ω, (Real.log (q (H ω) (Y ω)) - fLo ω) ∂P := by
    refine (integral_pos_iff_support_of_nonneg hdiffLo_nn (hlogq_int.sub hfLo_int)).2 ?_
    have hsub : A ⊆ Function.support (fun ω ↦ Real.log (q (H ω) (Y ω)) - fLo ω) := fun ω hω ↦ by
      simp only [Function.mem_support, fLo, Set.indicator_of_mem hω, Set.notMem_compl_iff.2 hω,
        Set.indicator_of_notMem, not_false_eq_true, add_zero]
      linarith [hlo_str ω hω]
    exact lt_of_lt_of_le hPA_pos (measure_mono hsub)
  rw [integral_sub hlogq_int hfLo_int] at hdiffLo_pos
  have hfLo_eq : ∫ ω, fLo ω ∂P = -(acc * Real.log (Fintype.card β : ℝ)) +
      (1 - acc) * Real.log ε := by
    dsimp only [fLo]
    rw [integral_add ((integrable_const _).indicator hA_meas)
        ((integrable_const _).indicator hA_meas.compl),
      integral_indicator hA_meas, integral_indicator hA_meas.compl,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      show P.real A = acc from rfl,
      show P.real Aᶜ = 1 - acc by rw [measureReal_compl hA_meas, probReal_univ]; rfl]
    ring
  let fHi : Ω → ℝ := Aᶜ.indicator (fun _ ↦ -Real.log 2)
  have hfHi_int : Integrable fHi P := (integrable_const _).indicator hA_meas.compl
  have hdiffHi_nn : ∀ ω, 0 ≤ fHi ω - Real.log (q (H ω) (Y ω)) := fun ω ↦ by
    dsimp only [fHi]
    by_cases hω : ω ∈ A
    · simp only [Set.mem_compl_iff, hω, not_true_eq_false, Set.indicator_of_notMem,
        not_false_eq_true]
      linarith [Real.log_nonpos (hε_pos.trans_le (hq_bd ω).1).le (hq_bd ω).2]
    · simp only [Set.mem_compl_iff, hω, not_false_eq_true, Set.indicator_of_mem]
      linarith [hhi_str ω hω]
  have hPAc_pos : 0 < P Aᶜ := by
    have hreal : P.real Aᶜ = 1 - acc := by rw [measureReal_compl hA_meas, probReal_univ]; rfl
    have hne : P Aᶜ ≠ 0 := fun h0 ↦ by
      have : P.real Aᶜ = 0 := by simp [Measure.real, h0]
      linarith
    exact pos_iff_ne_zero.2 hne
  have hdiffHi_pos : 0 < ∫ ω, (fHi ω - Real.log (q (H ω) (Y ω))) ∂P := by
    refine (integral_pos_iff_support_of_nonneg hdiffHi_nn (hfHi_int.sub hlogq_int)).2 ?_
    have hsub : Aᶜ ⊆ Function.support (fun ω ↦ fHi ω - Real.log (q (H ω) (Y ω))) := fun ω hω ↦ by
      simp only [Function.mem_support, fHi, Set.indicator_of_mem hω]
      linarith [hhi_str ω hω]
    exact lt_of_lt_of_le hPAc_pos (measure_mono hsub)
  rw [integral_sub hfHi_int hlogq_int] at hdiffHi_pos
  have hfHi_eq : ∫ ω, fHi ω ∂P = -((1 - acc) * Real.log 2) := by
    dsimp only [fHi]
    rw [integral_indicator hA_meas.compl, setIntegral_const, smul_eq_mul,
      show P.real Aᶜ = 1 - acc by rw [measureReal_compl hA_meas, probReal_univ]; rfl]
    ring
  rw [crossEntropyMI_def]
  constructor <;> linarith

/-- **Softmax specialization of the accuracy-vs-MI bounds**: for any measurable logit map
`g : α → β → ℝ` with `softmaxProb g` bounded below by `ε > 0` on `(H, Y)` and measurable argmax
predictor `pred`, `crossEntropyMI` satisfies both the accuracy bounds and the Barber–Agakov upper
bound `(mutualInfoRV Y H P).toReal`. -/
theorem softmax_crossEntropyMI_acc_bounds [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Nonempty β] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {H : Ω → α} (hY : Measurable Y) (hH : Measurable H)
    {g : α → β → ℝ} (hg_meas : ∀ b : β, Measurable fun a ↦ g a b)
    {ε : ℝ} (hε_pos : 0 < ε) (hq_bd : ∀ ω, ε ≤ softmaxProb g (H ω) (Y ω))
    {pred : α → β} (hpred : Measurable pred) (harg : IsArgmaxPred (softmaxProb g) pred) :
    let acc := classifierAccuracy Y H P pred
    shannonEntropyRVReal Y P - acc * Real.log (Fintype.card β : ℝ) +
        (1 - acc) * Real.log ε ≤ crossEntropyMI Y H P (softmaxProb g) ∧
      crossEntropyMI Y H P (softmaxProb g) ≤
        shannonEntropyRVReal Y P - (1 - acc) * Real.log 2 ∧
      crossEntropyMI Y H P (softmaxProb g) ≤ (mutualInfoRV Y H P).toReal := by
  have hq_meas : ∀ b : β, Measurable fun a ↦ softmaxProb g a b := fun b ↦ by
    simp only [softmaxProb_def, Finset.softmax_apply]
    exact (Real.measurable_exp.comp (hg_meas b)).div
      (Finset.measurable_sum Finset.univ fun b' _ ↦ Real.measurable_exp.comp (hg_meas b'))
  have hq_pos : ∀ a b, 0 < softmaxProb g a b := fun a b ↦ softmaxProb_pos g a b
  have hq_sum : ∀ a, ∑ b : β, softmaxProb g a b = 1 := fun a ↦ sum_softmaxProb_eq_one g a
  have hq_le1 : ∀ ω, softmaxProb g (H ω) (Y ω) ≤ 1 := fun ω ↦ by
    calc softmaxProb g (H ω) (Y ω)
        ≤ ∑ b : β, softmaxProb g (H ω) b :=
          Finset.single_le_sum (fun b _ ↦ (hq_pos (H ω) b).le) (Finset.mem_univ _)
      _ = 1 := hq_sum (H ω)
  have hacc := crossEntropyMI_acc_bounds (P := P) hY hH hq_meas (fun a b ↦ (hq_pos a b).le)
    hq_sum hε_pos (fun ω ↦ ⟨hq_bd ω, hq_le1 ω⟩) hpred harg
  have hlog_int : Integrable (fun ω ↦ Real.log (softmaxProb g (H ω) (Y ω))) P := by
    have hm : Measurable fun ω ↦ Real.log (softmaxProb g (H ω) (Y ω)) := by
      have hm0 : Measurable fun z : β × α ↦ softmaxProb g z.2 z.1 := by
        intro s hs
        have heq : (fun z : β × α ↦ softmaxProb g z.2 z.1) ⁻¹' s =
            ⋃ b : β, ({b} : Set β) ×ˢ ((fun a ↦ softmaxProb g a b) ⁻¹' s) := by
          ext ⟨b, a⟩; simp
        rw [heq]
        exact MeasurableSet.iUnion fun b ↦ (measurableSet_singleton b).prod ((hq_meas b) hs)
      exact Real.measurable_log.comp (hm0.comp (hY.prodMk hH))
    refine .of_bound hm.aestronglyMeasurable (-Real.log ε) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by simpa using Real.log_le_log hε_pos (hq_bd ω),
      (Real.log_nonpos (hq_pos (H ω) (Y ω)).le (hq_le1 ω)).trans
        (neg_nonneg.2 (Real.log_nonpos hε_pos.le ((hq_bd ω).trans (hq_le1 ω))))⟩
  have hba := crossEntropyMI_le_toReal_mutualInfoRV (P := P) hY.aemeasurable hH.aemeasurable
    hq_meas hq_pos (fun a ↦ (hq_sum a).le) hlog_int
  exact ⟨hacc.1, hacc.2, hba⟩

private noncomputable def uniformFin2 : Measure (Fin 2) :=
  (2 : ℝ≥0)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

private lemma uniformFin2_isProb : IsProbabilityMeasure uniformFin2 := ⟨by
  simp only [uniformFin2, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, ENNReal.smul_def, smul_eq_mul]
  norm_cast; norm_num⟩

private lemma uniformFin2_real (k : Fin 2) : uniformFin2.real {k} = 2⁻¹ := by
  fin_cases k <;> simp [uniformFin2, Measure.real]

private lemma uniformFin2_shannonEntropy_pos :
    0 < shannonEntropyRVReal (id : Fin 2 → Fin 2) uniformFin2 := by
  have heq : shannonEntropyRVReal (id : Fin 2 → Fin 2) uniformFin2 = Real.log 2 := by
    simp only [shannonEntropyRVReal_def, shannonEntropyReal_def, Measure.map_id, Fin.sum_univ_two,
      uniformFin2_real, Real.negMulLog, Real.log_inv]
    ring
  rw [heq]
  exact Real.log_pos (by norm_num)

/-- **Strict lower-bound counterexample for accuracy-vs-MI**: there exist a probability measure
`P` on `Fin 2`, random variables `Y, X : Fin 2 → Fin 2` with strictly positive label entropy
`0 < shannonEntropyRVReal Y P`, logits `g : Fin 2 → Fin 2 → ℝ`, a strict unique argmax predictor
`pred : Fin 2 → Fin 2`, and `ε > 0` with
$\epsilon \le \mathrm{softmaxProb}\; g\; (X(\omega))\; (Y(\omega)) < 1$ for all $\omega$ such that
$\mathrm{crossEntropyMI}\; Y\; X\; P\; (\mathrm{softmaxProb}\; g)$ equals the lower bound
$H_P(Y) - \hat{a} \log 2 + (1 - \hat{a}) \log \epsilon$ (where
$\hat{a} := \mathrm{classifierAccuracy}\; Y\; X\; P\; \mathrm{pred}$), so the inequality cannot be
strengthened to strict `<`. -/
theorem erratum_mi_vs_acc_strict_lower_counterexample :
    ∃ (P : Measure (Fin 2)) (_ : IsProbabilityMeasure P)
      (Y X : Fin 2 → Fin 2) (g : Fin 2 → Fin 2 → ℝ) (pred : Fin 2 → Fin 2) (ε : ℝ),
      0 < shannonEntropyRVReal Y P ∧ 0 < ε ∧
      (∀ ω, ε ≤ softmaxProb g (X ω) (Y ω) ∧ softmaxProb g (X ω) (Y ω) < 1) ∧
      (∀ x y, y ≠ pred x → softmaxProb g x y < softmaxProb g x (pred x)) ∧
      let acc := classifierAccuracy Y X P pred
      crossEntropyMI Y X P (softmaxProb g) =
        shannonEntropyRVReal Y P - acc * Real.log 2 + (1 - acc) * Real.log ε := by
  let _ := uniformFin2_isProb
  let g : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x = y then 0 else Real.log 3
  let pred : Fin 2 → Fin 2 := fun x ↦ 1 - x
  have hsoft_eq : ∀ x y : Fin 2, softmaxProb g x y = if x = y then 4⁻¹ else 3 / 4 := fun x y ↦ by
    fin_cases x <;> fin_cases y <;>
      simp [softmaxProb_def, Finset.softmax_apply, g, Fin.sum_univ_two, Real.exp_log] <;>
      norm_num
  refine ⟨uniformFin2, uniformFin2_isProb, id, id, g, pred, 4⁻¹, uniformFin2_shannonEntropy_pos,
    by norm_num, ?_, ?_, ?_⟩
  · intro ω; fin_cases ω <;> rw [hsoft_eq] <;> norm_num
  · intro x y hne; fin_cases x <;> fin_cases y <;>
      simp [pred, hsoft_eq] at hne ⊢ <;> norm_num
  · intro acc
    have hacc : acc = 0 := by
      have hemp : {ω : Fin 2 | pred ω = ω} = ∅ := by
        ext ω; fin_cases ω <;> simp [pred]
      simp [acc, classifierAccuracy_def, hemp]
    have hlog_eq : ∫ ω, Real.log (softmaxProb g ω ω) ∂uniformFin2 = Real.log 4⁻¹ := by
      have hpt : (fun ω : Fin 2 ↦ Real.log (softmaxProb g ω ω)) = fun _ ↦ Real.log 4⁻¹ := by
        ext ω; rw [hsoft_eq ω ω]; simp
      rw [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hacc, crossEntropyMI_def]
    change shannonEntropyRVReal id uniformFin2 +
        ∫ ω, Real.log (softmaxProb g ω ω) ∂uniformFin2 = _
    rw [hlog_eq]; ring

/-- **Strict upper-bound counterexample for accuracy-vs-MI**: on `Fin 2` with strictly positive
label entropy `0 < shannonEntropyRVReal Y P`, equality holds in the upper bound
$\hat{I} = H_P(Y) - (1 - \hat{a})\log 2$ (where
$\hat{a} := \mathrm{classifierAccuracy}\; Y\; X\; P\; \mathrm{pred}$), refuting strict `<`:
1. There exist `(P, Y, X, g, pred, ε)` with `0 < shannonEntropyRVReal Y P`, `0 < ε`,
   $\epsilon \le \mathrm{softmaxProb}\; g\; (X(\omega))\; (Y(\omega)) \le 1$, and argmax predictor
   `pred` for `softmaxProb g` attaining the equality.
2. There exist `(P, Y, X, q, pred, ε)` with `0 < shannonEntropyRVReal Y P`, `0 < ε`, conditional
   distribution `q` (`0 ≤ q a b`, `∑ b, q a b = 1`), $\epsilon \le q(X(\omega), Y(\omega)) \le 1$,
   and strict unique argmax predictor `pred` (`b ≠ pred a → q a b < q a (pred a)`) attaining the
   equality. -/
theorem erratum_mi_vs_acc_strict_upper_counterexample :
    (∃ (P : Measure (Fin 2)) (_ : IsProbabilityMeasure P)
        (Y X : Fin 2 → Fin 2) (g : Fin 2 → Fin 2 → ℝ) (pred : Fin 2 → Fin 2) (ε : ℝ),
        0 < shannonEntropyRVReal Y P ∧ 0 < ε ∧
        (∀ ω, ε ≤ softmaxProb g (X ω) (Y ω) ∧ softmaxProb g (X ω) (Y ω) ≤ 1) ∧
        IsArgmaxPred (softmaxProb g) pred ∧
        let acc := classifierAccuracy Y X P pred
        crossEntropyMI Y X P (softmaxProb g) =
          shannonEntropyRVReal Y P - (1 - acc) * Real.log 2) ∧
    (∃ (P : Measure (Fin 2)) (_ : IsProbabilityMeasure P)
        (Y X : Fin 2 → Fin 2) (q : Fin 2 → Fin 2 → ℝ) (pred : Fin 2 → Fin 2) (ε : ℝ),
        0 < shannonEntropyRVReal Y P ∧ 0 < ε ∧
        (∀ a b, 0 ≤ q a b) ∧ (∀ a, ∑ b : Fin 2, q a b = 1) ∧
        (∀ ω, ε ≤ q (X ω) (Y ω) ∧ q (X ω) (Y ω) ≤ 1) ∧
        (∀ a b, b ≠ pred a → q a b < q a (pred a)) ∧
        let acc := classifierAccuracy Y X P pred
        crossEntropyMI Y X P q = shannonEntropyRVReal Y P - (1 - acc) * Real.log 2) := by
  let _ := uniformFin2_isProb
  constructor
  · let g : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    let pred : Fin 2 → Fin 2 := fun x ↦ 1 - x
    have hsoft : ∀ x y : Fin 2, softmaxProb g x y = 2⁻¹ := fun x y ↦ by
      simp [softmaxProb_def, Finset.softmax_apply, g]
    refine ⟨uniformFin2, uniformFin2_isProb, id, id, g, pred, 4⁻¹, uniformFin2_shannonEntropy_pos,
      by norm_num, ?_, ?_, ?_⟩
    · intro ω; rw [hsoft]; norm_num
    · intro a b; rw [hsoft, hsoft]
    · intro acc
      have hacc : acc = 0 := by
        have hemp : {ω : Fin 2 | pred ω = ω} = ∅ := by ext ω; fin_cases ω <;> simp [pred]
        simp [acc, classifierAccuracy_def, hemp]
      have hlog : ∫ ω, Real.log (softmaxProb g ω ω) ∂uniformFin2 = -Real.log 2 := by
        simp_rw [hsoft, Real.log_inv]
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [hacc, crossEntropyMI_def]
      change shannonEntropyRVReal id uniformFin2 +
          ∫ ω, Real.log (softmaxProb g ω ω) ∂uniformFin2 = _
      rw [hlog]; ring
  · let q : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x = y then 1 else 0
    refine ⟨uniformFin2, uniformFin2_isProb, id, id, q, id, 4⁻¹, uniformFin2_shannonEntropy_pos,
      by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b; fin_cases a <;> fin_cases b <;> simp [q]
    · intro a; fin_cases a <;> simp [q]
    · intro ω; simp [q]; norm_num
    · intro a b hne
      have hab : a ≠ b := fun h ↦ hne h.symm
      simp [q, hab]
    · intro acc
      have hacc : acc = 1 := by
        simp [acc, classifierAccuracy_def, probReal_univ]
      have hlog : ∫ ω, Real.log (q ω ω) ∂uniformFin2 = 0 := by
        simp [q]
      rw [hacc, crossEntropyMI_def]
      change shannonEntropyRVReal id uniformFin2 + ∫ ω, Real.log (q ω ω) ∂uniformFin2 = _
      rw [hlog]; ring

private noncomputable def uniformFin4' : Measure (Fin 4) :=
  (4 : ℝ≥0)⁻¹ • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)

private lemma uniformFin4'_isProb : IsProbabilityMeasure uniformFin4' := ⟨by
  simp only [uniformFin4', smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, ENNReal.smul_def, smul_eq_mul]
  norm_cast; norm_num⟩

private lemma uniformFin4'_real (k : Fin 4) : uniformFin4'.real {k} = 4⁻¹ := by
  fin_cases k <;> simp [uniformFin4', Measure.real]

/-- **Accuracy-vs-MI divergence witness**: there exist a probability space `(Fin 4, P)`, random
variables `Y, X : Fin 4 → Fin 4`, two logit maps `g₁, g₂ : Fin 4 → Fin 4 → ℝ`, and a common
argmax predictor `pred` for both `softmaxProb g₁` and `softmaxProb g₂` such that `pred` has
accuracy `1/2` yet
`0.5 < crossEntropyMI Y X P (softmaxProb g₁) - crossEntropyMI Y X P (softmaxProb g₂)`. -/
theorem same_accuracy_different_mi_witness :
    ∃ (P : Measure (Fin 4)) (_ : IsProbabilityMeasure P)
      (Y X : Fin 4 → Fin 4) (g₁ g₂ : Fin 4 → Fin 4 → ℝ) (pred : Fin 4 → Fin 4),
      IsArgmaxPred (softmaxProb g₁) pred ∧
      IsArgmaxPred (softmaxProb g₂) pred ∧
      classifierAccuracy Y X P pred = 2⁻¹ ∧
      0.5 < crossEntropyMI Y X P (softmaxProb g₁) - crossEntropyMI Y X P (softmaxProb g₂) := by
  let _ := uniformFin4'_isProb
  let pred : Fin 4 → Fin 4 := fun k ↦ if k = 1 then 1 else 0
  let g₁ : Fin 4 → Fin 4 → ℝ := fun x y ↦
    if y = pred x then Real.log 2
    else if x = 0 ∨ x = 1 then Real.log (2 / 3)
    else if (x = 2 ∧ y = 2) ∨ (x = 3 ∧ y = 3) then Real.log 1.5
    else Real.log 0.25
  let g₂ : Fin 4 → Fin 4 → ℝ := fun x y ↦
    if y = pred x then Real.log 8
    else if x = 0 ∨ x = 1 then Real.log (2 / 3)
    else if (x = 2 ∧ y = 2) ∨ (x = 3 ∧ y = 3) then Real.log 0.05
    else Real.log 0.975
  have hexp1_eq : ∀ x y : Fin 4, Real.exp (g₁ x y) =
      if y = pred x then 2
      else if x = 0 ∨ x = 1 then 2 / 3
      else if (x = 2 ∧ y = 2) ∨ (x = 3 ∧ y = 3) then 1.5
      else 0.25 := fun x y ↦ by
    dsimp [g₁]; split_ifs <;> exact Real.exp_log (by norm_num)
  have hexp2_eq : ∀ x y : Fin 4, Real.exp (g₂ x y) =
      if y = pred x then 8
      else if x = 0 ∨ x = 1 then 2 / 3
      else if (x = 2 ∧ y = 2) ∨ (x = 3 ∧ y = 3) then 0.05
      else 0.975 := fun x y ↦ by
    dsimp [g₂]; split_ifs <;> exact Real.exp_log (by norm_num)
  have hs1 : ∀ x : Fin 4, ∑ y : Fin 4, Real.exp (g₁ x y) = 4 := fun x ↦ by
    simp_rw [hexp1_eq]
    fin_cases x <;> simp [Fin.sum_univ_four, pred] <;> norm_num
  have hs2 : ∀ x : Fin 4, ∑ y : Fin 4, Real.exp (g₂ x y) = 10 := fun x ↦ by
    simp_rw [hexp2_eq]
    fin_cases x <;> simp [Fin.sum_univ_four, pred] <;> norm_num
  have hsoft1 : ∀ x y : Fin 4, softmaxProb g₁ x y = Real.exp (g₁ x y) / 4 := fun x y ↦ by
    simp only [softmaxProb_def, Finset.softmax_apply, hs1]
  have hsoft2 : ∀ x y : Fin 4, softmaxProb g₂ x y = Real.exp (g₂ x y) / 10 := fun x y ↦ by
    simp only [softmaxProb_def, Finset.softmax_apply, hs2]
  refine ⟨uniformFin4', uniformFin4'_isProb, id, id, g₁, g₂, pred, ?_, ?_, ?_, ?_⟩
  · intro x y; rw [hsoft1, hsoft1, hexp1_eq, hexp1_eq]
    fin_cases x <;> fin_cases y <;> simp [pred] <;> norm_num
  · intro x y; rw [hsoft2, hsoft2, hexp2_eq, hexp2_eq]
    fin_cases x <;> fin_cases y <;> simp [pred] <;> norm_num
  · have hset : {k : Fin 4 | pred k = id k} = ({0} ∪ {1} : Set (Fin 4)) := by
      ext k; fin_cases k <;> simp [pred]
    change uniformFin4'.real {k : Fin 4 | pred k = id k} = 2⁻¹
    rw [hset, measureReal_union (by simp) (measurableSet_singleton 1),
      uniformFin4'_real 0, uniformFin4'_real 1]
    norm_num
  · rw [crossEntropyMI_def, crossEntropyMI_def]
    have hI1 : ∫ ω, Real.log (softmaxProb g₁ ω ω) ∂uniformFin4' =
        (-Real.log 2 + Real.log (3 / 8)) / 2 := by
      rw [integral_fintype Integrable.of_finite, Fin.sum_univ_four]
      simp_rw [smul_eq_mul, uniformFin4'_real, hsoft1, hexp1_eq]
      simp only [pred, Fin.isValue, zero_ne_one, ↓reduceIte, Fin.reduceEq, or_self, and_self,
        or_true, or_false]
      rw [show (2 : ℝ) / 4 = 2⁻¹ by norm_num, show (1.5 : ℝ) / 4 = 3 / 8 by norm_num, Real.log_inv]
      ring
    have hI2 : ∫ ω, Real.log (softmaxProb g₂ ω ω) ∂uniformFin4' =
        (Real.log (4 / 5) - Real.log 200) / 2 := by
      rw [integral_fintype Integrable.of_finite, Fin.sum_univ_four]
      simp_rw [smul_eq_mul, uniformFin4'_real, hsoft2, hexp2_eq]
      simp only [pred, Fin.isValue, zero_ne_one, ↓reduceIte, Fin.reduceEq, or_self, and_self,
        or_true, or_false]
      rw [show (8 : ℝ) / 10 = 4 / 5 by norm_num, show (0.05 : ℝ) / 10 = 200⁻¹ by norm_num,
        Real.log_inv]
      ring
    change 0.5 < (shannonEntropyRVReal (id : Fin 4 → Fin 4) uniformFin4' +
        ∫ ω, Real.log (softmaxProb g₁ ω ω) ∂uniformFin4') -
      (shannonEntropyRVReal (id : Fin 4 → Fin 4) uniformFin4' +
        ∫ ω, Real.log (softmaxProb g₂ ω ω) ∂uniformFin4')
    rw [hI1, hI2]
    have hdiff : (shannonEntropyRVReal (id : Fin 4 → Fin 4) uniformFin4' +
          (-Real.log 2 + Real.log (3 / 8)) / 2) -
        (shannonEntropyRVReal (id : Fin 4 → Fin 4) uniformFin4' +
          (Real.log (4 / 5) - Real.log 200) / 2) =
        Real.log (375 / 8) / 2 := by
      have hl : (-Real.log 2 + Real.log (3 / 8)) - (Real.log (4 / 5) - Real.log 200) =
          Real.log (375 / 8) := by
        rw [← Real.log_inv (2 : ℝ), ← Real.log_mul (by norm_num) (by norm_num),
          sub_eq_add_neg, neg_sub, sub_eq_add_neg (Real.log 200),
          ← Real.log_inv (4 / 5 : ℝ),
          ← Real.log_mul (by norm_num) (by norm_num),
          ← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      linarith
    rw [hdiff]
    have hexp1 : Real.exp 1 ≤ 4 := by
      have hm := Real.add_one_le_exp (-1 / 2 : ℝ)
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg] at hm
      have hp : 0 < Real.exp (1 / 2) := Real.exp_pos _
      have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ 1 := by
        have hle : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by linarith
        calc (1 / 2 : ℝ) * Real.exp (1 / 2)
            ≤ (Real.exp (1 / 2))⁻¹ * Real.exp (1 / 2) := mul_le_mul_of_nonneg_right hle hp.le
          _ = 1 := inv_mul_cancel₀ hp.ne'
      have h2 : ((1 / 2 : ℝ) * Real.exp (1 / 2)) ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (by positivity) hmul 2
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow] at h2
      linarith
    have hexp2 : Real.exp 2 ≤ 16 := by
      rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      nlinarith [Real.exp_pos 1]
    have hlog37 : (2 : ℝ) < Real.log (375 / 8) := by
      rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos _) (by linarith)
    linarith

end AccuracyVsMutualInformation

end Papers.arxiv_2312_10019
