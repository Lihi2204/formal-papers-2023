module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael J. Neely, "A
   Two-Player Resource-Sharing Game with Asymmetric Information", arXiv:2306.08791 (v3),
   https://arxiv.org/abs/2306.08791. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2306_08791.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case Reformulation, Concavity, and Achievable Moment Convexity

Section 4 of `arXiv:2306.08791v1` (`main_v3.tex`): worst-case expected utility reformulation,
worst-case opponent strategy, Appendix A (`lemma:obj_cvx`), and Theorem `lemma:4` (convexity of
`achievableSet` and the `a = 0` simplex characterization).

## Main declarations

- `mergedMoment`, `strategyMoment`, `lambdaWeight`, `condUtilityA_eq_worstCase`.
- `worstCaseStrategyB`, `isPureStrategyB_worstCaseStrategyB`,
  `condUtilityA_worstCaseStrategyB_le`, `condUtilityA_worstCaseStrategyB_eq_worstCaseObj`.
- `concaveOn_worstCaseObj`, `worstCaseObj_sub_ge`, `worstCaseObj_sub_le`,
  `worstCaseObj_monotone`, `abs_worstCaseObj_sub_le`.
- `mixStrategyA`, `probA_mixStrategyA`, `rewardMassA_mixStrategyA`, `convex_achievableSet`,
  `simplexStrategyA`, `snd_image_achievableSet_eq_probSimplexSet`,
  `achievableSet_eq_univ_prod_probSimplexSet_of_A_eq_empty`.

## Source correspondence

- `main_v3.tex` Section 4: Eq. `eqn:r_A_B`, Eq. `eqn:lambda_k`, Lemma `lemma:worst_case_strategy`,
  Eq. `eqn:init_obj`, Theorem `lemma:obj_cvx` (Appendix A), Theorem `lemma:4`.

## Formalization notes

Appendix B of `main_v3.tex` derives convexity of `achievableSet` via point-mass conditional
probabilities `P^A_k(x, z)` set to `0` when `Pr{X = x, Z = z} = 0`, which vanishes identically
for continuous reward distributions. We replace that argument with piecewise `[0, 1)`-rescaling
`mixStrategyA` of the uniform randomization variable `U^A` independent of `W`.
-/

public section

namespace Papers.arxiv_2306_08791

open MeasureTheory ProbabilityTheory Finset

/-! ### 1. Worst-Case Reformulation and Opponent Strategy -/

/-- Merges player A's conditional reward masses `q : P.A → ℝ` on `A` with conditional choice
probabilities `p : Fin n → ℝ` on `A^c` into a single moment vector in `Fin n → ℝ`. -/
def mergedMoment {n : ℕ} (P : ResourcePartition n) (q : P.A → ℝ) (p : Fin n → ℝ)
    (k : Fin n) : ℝ :=
  if hk : k ∈ P.A then q ⟨k, hk⟩ else p k

theorem mergedMoment_def {n : ℕ} (P : ResourcePartition n) (q : P.A → ℝ) (p : Fin n → ℝ)
    (k : Fin n) : mergedMoment P q p k = if hk : k ∈ P.A then q ⟨k, hk⟩ else p k := (rfl)

@[simp] theorem mergedMoment_of_mem_A {n : ℕ} (P : ResourcePartition n) (q : P.A → ℝ)
    (p : Fin n → ℝ) {k : Fin n} (hk : k ∈ P.A) : mergedMoment P q p k = q ⟨k, hk⟩ :=
  by rw [mergedMoment_def]; split_ifs; rfl

@[simp] theorem mergedMoment_of_notMem_A {n : ℕ} (P : ResourcePartition n) (q : P.A → ℝ)
    (p : Fin n → ℝ) {k : Fin n} (hk : k ∉ P.A) : mergedMoment P q p k = p k :=
  by rw [mergedMoment_def]; split_ifs; rfl

theorem mergedMoment_of_mem_Ac {n : ℕ} (P : ResourcePartition n) (q : P.A → ℝ) (p : Fin n → ℝ)
    {k : Fin n} (hk : k ∈ P.Ac) :
    mergedMoment P q p k = p k := mergedMoment_of_notMem_A P q p (P.mem_Ac_iff.mp hk)

/-- Merged conditional moment vector `(q^A, p^A_{A^c})` induced by player A's strategy `gA`. -/
noncomputable def strategyMoment {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (z : P.AB → ℝ) (k : Fin n) : ℝ :=
  mergedMoment P (fun j : P.A ↦ rewardMassA P μ W UA gA z j.1) (probA P μ W UA gA z) k

theorem strategyMoment_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (z : P.AB → ℝ) (k : Fin n) :
    strategyMoment P μ W UA gA z k = mergedMoment P
      (fun j : P.A ↦ rewardMassA P μ W UA gA z j.1) (probA P μ W UA gA z) k := (rfl)

@[simp] theorem strategyMoment_of_mem_A {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (z : P.AB → ℝ) {k : Fin n} (hk : k ∈ P.A) :
    strategyMoment P μ W UA gA z k = rewardMassA P μ W UA gA z k :=
  by rw [strategyMoment_def, mergedMoment_of_mem_A _ _ _ hk]

@[simp] theorem strategyMoment_of_notMem_A {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (z : P.AB → ℝ) {k : Fin n} (hk : k ∉ P.A) :
    strategyMoment P μ W UA gA z k = probA P μ W UA gA z k :=
  by rw [strategyMoment_def, mergedMoment_of_notMem_A _ _ _ hk]

theorem strategyMoment_of_mem_Ac {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (z : P.AB → ℝ) {k : Fin n} (hk : k ∈ P.Ac) :
    strategyMoment P μ W UA gA z k = probA P μ W UA gA z k :=
  strategyMoment_of_notMem_A P μ W UA gA z (P.mem_Ac_iff.mp hk)

/-- Random adversary penalty weight `Λ_k = Ω_k * q^A_k` for `k ∈ A` and `Λ_k = Ω_k * p^A_k`
for `k ∈ A^c`. -/
noncomputable def lambdaWeight {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (z : P.AB → ℝ) (k : Fin n) (ω : Ω) : ℝ :=
  worstCaseOmega P μ W z k ω * strategyMoment P μ W UA gA z k

theorem lambdaWeight_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (z : P.AB → ℝ) (k : Fin n) (ω : Ω) :
    lambdaWeight P μ W UA gA z k ω =
      worstCaseOmega P μ W z k ω * strategyMoment P μ W UA gA z k := (rfl)

@[simp] theorem lambdaWeight_of_mem_A {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (z : P.AB → ℝ) {k : Fin n} (hk : k ∈ P.A) (ω : Ω) :
    lambdaWeight P μ W UA gA z k ω = rewardMassA P μ W UA gA z k :=
  by rw [lambdaWeight_def, worstCaseOmega_of_mem_A _ _ _ _ hk,
    strategyMoment_of_mem_A _ _ _ _ _ _ hk, one_mul]

@[simp] theorem lambdaWeight_of_mem_B {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (z : P.AB → ℝ) {k : Fin n} (hk : k ∈ P.B) (ω : Ω) :
    lambdaWeight P μ W UA gA z k ω = W k ω * probA P μ W UA gA z k :=
  by rw [lambdaWeight_def, worstCaseOmega_of_mem_B _ _ _ _ hk,
    strategyMoment_of_notMem_A _ _ _ _ _ _ (Finset.disjoint_right.mp P.disjoint_AB hk)]

@[simp] theorem lambdaWeight_of_mem_CAB {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (z : P.AB → ℝ) {k : Fin n} (hk : k ∈ P.C ∪ P.AB) (ω : Ω) :
    lambdaWeight P μ W UA gA z k ω = condMeanReward P μ W z k * probA P μ W UA gA z k :=
  by rw [lambdaWeight_def, worstCaseOmega_of_mem_CAB _ _ _ _ hk,
    strategyMoment_of_notMem_A _ _ _ _ _ _ (Finset.disjoint_right.mp P.disjoint_A_CAB hk)]

private lemma measurable_worstCaseOmega {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ}
    (hWm : ∀ k, Measurable (W k)) (z : P.AB → ℝ) (k : Fin n) :
    Measurable (worstCaseOmega P μ W z k) := by
  rw [funext (worstCaseOmega_def P μ W z k)]
  by_cases hkA : k ∈ P.A <;> by_cases hkB : k ∈ P.B <;>
    simp only [hkA, hkB, ↓reduceIte, measurable_const, hWm k]

private lemma integrable_worstCaseOmega {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsFiniteMeasure μ]
    {W : Fin n → Ω → ℝ} (hWi : ∀ k, Integrable (W k) μ) (z : P.AB → ℝ) (k : Fin n) :
    Integrable (worstCaseOmega P μ W z k) μ := by
  rw [funext (worstCaseOmega_def P μ W z k)]
  by_cases hkA : k ∈ P.A <;> by_cases hkB : k ∈ P.B <;>
    simp only [hkA, hkB, ↓reduceIte, integrable_const, hWi k]

private lemma worstCaseOmega_nonneg {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ}
    (hW : ∀ k ω, 0 ≤ W k ω) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (k : Fin n) (ω : Ω) :
    0 ≤ worstCaseOmega P μ W z k ω := by
  rw [worstCaseOmega_def]
  split_ifs <;> [exact zero_le_one; exact hW k ω; exact condMeanReward_nonneg P μ hW hz k]

private lemma integral_worstCaseOmega {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Fin n → Ω → ℝ) (z : P.AB → ℝ) (k : Fin n) :
    ∫ ω, worstCaseOmega P μ W z k ω ∂μ = if k ∈ P.A then 1 else condMeanReward P μ W z k := by
  by_cases hkA : k ∈ P.A
  · simp [hkA]
  · simp only [hkA, ↓reduceIte]
    by_cases hkB : k ∈ P.B
    · simp_rw [worstCaseOmega_of_mem_B _ _ _ _ hkB,
        condMeanReward_of_notMem_AB _ _ _ _ (Finset.disjoint_left.mp P.disjoint_BAB hkB)]
    · have hkCAB : k ∈ P.C ∪ P.AB := by
        have := P.mem_Ac_iff.mpr hkA; rw [P.Ac_def] at this
        simp only [Finset.mem_union] at this ⊢; tauto
      simp [hkCAB]

private lemma measurable_lambdaWeight {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ}
    (hWm : ∀ k, Measurable (W k)) (UA : Ω → ℝ) (gA : StrategyA P) (z : P.AB → ℝ) (k : Fin n) :
    Measurable (lambdaWeight P μ W UA gA z k) :=
  (funext (lambdaWeight_def P μ W UA gA z k)) ▸
    (measurable_worstCaseOmega P μ hWm z k).mul_const _

private lemma integrable_lambdaWeight {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsFiniteMeasure μ]
    {W : Fin n → Ω → ℝ} (hWi : ∀ k, Integrable (W k) μ)
    (UA : Ω → ℝ) (gA : StrategyA P) (z : P.AB → ℝ) (k : Fin n) :
    Integrable (lambdaWeight P μ W UA gA z k) μ :=
  (funext (lambdaWeight_def P μ W UA gA z k)) ▸
    (integrable_worstCaseOmega P μ hWi z k).mul_const _

private lemma integrable_finset_sup' {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Fin n → Ω → ℝ}
    (hfm : ∀ j, Measurable (f j)) (hfi : ∀ j, Integrable (f j) μ) :
    Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j ω)) μ := by
  have hm : Measurable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j ω)) := by
    convert Finset.measurable_sup' Finset.univ_nonempty fun j _ ↦ hfm j using 1
    ext ω; simp [Finset.sup'_apply]
  refine (integrable_finsetSum Finset.univ fun k _ ↦ (hfi k).norm).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hle : ∀ j, |f j ω| ≤ ∑ k : Fin n, ‖f k ω‖ := fun j ↦ by
    simpa only [Real.norm_eq_abs] using
      Finset.single_le_sum (fun k _ ↦ norm_nonneg (f k ω)) (Finset.mem_univ j)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [Finset.le_sup' (fun j ↦ f j ω) (Finset.mem_univ (0 : Fin n)), hle 0,
      neg_abs_le (f 0 ω)],
    Finset.sup'_le _ _ fun j _ ↦ by linarith [hle j, le_abs_self (f j ω)]⟩

private lemma measurable_actionB {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : ResourcePartition n} {W : Fin n → Ω → ℝ} {UB : Ω → ℝ}
    (hUBm : Measurable UB) (hWm : ∀ k, Measurable (W k)) (gB : StrategyB P) (z : P.AB → ℝ) :
    Measurable (fun ω ↦ gB (UB ω) (fun j : P.B ↦ W j.1 ω) z) :=
  gB.measurable_toFun.comp
    (hUBm.prodMk ((Measurable.of_eval fun j : P.B ↦ hWm j.1).prodMk measurable_const))

private lemma integrable_lambdaWeight_mul_ind {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsFiniteMeasure μ]
    {W : Fin n → Ω → ℝ} (hWi : ∀ k, Integrable (W k) μ)
    (UA : Ω → ℝ) (gA : StrategyA P) (z : P.AB → ℝ)
    {α : Ω → Fin n} (hαm : Measurable α) (k : Fin n) :
    Integrable (fun ω ↦ lambdaWeight P μ W UA gA z k ω * (if α ω = k then (1 : ℝ) else 0)) μ :=
  (integrable_lambdaWeight P μ hWi UA gA z k).mono
    ((integrable_lambdaWeight P μ hWi UA gA z k).aestronglyMeasurable.mul
      (Measurable.ite (hαm (measurableSet_singleton k)) measurable_const
        measurable_const).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ by by_cases h : α ω = k <;> simp [h])

private lemma condUtilityA_eq_worstCase_of_measurable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsFiniteMeasure μ]
    {W : Fin n → Ω → ℝ} (hWi : ∀ k, Integrable (W k) μ)
    (UA UB : Ω → ℝ) (gA : StrategyA P) (gB : StrategyB P) (z : P.AB → ℝ)
    (hαm : Measurable (fun ω ↦ gB (UB ω) (fun j : P.B ↦ W j.1 ω) z)) :
    condUtilityA P μ W UA UB gA gB z =
      (∑ k ∈ P.A, rewardMassA P μ W UA gA z k) +
        (∑ k ∈ P.Ac, condMeanReward P μ W z k * probA P μ W UA gA z k) -
        (1 / 2 : ℝ) * ∫ ω,
          ((∑ k ∈ P.A, lambdaWeight P μ W UA gA z k ω *
              (if gB (UB ω) (fun j : P.B ↦ W j.1 ω) z = k then (1 : ℝ) else 0)) +
            ∑ k ∈ P.Ac, lambdaWeight P μ W UA gA z k ω *
              (if gB (UB ω) (fun j : P.B ↦ W j.1 ω) z = k then (1 : ℝ) else 0)) ∂μ := by
  have hint := integrable_lambdaWeight_mul_ind P μ hWi UA gA z hαm
  have hsumA : ∫ ω, (∑ k ∈ P.A, lambdaWeight P μ W UA gA z k ω *
      (if gB (UB ω) (fun j : P.B ↦ W j.1 ω) z = k then (1 : ℝ) else 0)) ∂μ =
      ∑ k ∈ P.A, rewardMassA P μ W UA gA z k * probB P μ W UB gB z k := by
    rw [integral_finsetSum P.A fun k _ ↦ hint k]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp_rw [lambdaWeight_of_mem_A _ _ _ _ _ _ hk]; rw [integral_const_mul, ← probB_def]
  have hsumAc : ∫ ω, (∑ k ∈ P.Ac, lambdaWeight P μ W UA gA z k ω *
      (if gB (UB ω) (fun j : P.B ↦ W j.1 ω) z = k then (1 : ℝ) else 0)) ∂μ =
      (∑ k ∈ P.B, probA P μ W UA gA z k * rewardMassB P μ W UB gB z k) +
        ∑ k ∈ P.C ∪ P.AB,
          condMeanReward P μ W z k * probA P μ W UA gA z k * probB P μ W UB gB z k := by
    rw [integral_finsetSum P.Ac fun k _ ↦ hint k, P.sum_Ac_eq]
    congr 1 <;> refine Finset.sum_congr rfl fun k hk ↦ ?_
    · simp_rw [lambdaWeight_of_mem_B _ _ _ _ _ _ hk, mul_assoc, mul_left_comm (W k _)]
      rw [integral_const_mul, ← rewardMassB_def]
    · simp_rw [lambdaWeight_of_mem_CAB _ _ _ _ _ _ hk]
      rw [integral_const_mul, ← probB_def, mul_assoc]
  rw [condUtilityA_def, integral_add (integrable_finsetSum P.A fun k _ ↦ hint k)
    (integrable_finsetSum P.Ac fun k _ ↦ hint k), hsumA, hsumAc, add_assoc]

/-- Worst-case reformulation of player A's conditional expected utility against an arbitrary
strategy `gB` of player B. -/
theorem condUtilityA_eq_worstCase {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsFiniteMeasure μ]
    {W : Fin n → Ω → ℝ} {UA UB : Ω → ℝ}
    (hUBm : Measurable UB) (hWm : ∀ k, Measurable (W k)) (hWi : ∀ k, Integrable (W k) μ)
    (gA : StrategyA P) (gB : StrategyB P) (z : P.AB → ℝ) :
    condUtilityA P μ W UA UB gA gB z =
      (∑ k ∈ P.A, rewardMassA P μ W UA gA z k) +
        (∑ k ∈ P.Ac, condMeanReward P μ W z k * probA P μ W UA gA z k) -
        (1 / 2 : ℝ) * ∫ ω,
          ((∑ k ∈ P.A, lambdaWeight P μ W UA gA z k ω *
              (if gB (UB ω) (fun j : P.B ↦ W j.1 ω) z = k then (1 : ℝ) else 0)) +
            ∑ k ∈ P.Ac, lambdaWeight P μ W UA gA z k ω *
              (if gB (UB ω) (fun j : P.B ↦ W j.1 ω) z = k then (1 : ℝ) else 0)) ∂μ :=
  condUtilityA_eq_worstCase_of_measurable P μ hWi UA UB gA gB z (measurable_actionB hUBm hWm gB z)

/-- Pure worst-case opponent strategy choosing `argMaxFin (fun k ↦ lambdaWeight ... k ω)` with
lowest-index tie-breaking. -/
noncomputable def worstCaseStrategyB {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (z : P.AB → ℝ) : StrategyB P :=
  StrategyB.ofPure P
    (fun y _ ↦ argMaxFin fun k : Fin n ↦
      (if hk : k ∈ P.A then (1 : ℝ)
       else if hkB : k ∈ P.B then y ⟨k, hkB⟩
       else condMeanReward P μ W z k) * strategyMoment P μ W UA gA z k)
    (measurable_argMaxFin _ fun k ↦ by
      by_cases hk : k ∈ P.A <;> [simp only [hk, ↓reduceDIte]; by_cases hkB : k ∈ P.B]
      · exact measurable_const
      · simp only [hk, ↓reduceDIte, hkB]
        exact ((measurable_pi_apply (⟨k, hkB⟩ : P.B)).comp measurable_fst).mul_const _
      · simp only [hk, ↓reduceDIte, hkB]; exact measurable_const)

@[simp] theorem worstCaseStrategyB_apply {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (z : P.AB → ℝ) (u : ℝ) (ω : Ω) (z' : P.AB → ℝ) :
    worstCaseStrategyB P μ W UA gA z u (fun j : P.B ↦ W j.1 ω) z' =
      argMaxFin (fun k : Fin n ↦ lambdaWeight P μ W UA gA z k ω) := by
  rw [worstCaseStrategyB, StrategyB.ofPure_apply]
  congr 1; ext k; rw [lambdaWeight_def, worstCaseOmega_def]
  by_cases hkA : k ∈ P.A <;> [simp [hkA]; by_cases hkB : k ∈ P.B <;> simp [hkA, hkB]]

/-- The worst-case opponent strategy `worstCaseStrategyB` is pure. -/
theorem isPureStrategyB_worstCaseStrategyB {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (z : P.AB → ℝ) :
    IsPureStrategyB (worstCaseStrategyB P μ W UA gA z) := isPureStrategyB_ofPure P _ _

private lemma sum_mul_ite_eq {n : ℕ} (f : Fin n → ℝ) (α : Fin n) :
    ∑ k : Fin n, f k * (if α = k then (1 : ℝ) else 0) = f α := by
  rw [Finset.sum_congr rfl fun k _ ↦ show f k * (if α = k then (1 : ℝ) else 0) =
    if k = α then f k else 0 from by by_cases h : α = k <;> simp [h, Ne.symm]]
  simp [Finset.sum_ite_eq']

private lemma apply_argMaxFin_eq_sup' {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    f (argMaxFin f) = Finset.univ.sup' Finset.univ_nonempty f :=
  le_antisymm (Finset.le_sup' f (Finset.mem_univ _))
    (Finset.sup'_le _ _ fun k _ ↦ le_apply_argMaxFin f k)

private lemma linear_part_strategyMoment {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (z : P.AB → ℝ) :
    (∑ j ∈ P.A, strategyMoment P μ W UA gA z j) +
        (∑ j ∈ P.Ac, condMeanReward P μ W z j * strategyMoment P μ W UA gA z j) =
      (∑ k ∈ P.A, rewardMassA P μ W UA gA z k) +
        (∑ k ∈ P.Ac, condMeanReward P μ W z k * probA P μ W UA gA z k) := by
  congr 1 <;> [exact Finset.sum_congr rfl fun _ hk ↦ strategyMoment_of_mem_A _ _ _ _ _ _ hk;
    exact Finset.sum_congr rfl fun _ hk ↦ congr_arg _ (strategyMoment_of_mem_Ac _ _ _ _ _ _ hk)]

/-- Player A's conditional expected utility against `worstCaseStrategyB` equals `worstCaseObj`
evaluated at `strategyMoment`. -/
theorem condUtilityA_worstCaseStrategyB_eq_worstCaseObj {n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] (P : ResourcePartition n) (μ : Measure Ω)
    [IsFiniteMeasure μ] {W : Fin n → Ω → ℝ} (hWm : ∀ k, Measurable (W k))
    (hWi : ∀ k, Integrable (W k) μ) (UA UB : Ω → ℝ) (gA : StrategyA P) (z : P.AB → ℝ) :
    condUtilityA P μ W UA UB gA (worstCaseStrategyB P μ W UA gA z) z =
      worstCaseObj P μ W z (strategyMoment P μ W UA gA z) := by
  have hαm : Measurable (fun ω ↦ worstCaseStrategyB P μ W UA gA z (UB ω)
      (fun j : P.B ↦ W j.1 ω) z) := by
    simp only [worstCaseStrategyB_apply]
    exact measurable_argMaxFin _ (measurable_lambdaWeight P μ hWm UA gA z)
  rw [condUtilityA_eq_worstCase_of_measurable P μ hWi UA UB gA
    (worstCaseStrategyB P μ W UA gA z) z hαm, worstCaseObj_def, linear_part_strategyMoment]
  congr 2; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only
  rw [← P.sum_eq_sum_A_add_sum_Ac (fun k ↦ lambdaWeight P μ W UA gA z k ω *
    (if worstCaseStrategyB P μ W UA gA z (UB ω) (fun j : P.B ↦ W j.1 ω) z = k
     then (1 : ℝ) else 0)), sum_mul_ite_eq, worstCaseStrategyB_apply,
    apply_argMaxFin_eq_sup' (fun k : Fin n ↦ lambdaWeight P μ W UA gA z k ω)]; rfl

/-- `worstCaseStrategyB` minimizes player A's conditional expected utility over all strategies
`gB : StrategyB P`. -/
theorem condUtilityA_worstCaseStrategyB_le {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsFiniteMeasure μ]
    {W : Fin n → Ω → ℝ} {UA UB : Ω → ℝ}
    (hUBm : Measurable UB) (hWm : ∀ k, Measurable (W k)) (hWi : ∀ k, Integrable (W k) μ)
    (gA : StrategyA P) (gB : StrategyB P) (z : P.AB → ℝ) :
    condUtilityA P μ W UA UB gA (worstCaseStrategyB P μ W UA gA z) z ≤
      condUtilityA P μ W UA UB gA gB z := by
  rw [condUtilityA_worstCaseStrategyB_eq_worstCaseObj P μ hWm hWi UA UB gA z,
    condUtilityA_eq_worstCase P μ hUBm hWm hWi gA gB z, worstCaseObj_def,
    linear_part_strategyMoment]
  have hint := integrable_lambdaWeight_mul_ind P μ hWi UA gA z (measurable_actionB hUBm hWm gB z)
  have hle := integral_mono
    ((integrable_finsetSum P.A fun k _ ↦ hint k).add
      (integrable_finsetSum P.Ac fun k _ ↦ hint k))
    (integrable_finset_sup' (measurable_lambdaWeight P μ hWm UA gA z)
      (integrable_lambdaWeight P μ hWi UA gA z))
    fun ω ↦ by
      dsimp only [Pi.add_apply]
      rw [← P.sum_eq_sum_A_add_sum_Ac (fun k ↦ lambdaWeight P μ W UA gA z k ω *
        (if gB (UB ω) (fun j : P.B ↦ W j.1 ω) z = k then (1 : ℝ) else 0)), sum_mul_ite_eq]
      exact Finset.le_sup' (fun j ↦ lambdaWeight P μ W UA gA z j ω) (Finset.mem_univ _)
  dsimp only [Pi.add_apply] at hle; simp_rw [← lambdaWeight_def]; linarith

/-! ### 2. Concavity, Monotonicity, and Lipschitz Bound for `worstCaseObj` -/

private lemma integrable_sup_worstCaseOmega_mul {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsFiniteMeasure μ]
    {W : Fin n → Ω → ℝ} (hWm : ∀ k, Measurable (W k)) (hWi : ∀ k, Integrable (W k) μ)
    (z : P.AB → ℝ) (x : Fin n → ℝ) :
    Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin n ↦ worstCaseOmega P μ W z j ω * x j)) μ :=
  integrable_finset_sup' (fun j ↦ (measurable_worstCaseOmega P μ hWm z j).mul_const (x j))
    (fun j ↦ (integrable_worstCaseOmega P μ hWi z j).mul_const (x j))

/-- The worst-case objective `worstCaseObj` is concave on `ℝ^n`. -/
theorem concaveOn_worstCaseObj {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsFiniteMeasure μ]
    {W : Fin n → Ω → ℝ} (hWm : ∀ k, Measurable (W k)) (hWi : ∀ k, Integrable (W k) μ)
    (z : P.AB → ℝ) :
    ConcaveOn ℝ Set.univ (worstCaseObj P μ W z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [worstCaseObj_def, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hx := integrable_sup_worstCaseOmega_mul P μ hWm hWi z x
  have hy := integrable_sup_worstCaseOmega_mul P μ hWm hWi z y
  have hint := (integral_mono (integrable_sup_worstCaseOmega_mul P μ hWm hWi z (a • x + b • y))
    ((hx.const_mul a).add (hy.const_mul b)) fun ω ↦ Finset.sup'_le _ _ fun j _ ↦ by
      have hxj := Finset.le_sup' (fun i ↦ worstCaseOmega P μ W z i ω * x i) (Finset.mem_univ j)
      have hyj := Finset.le_sup' (fun i ↦ worstCaseOmega P μ W z i ω * y i) (Finset.mem_univ j)
      rw [show worstCaseOmega P μ W z j ω * (a • x + b • y) j = a * (worstCaseOmega P μ W z j ω *
        x j) + b * (worstCaseOmega P μ W z j ω * y j) by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
      exact add_le_add (mul_le_mul_of_nonneg_left hxj ha) (mul_le_mul_of_nonneg_left hyj hb)
    ).trans_eq (by rw [integral_add' (hx.const_mul a) (hy.const_mul b),
      integral_const_mul, integral_const_mul])
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hint
  have hlinA : ∑ j ∈ P.A, (a * x j + b * y j) = a * ∑ j ∈ P.A, x j + b * ∑ j ∈ P.A, y j := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hlinAc : ∑ j ∈ P.Ac, condMeanReward P μ W z j * (a * x j + b * y j) =
      a * ∑ j ∈ P.Ac, condMeanReward P μ W z j * x j +
      b * ∑ j ∈ P.Ac, condMeanReward P μ W z j * y j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private lemma integral_sup_sub_le {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsFiniteMeasure μ]
    {W : Fin n → Ω → ℝ} (hWm : ∀ k, Measurable (W k)) (hWi : ∀ k, Integrable (W k) μ)
    (z : P.AB → ℝ) (u v : Fin n → ℝ) :
    (∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n ↦ worstCaseOmega P μ W z j ω * u j) ∂μ) -
      (∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n ↦ worstCaseOmega P μ W z j ω * v j) ∂μ) ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n ↦ worstCaseOmega P μ W z j ω * (u j - v j)) ∂μ := by
  have hu := integrable_sup_worstCaseOmega_mul P μ hWm hWi z u
  have hv := integrable_sup_worstCaseOmega_mul P μ hWm hWi z v
  rw [← integral_sub hu hv]
  refine integral_mono (hu.sub hv) (integrable_sup_worstCaseOmega_mul P μ hWm hWi z (u - v))
    fun ω ↦ sub_le_iff_le_add.mpr (Finset.sup'_le _ _ fun j _ ↦ ?_)
  have h1 := Finset.le_sup' (fun i ↦ worstCaseOmega P μ W z i ω * (u i - v i)) (Finset.mem_univ j)
  have h2 := Finset.le_sup' (fun i ↦ worstCaseOmega P μ W z i ω * v i) (Finset.mem_univ j)
  linarith [mul_sub (worstCaseOmega P μ W z j ω) (u j) (v j)]

private lemma worstCaseObj_sub_aux {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ)
    (z : P.AB → ℝ) (x y : Fin n → ℝ) :
    (∑ j ∈ P.A, (x j - y j)) + (∑ j ∈ P.Ac, condMeanReward P μ W z j * (x j - y j)) =
      (∑ j ∈ P.A, x j) - (∑ j ∈ P.A, y j) + ((∑ j ∈ P.Ac, condMeanReward P μ W z j * x j) -
        ∑ j ∈ P.Ac, condMeanReward P μ W z j * y j) := by
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- Lower difference bound on `worstCaseObj`. -/
theorem worstCaseObj_sub_ge {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsFiniteMeasure μ]
    {W : Fin n → Ω → ℝ} (hWm : ∀ k, Measurable (W k)) (hWi : ∀ k, Integrable (W k) μ)
    (z : P.AB → ℝ) (x y : Fin n → ℝ) :
    (∑ j ∈ P.A, (x j - y j)) + (∑ j ∈ P.Ac, condMeanReward P μ W z j * (x j - y j)) -
      (1 / 2 : ℝ) * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n ↦ worstCaseOmega P μ W z j ω * (x j - y j)) ∂μ ≤
      worstCaseObj P μ W z x - worstCaseObj P μ W z y := by
  rw [worstCaseObj_def, worstCaseObj_def]
  linarith [worstCaseObj_sub_aux P μ W z x y, integral_sup_sub_le P μ hWm hWi z x y]

/-- Upper difference bound on `worstCaseObj`. -/
theorem worstCaseObj_sub_le {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsFiniteMeasure μ]
    {W : Fin n → Ω → ℝ} (hWm : ∀ k, Measurable (W k)) (hWi : ∀ k, Integrable (W k) μ)
    (z : P.AB → ℝ) (x y : Fin n → ℝ) :
    worstCaseObj P μ W z x - worstCaseObj P μ W z y ≤
      (∑ j ∈ P.A, (x j - y j)) + (∑ j ∈ P.Ac, condMeanReward P μ W z j * (x j - y j)) +
        (1 / 2 : ℝ) * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin n ↦ worstCaseOmega P μ W z j ω * (y j - x j)) ∂μ := by
  rw [worstCaseObj_def, worstCaseObj_def]
  linarith [worstCaseObj_sub_aux P μ W z x y, integral_sup_sub_le P μ hWm hWi z y x]

private lemma integral_sup_worstCaseOmega_mul_le_of_nonneg {n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] (P : ResourcePartition n) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hWm : ∀ k, Measurable (W k)) (hWi : ∀ k, Integrable (W k) μ)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) {v : Fin n → ℝ} (hv : ∀ j, 0 ≤ v j) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin n ↦ worstCaseOmega P μ W z j ω * v j) ∂μ ≤
      (∑ j ∈ P.A, v j) + ∑ j ∈ P.Ac, condMeanReward P μ W z j * v j := by
  have hint := fun j ↦ (integrable_worstCaseOmega P μ hWi z j).mul_const (v j)
  have hle := integral_mono (integrable_sup_worstCaseOmega_mul P μ hWm hWi z v)
    (integrable_finsetSum _ fun j _ ↦ hint j) fun ω ↦ Finset.sup'_le _ _ fun j _ ↦
      Finset.single_le_sum (fun k _ ↦ mul_nonneg (worstCaseOmega_nonneg P μ hW hz k ω) (hv k))
        (Finset.mem_univ j)
  rw [integral_finsetSum _ fun j _ ↦ hint j] at hle
  refine hle.trans_eq ?_
  simp_rw [integral_mul_const, P.sum_eq_sum_A_add_sum_Ac]
  congr 1 <;> refine Finset.sum_congr rfl fun j hj ↦ ?_
  · rw [integral_worstCaseOmega, ite_eq_left_iff.mpr fun h ↦ absurd hj h, one_mul]
  · rw [integral_worstCaseOmega, ite_eq_right_iff.mpr fun h ↦ absurd h (P.mem_Ac_iff.mp hj)]

/-- `worstCaseObj` is entry-wise non-decreasing when rewards and observed values are
nonnegative. -/
theorem worstCaseObj_monotone {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hWm : ∀ k, Measurable (W k)) (hWi : ∀ k, Integrable (W k) μ)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) :
    Monotone (worstCaseObj P μ W z) := by
  intro x y hxy
  have hsub : ∀ j, 0 ≤ y j - x j := fun j ↦ sub_nonneg.mpr (hxy j)
  linarith [worstCaseObj_sub_ge P μ hWm hWi z y x,
    integral_sup_worstCaseOmega_mul_le_of_nonneg P μ hW hWm hWi hz hsub,
    Finset.sum_nonneg (s := P.A) fun j _ ↦ hsub j,
    Finset.sum_nonneg (s := P.Ac) fun j _ ↦
      mul_nonneg (condMeanReward_nonneg P μ hW hz j) (hsub j)]

private lemma worstCaseObj_sub_le_abs {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hWm : ∀ k, Measurable (W k)) (hWi : ∀ k, Integrable (W k) μ)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (x y : Fin n → ℝ) :
    worstCaseObj P μ W z x - worstCaseObj P μ W z y ≤
      (3 / 2 : ℝ) * ∑ j ∈ P.A, |x j - y j| +
        (3 / 2 : ℝ) * ∑ j ∈ P.Ac, condMeanReward P μ W z j * |x j - y j| := by
  have hint_sup := (integral_mono (integrable_sup_worstCaseOmega_mul P μ hWm hWi z (y - x))
    (integrable_sup_worstCaseOmega_mul P μ hWm hWi z (fun j ↦ |x j - y j|)) fun ω ↦
      Finset.sup'_le _ _ fun j _ ↦ le_trans (mul_le_mul_of_nonneg_left
        (by rw [abs_sub_comm]; exact le_abs_self _) (worstCaseOmega_nonneg P μ hW hz j ω))
        (Finset.le_sup' (fun i ↦ worstCaseOmega P μ W z i ω * |x i - y i|)
          (Finset.mem_univ j))).trans
    (integral_sup_worstCaseOmega_mul_le_of_nonneg P μ hW hWm hWi hz
      (fun j ↦ abs_nonneg (x j - y j)))
  simp only [Pi.sub_apply] at hint_sup
  linarith [worstCaseObj_sub_le P μ hWm hWi z x y,
    Finset.sum_le_sum (s := P.A) fun j (_ : j ∈ P.A) ↦ le_abs_self (x j - y j),
    Finset.sum_le_sum (s := P.Ac) fun j (_ : j ∈ P.Ac) ↦
      mul_le_mul_of_nonneg_left (le_abs_self (x j - y j)) (condMeanReward_nonneg P μ hW hz j)]

/-- Weighted `ℓ₁`-Lipschitz bound on `worstCaseObj`. -/
theorem abs_worstCaseObj_sub_le {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hWm : ∀ k, Measurable (W k)) (hWi : ∀ k, Integrable (W k) μ)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (x y : Fin n → ℝ) :
    |worstCaseObj P μ W z x - worstCaseObj P μ W z y| ≤
      (3 / 2 : ℝ) * ∑ j ∈ P.A, |x j - y j| +
        (3 / 2 : ℝ) * ∑ j ∈ P.Ac, condMeanReward P μ W z j * |x j - y j| := by
  rw [abs_le]
  refine ⟨?_, worstCaseObj_sub_le_abs P μ hW hWm hWi hz x y⟩
  have hswap := worstCaseObj_sub_le_abs P μ hW hWm hWi hz y x
  simp_rw [abs_sub_comm] at hswap; linarith

/-! ### 3. Convexity of the Achievable Moment Set and the `a = 0` Simplex Case -/

/-- Piecewise `[0, 1)`-rescaling mixture of two strategies `g₁` and `g₂` for player A with
weight `t ∈ [0, 1]`. -/
noncomputable def mixStrategyA {n : ℕ} {P : ResourcePartition n} (t : ℝ)
    (g₁ g₂ : StrategyA P) : StrategyA P where
  toFun u x z :=
    if t ≤ 0 then g₂ u x z else if 1 ≤ t then g₁ u x z
    else if u < t then g₁ (u / t) x z else g₂ ((u - t) / (1 - t)) x z
  measurable_toFun := by
    by_cases ht0 : t ≤ 0
    · simp only [ht0, ↓reduceIte]; exact g₂.measurable_toFun
    · by_cases ht1 : 1 ≤ t
      · simp only [ht0, ↓reduceIte, ht1]; exact g₁.measurable_toFun
      · simp only [ht0, ↓reduceIte, ht1]
        exact Measurable.ite (measurableSet_lt measurable_fst measurable_const)
          (g₁.measurable_toFun.comp ((measurable_fst.div_const t).prodMk measurable_snd))
          (g₂.measurable_toFun.comp
            (((measurable_fst.sub_const t).div_const (1 - t)).prodMk measurable_snd))

@[simp] theorem mixStrategyA_zero {n : ℕ} {P : ResourcePartition n} (g₁ g₂ : StrategyA P) :
    mixStrategyA 0 g₁ g₂ = g₂ := by ext u x z; simp [mixStrategyA]

@[simp] theorem mixStrategyA_one {n : ℕ} {P : ResourcePartition n} (g₁ g₂ : StrategyA P) :
    mixStrategyA 1 g₁ g₂ = g₁ := by
  ext u x z; simp only [mixStrategyA]; split_ifs <;> first | rfl | norm_num at *

theorem mixStrategyA_apply_of_lt {n : ℕ} {P : ResourcePartition n} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (g₁ g₂ : StrategyA P) {u : ℝ} (hu : u < t)
    (x : P.A → ℝ) (z : P.AB → ℝ) : mixStrategyA t g₁ g₂ u x z = g₁ (u / t) x z := by
  simp [mixStrategyA, not_le_of_gt ht0, not_le_of_gt ht1, hu]

theorem mixStrategyA_apply_of_le {n : ℕ} {P : ResourcePartition n} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (g₁ g₂ : StrategyA P) {u : ℝ} (hu : t ≤ u)
    (x : P.A → ℝ) (z : P.AB → ℝ) :
    mixStrategyA t g₁ g₂ u x z = g₂ ((u - t) / (1 - t)) x z := by
  simp [mixStrategyA, not_le_of_gt ht0, not_le_of_gt ht1, not_lt_of_ge hu]

private lemma integrable_strategyA_prod {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} (hW_meas : ∀ k, Measurable (W k))
    {φ : (Fin n → ℝ) → ℝ} (hφm : Measurable φ)
    (hφi : Integrable (fun ω ↦ φ (fun j : Fin n ↦ W j ω)) μ)
    (gA : StrategyA P) (z : P.AB → ℝ) (k : Fin n) :
    Integrable (fun uw : ℝ × (Fin n → ℝ) ↦
      φ uw.2 * (if gA uw.1 (fun j : P.A ↦ uw.2 j.1) z = k then (1 : ℝ) else 0))
      ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (μ.map fun ω j ↦ W j ω)) := by
  have hXm : Measurable (fun ω (j : Fin n) ↦ W j ω) := Measurable.of_eval hW_meas
  have hA : Measurable (fun uw : ℝ × (Fin n → ℝ) ↦ fun j : P.A ↦ uw.2 j.1) :=
    Measurable.of_eval fun j : P.A ↦ (measurable_pi_apply j.1).comp measurable_snd
  have hg := gA.measurable_toFun.comp (measurable_fst.prodMk
    (hA.prodMk (measurable_const : Measurable fun _ : ℝ × (Fin n → ℝ) ↦ z)))
  have hHm : Measurable (fun uw : ℝ × (Fin n → ℝ) ↦
      φ uw.2 * (if gA uw.1 (fun j : P.A ↦ uw.2 j.1) z = k then (1 : ℝ) else 0)) :=
    (hφm.comp measurable_snd).mul
      (Measurable.ite (hg (measurableSet_singleton k)) measurable_const measurable_const)
  have hφ_map : Integrable φ (μ.map fun ω j ↦ W j ω) :=
    (integrable_map_measure hφm.aestronglyMeasurable hXm.aemeasurable).2 hφi
  exact (hφ_map.comp_snd (volume.restrict (Set.Ico (0 : ℝ) 1))).mono
    hHm.aestronglyMeasurable (ae_of_all _ fun uw ↦ by
      by_cases h : gA uw.1 (fun j : P.A ↦ uw.2 j.1) z = k <;> simp [h])

private lemma integral_strategyA_comp_eq_setIntegral {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} {UA : Ω → ℝ}
    (hUA_unif : IsUniformUnit μ UA) (hIndep : IndepFun UA (fun ω (j : Fin n) ↦ W j ω) μ)
    (hUA_meas : Measurable UA) (hW_meas : ∀ k, Measurable (W k))
    {φ : (Fin n → ℝ) → ℝ} (hφm : Measurable φ)
    (hφi : Integrable (fun ω ↦ φ (fun j : Fin n ↦ W j ω)) μ)
    (gA : StrategyA P) (z : P.AB → ℝ) (k : Fin n) :
    ∫ ω, φ (fun j : Fin n ↦ W j ω) *
        (if gA (UA ω) (fun j : P.A ↦ W j.1 ω) z = k then (1 : ℝ) else 0) ∂μ =
      ∫ u in Set.Ico (0 : ℝ) 1, ∫ w, φ w *
        (if gA u (fun j : P.A ↦ w j.1) z = k then (1 : ℝ) else 0) ∂(μ.map fun ω j ↦ W j ω) := by
  have hXm : Measurable (fun ω (j : Fin n) ↦ W j ω) := Measurable.of_eval hW_meas
  have hH := integrable_strategyA_prod P μ hW_meas hφm hφi gA z k
  have hprod : μ.map (fun ω ↦ (UA ω, fun j : Fin n ↦ W j ω)) =
      (volume.restrict (Set.Ico (0 : ℝ) 1)).prod (μ.map fun ω j ↦ W j ω) := by
    rw [hIndep.map_prod_eq_prod_map_map hUA_meas.aemeasurable hXm.aemeasurable,
      isUniformUnit_iff.mp hUA_unif]
  have hmap := (integral_map (μ := μ) (hUA_meas.prodMk hXm).aemeasurable
    (hH.aestronglyMeasurable.mono_measure (hprod ▸ le_rfl))).symm
  rw [show (∫ ω, φ (fun j : Fin n ↦ W j ω) *
      (if gA (UA ω) (fun j : P.A ↦ W j.1 ω) z = k then (1 : ℝ) else 0) ∂μ) =
      ∫ uw, φ uw.2 * (if gA uw.1 (fun j : P.A ↦ uw.2 j.1) z = k then (1 : ℝ) else 0)
        ∂(μ.map (fun ω ↦ (UA ω, fun j : Fin n ↦ W j ω))) from hmap, hprod]
  exact integral_prod _ hH

private lemma integral_mixStrategyA_comp {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} {UA : Ω → ℝ}
    (hUA_unif : IsUniformUnit μ UA) (hIndep : IndepFun UA (fun ω (j : Fin n) ↦ W j ω) μ)
    (hUA_meas : Measurable UA) (hW_meas : ∀ k, Measurable (W k))
    {φ : (Fin n → ℝ) → ℝ} (hφm : Measurable φ)
    (hφi : Integrable (fun ω ↦ φ (fun j : Fin n ↦ W j ω)) μ)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (g₁ g₂ : StrategyA P) (z : P.AB → ℝ) (k : Fin n) :
    ∫ ω, φ (fun j : Fin n ↦ W j ω) *
        (if mixStrategyA t g₁ g₂ (UA ω) (fun j : P.A ↦ W j.1 ω) z = k then (1 : ℝ) else 0) ∂μ =
      t * (∫ ω, φ (fun j : Fin n ↦ W j ω) *
          (if g₁ (UA ω) (fun j : P.A ↦ W j.1 ω) z = k then (1 : ℝ) else 0) ∂μ) +
        (1 - t) * (∫ ω, φ (fun j : Fin n ↦ W j ω) *
          (if g₂ (UA ω) (fun j : P.A ↦ W j.1 ω) z = k then (1 : ℝ) else 0) ∂μ) := by
  let Φ : StrategyA P → ℝ → ℝ := fun g u ↦
    ∫ w, φ w * (if g u (fun j : P.A ↦ w j.1) z = k then (1 : ℝ) else 0)
      ∂(μ.map fun ω j ↦ W j ω)
  rw [integral_strategyA_comp_eq_setIntegral P μ hUA_unif hIndep hUA_meas hW_meas hφm hφi
      (mixStrategyA t g₁ g₂) z k,
    integral_strategyA_comp_eq_setIntegral P μ hUA_unif hIndep hUA_meas hW_meas hφm hφi g₁ z k,
    integral_strategyA_comp_eq_setIntegral P μ hUA_unif hIndep hUA_meas hW_meas hφm hφi g₂ z k]
  have hint_mix : IntegrableOn (Φ (mixStrategyA t g₁ g₂)) (Set.Ico (0 : ℝ) 1) volume :=
    (integrable_strategyA_prod P μ hW_meas hφm hφi (mixStrategyA t g₁ g₂) z k).integral_prod_left
  have hsplit : ∫ u in Set.Ico (0 : ℝ) 1, Φ (mixStrategyA t g₁ g₂) u =
      (∫ u in Set.Ico (0 : ℝ) t, Φ (mixStrategyA t g₁ g₂) u) +
        ∫ u in Set.Ico t 1, Φ (mixStrategyA t g₁ g₂) u := by
    rw [← Set.Ico_union_Ico_eq_Ico ht0.le ht1.le, setIntegral_union Set.Ico_disjoint_Ico_same
      measurableSet_Ico (hint_mix.mono_set (Set.Ico_subset_Ico_right ht1.le))
      (hint_mix.mono_set (Set.Ico_subset_Ico_left ht0.le))]
  have hleft : ∫ u in Set.Ico (0 : ℝ) t, Φ (mixStrategyA t g₁ g₂) u =
      t * ∫ u in Set.Ico (0 : ℝ) 1, Φ g₁ u := by
    have hcongr : ∫ u in Set.Ico (0 : ℝ) t, Φ (mixStrategyA t g₁ g₂) u =
        ∫ u in Set.Ico (0 : ℝ) t, Φ g₁ (u / t) :=
      setIntegral_congr_fun measurableSet_Ico fun u hu ↦ by
        simp only [Φ]; simp_rw [mixStrategyA_apply_of_lt ht0 ht1 g₁ g₂ hu.2]
    rw [hcongr, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht0.le,
      intervalIntegral.integral_comp_div (Φ g₁) ht0.ne', zero_div, div_self ht0.ne',
      smul_eq_mul, intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc]
  have hright : ∫ u in Set.Ico t 1, Φ (mixStrategyA t g₁ g₂) u =
      (1 - t) * ∫ u in Set.Ico (0 : ℝ) 1, Φ g₂ u := by
    have hcongr : ∫ u in Set.Ico t 1, Φ (mixStrategyA t g₁ g₂) u =
        ∫ u in Set.Ico t 1, Φ g₂ ((u - t) / (1 - t)) :=
      setIntegral_congr_fun measurableSet_Ico fun u hu ↦ by
        simp only [Φ]; simp_rw [mixStrategyA_apply_of_le ht0 ht1 g₁ g₂ hu.1]
    have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
    rw [hcongr, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht1.le,
      intervalIntegral.integral_comp_sub_right (fun u ↦ Φ g₂ (u / (1 - t))) t, sub_self,
      intervalIntegral.integral_comp_div (Φ g₂) h1t, zero_div, div_self h1t, smul_eq_mul,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc]
  rw [hsplit, hleft, hright]

/-- Mixing two player A strategies via `mixStrategyA` produces the exact convex combination of
their conditional choice probabilities. -/
theorem probA_mixStrategyA {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} {UA : Ω → ℝ}
    (hUA_unif : IsUniformUnit μ UA) (hIndep : IndepFun UA (fun ω (j : Fin n) ↦ W j ω) μ)
    (hUA_meas : Measurable UA) (hW_meas : ∀ k, Measurable (W k))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (g₁ g₂ : StrategyA P) (z : P.AB → ℝ) (k : Fin n) :
    probA P μ W UA (mixStrategyA t g₁ g₂) z k =
      t * probA P μ W UA g₁ z k + (1 - t) * probA P μ W UA g₂ z k := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0_pos; · simp
  rcases eq_or_lt_of_le ht1 with rfl | ht1_lt; · simp
  simp only [probA_def]
  simpa only [one_mul] using integral_mixStrategyA_comp P μ hUA_unif hIndep hUA_meas hW_meas
    (φ := fun _ ↦ (1 : ℝ)) measurable_const (integrable_const _) ht0_pos ht1_lt g₁ g₂ z k

/-- Mixing two player A strategies via `mixStrategyA` produces the exact convex combination of
their conditional reward-weighted choice masses. -/
theorem rewardMassA_mixStrategyA {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} {UA : Ω → ℝ}
    (hUA_unif : IsUniformUnit μ UA) (hIndep : IndepFun UA (fun ω (j : Fin n) ↦ W j ω) μ)
    (hUA_meas : Measurable UA) (hW_meas : ∀ k, Measurable (W k))
    (hW_int : ∀ k, Integrable (W k) μ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (g₁ g₂ : StrategyA P) (z : P.AB → ℝ) (k : Fin n) :
    rewardMassA P μ W UA (mixStrategyA t g₁ g₂) z k =
      t * rewardMassA P μ W UA g₁ z k + (1 - t) * rewardMassA P μ W UA g₂ z k := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0_pos; · simp
  rcases eq_or_lt_of_le ht1 with rfl | ht1_lt; · simp
  simp only [rewardMassA_def]
  exact integral_mixStrategyA_comp P μ hUA_unif hIndep hUA_meas hW_meas
    (φ := fun w ↦ w k) (measurable_pi_apply k) (hW_int k) ht0_pos ht1_lt g₁ g₂ z k

/-- The achievable moment set `achievableSet P μ W UA z` is convex. -/
theorem convex_achievableSet {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} {UA : Ω → ℝ}
    (hUA_unif : IsUniformUnit μ UA) (hIndep : IndepFun UA (fun ω (j : Fin n) ↦ W j ω) μ)
    (hUA_meas : Measurable UA) (hW_meas : ∀ k, Measurable (W k))
    (hW_int : ∀ k, Integrable (W k) μ) (z : P.AB → ℝ) :
    Convex ℝ (achievableSet P μ W UA z) := by
  rintro ⟨q₁, p₁⟩ h₁ ⟨q₂, p₂⟩ h₂ a b ha hb hab
  rw [mem_achievableSet_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨g₁, hp₁, hq₁⟩; rcases h₂ with ⟨g₂, hp₂, hq₂⟩
  have hb_eq : b = 1 - a := by linarith
  have ha1 : a ≤ 1 := by linarith
  refine ⟨mixStrategyA a g₁ g₂, fun k ↦ ?_, fun k ↦ ?_⟩
  · simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [probA_mixStrategyA P μ hUA_unif hIndep hUA_meas hW_meas ha ha1 g₁ g₂ z k,
      ← hp₁ k, ← hp₂ k, hb_eq]
  · simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [rewardMassA_mixStrategyA P μ hUA_unif hIndep hUA_meas hW_meas hW_int ha ha1 g₁ g₂ z k.1,
      ← hq₁ k, ← hq₂ k, hb_eq]

private noncomputable def cumLeft {n : ℕ} (p : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ j ∈ Finset.Iio k, p j

private noncomputable def cumRight {n : ℕ} (p : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ j ∈ Finset.Iic k, p j

private lemma cumLeft_add_eq_cumRight {n : ℕ} (p : Fin n → ℝ) (k : Fin n) :
    cumLeft p k + p k = cumRight p k := by
  rw [cumRight, show Finset.Iic k = insert k (Finset.Iio k) from by ext; simp [le_iff_eq_or_lt],
    Finset.sum_insert Finset.notMem_Iio_self, add_comm, cumLeft]

private def clampFin {n : ℕ} [NeZero n] (m : ℕ) : Fin n :=
  ⟨min m (n - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos n) Nat.one_pos)⟩

private noncomputable def simplexIntervalChoice {n : ℕ} [NeZero n] (p : Fin n → ℝ) (u : ℝ) :
    Fin n :=
  clampFin (∑ j : Fin n, if cumRight p j ≤ u then (1 : ℕ) else 0)

private lemma measurable_simplexIntervalChoice {n : ℕ} [NeZero n] (p : Fin n → ℝ) :
    Measurable (simplexIntervalChoice p) :=
  (measurable_from_top : Measurable (clampFin (n := n))).comp
    (Finset.measurable_sum Finset.univ fun _ _ ↦
      Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
        measurable_const)

private lemma simplexIntervalChoice_eq_iff_of_mem_Ico {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : IsProbDist p) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) (k : Fin n) :
    simplexIntervalChoice p u = k ↔ u ∈ Set.Ico (cumLeft p k) (cumRight p k) := by
  have hIco : ∀ j : Fin n, u ∈ Set.Ico (cumLeft p j) (cumRight p j) →
      simplexIntervalChoice p u = j := fun j hj ↦ by
    have heq : ∀ i : Fin n, (if cumRight p i ≤ u then (1 : ℕ) else 0) =
        if i ∈ Finset.Iio j then 1 else 0 := fun i ↦ by
      by_cases hij : i < j
      · have hle : cumRight p i ≤ cumLeft p j := Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ hi ↦ Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hi) hij))
          fun _ _ _ ↦ hp.nonneg _
        simp [hle.trans hj.1, hij]
      · have hle : cumRight p j ≤ cumRight p i := Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ hi ↦ Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hi) (le_of_not_gt hij)))
          fun _ _ _ ↦ hp.nonneg _
        simp [not_le_of_gt (lt_of_lt_of_le hj.2 hle), hij]
    have hsum : ∑ i : Fin n, (if cumRight p i ≤ u then (1 : ℕ) else 0) = j.1 := by
      rw [Finset.sum_congr rfl fun i _ ↦ heq i, Finset.sum_boole,
        show Finset.univ.filter (· ∈ Finset.Iio j) = Finset.Iio j from by ext i; simp,
        Nat.cast_id, Fin.card_Iio]
    ext; simp only [simplexIntervalChoice, clampFin, hsum]
    exact Nat.min_eq_left (Nat.le_sub_one_of_lt j.isLt)
  refine ⟨fun hchoice ↦ ?_, hIco k⟩
  let S := Finset.univ.filter fun i : Fin n ↦ u < cumRight p i
  have hS : S.Nonempty := ⟨⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [cumRight, show Finset.Iic (⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ : Fin n) =
        Finset.univ from by ext i; simp [Fin.le_def]; omega, hp.sum_eq_one]; exact hu.2⟩⟩
  let j := S.min' hS
  have hj : u ∈ Set.Ico (cumLeft p j) (cumRight p j) := by
    refine ⟨?_, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2⟩
    by_cases hj0 : j.1 = 0
    · rw [show j = 0 from Fin.ext hj0, cumLeft,
        show Finset.Iio (0 : Fin n) = ∅ from by ext i; simp, Finset.sum_empty]
      exact hu.1
    · rw [cumLeft, show Finset.Iio j = Finset.Iic ⟨j.1 - 1, by omega⟩ from by
        ext i; simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def]; omega]
      change cumRight p ⟨j.1 - 1, _⟩ ≤ u
      by_contra! hlt
      exact absurd (Finset.min'_le S ⟨j.1 - 1, by omega⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
        (not_le_of_gt (by simp only [Fin.lt_def]; omega))
  rw [← hchoice, hIco j hj]; exact hj

/-- Purely randomized strategy for player A partitioning `[0, 1)` into consecutive subintervals
of lengths `p 0, ..., p (n - 1)`. -/
noncomputable def simplexStrategyA {n : ℕ} [NeZero n] (P : ResourcePartition n)
    (p : Fin n → ℝ) : StrategyA P where
  toFun u _ _ := simplexIntervalChoice p u
  measurable_toFun := (measurable_simplexIntervalChoice p).comp measurable_fst

private lemma probA_simplexStrategyA {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) {UA : Ω → ℝ}
    (hUA_unif : IsUniformUnit μ UA) (hUA_meas : Measurable UA)
    {p : Fin n → ℝ} (hp : IsProbDist p) (z : P.AB → ℝ) (k : Fin n) :
    probA P μ W UA (simplexStrategyA P p) z k = p k := by
  have hm : Measurable (fun u : ℝ ↦ if simplexIntervalChoice p u = k then (1 : ℝ) else 0) :=
    Measurable.ite ((measurable_simplexIntervalChoice p) (measurableSet_singleton k))
      measurable_const measurable_const
  rw [probA_def]
  change ∫ ω, (fun u : ℝ ↦ if simplexIntervalChoice p u = k then (1 : ℝ) else 0) (UA ω) ∂μ = p k
  rw [← integral_map hUA_meas.aemeasurable hm.aestronglyMeasurable, isUniformUnit_iff.mp hUA_unif,
    setIntegral_congr_fun measurableSet_Ico (g := (Set.Ico (cumLeft p k) (cumRight p k)).indicator
      fun _ ↦ (1 : ℝ)) fun u hu ↦ by
      simp [Set.indicator_apply, simplexIntervalChoice_eq_iff_of_mem_Ico hp hu k]]
  have hR1 : cumRight p k ≤ 1 := hp.sum_eq_one ▸ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun _ _ _ ↦ hp.nonneg _
  rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_self_of_subset_right
    (Set.Ico_subset_Ico (show 0 ≤ cumLeft p k from Finset.sum_nonneg fun _ _ ↦ hp.nonneg _) hR1),
    setIntegral_const, Measure.real_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr
      (by rw [← cumLeft_add_eq_cumRight]; linarith [hp.nonneg k])),
    smul_eq_mul, mul_one, ← cumLeft_add_eq_cumRight, add_sub_cancel_left]

/-- The second projection of `achievableSet` equals the probability simplex `probSimplexSet n`. -/
theorem snd_image_achievableSet_eq_probSimplexSet {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} {UA : Ω → ℝ}
    (hUA_unif : IsUniformUnit μ UA) (hUA_meas : Measurable UA)
    (hW_meas : ∀ k, Measurable (W k)) (z : P.AB → ℝ) :
    Prod.snd '' achievableSet P μ W UA z = probSimplexSet n := by
  ext p; simp only [Set.mem_image, mem_achievableSet_iff, mem_probSimplexSet_iff]
  constructor
  · rintro ⟨⟨q, p'⟩, ⟨gA, hp', _⟩, hp_eq⟩
    dsimp only at hp' hp_eq; subst hp_eq
    refine isProbDist_iff.mpr ⟨fun k ↦ ?_, ?_⟩
    · rw [hp' k, probA_def]; exact integral_nonneg fun _ ↦ by split_ifs <;> norm_num
    · have hαm := gA.measurable_toFun.comp (hUA_meas.prodMk
        ((Measurable.of_eval fun j : P.A ↦ hW_meas j.1).prodMk
          (measurable_const : Measurable fun _ : Ω ↦ z)))
      have hint : ∀ k : Fin n, Integrable
          (fun ω ↦ if gA (UA ω) (fun j : P.A ↦ W j.1 ω) z = k then (1 : ℝ) else 0) μ := fun k ↦
        (integrable_const (1 : ℝ)).mono' (Measurable.ite (hαm (measurableSet_singleton k))
          measurable_const measurable_const).aestronglyMeasurable
          (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
      have hpt : ∀ ω, ∑ k : Fin n,
          (if gA (UA ω) (fun j : P.A ↦ W j.1 ω) z = k then (1 : ℝ) else 0) = (1 : ℝ) := fun ω ↦ by
        simpa only [one_mul] using
          sum_mul_ite_eq (fun _ ↦ (1 : ℝ)) (gA (UA ω) (fun j : P.A ↦ W j.1 ω) z)
      rw [Finset.sum_congr rfl fun k _ ↦ by rw [hp' k, probA_def],
        ← integral_finsetSum _ fun k _ ↦ hint k]
      simp [hpt]
  · intro hp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd hp.nonempty (not_nonempty_iff.mpr inferInstance)
    · exact ⟨(_, p), ⟨@simplexStrategyA n ⟨hn.ne'⟩ P p, fun k ↦
        (@probA_simplexStrategyA n ⟨hn.ne'⟩ Ω _ P μ W UA hUA_unif hUA_meas p hp z k).symm,
        fun _ ↦ rfl⟩, rfl⟩

/-- When player A observes no private resources (`P.A = ∅`), the achievable moment set equals
`Set.univ ×ˢ probSimplexSet n`. -/
theorem achievableSet_eq_univ_prod_probSimplexSet_of_A_eq_empty {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} {UA : Ω → ℝ} (hA : P.A = ∅)
    (hUA_unif : IsUniformUnit μ UA) (hUA_meas : Measurable UA)
    (hW_meas : ∀ k, Measurable (W k)) (z : P.AB → ℝ) :
    achievableSet P μ W UA z = Set.univ ×ˢ probSimplexSet n := by
  ext ⟨q, p⟩
  have hsnd := snd_image_achievableSet_eq_probSimplexSet P μ hUA_unif hUA_meas hW_meas z
  simp only [Set.mem_prod, Set.mem_univ, true_and]
  refine ⟨fun hqp ↦ hsnd ▸ ⟨(q, p), hqp, rfl⟩, fun hp ↦ ?_⟩
  rw [← hsnd] at hp; rcases hp with ⟨⟨q', p'⟩, hqp', hp'⟩
  dsimp only at hp'; subst hp'; rcases (mem_achievableSet_iff ..).mp hqp' with ⟨gA, hg_p, _⟩
  rw [mem_achievableSet_iff]
  exact ⟨gA, hg_p, fun k ↦ False.elim (Finset.notMem_empty k.1 (hA ▸ k.2))⟩

end Papers.arxiv_2306_08791
