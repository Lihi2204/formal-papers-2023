module

public import PaperLib.Statistics.Nonparametric.BracketedMLE
public import Papers.arxiv_2305_14816.Defs
public import Papers.arxiv_2305_14816.KnownTransition

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Action-Based Comparison Offline Preference-Based RL (`action.tex`, `proof_action.tex`)

Soft/hard margin predicates, finite-horizon performance-difference and concentrability bounds,
stagewise sample-law identification, repaired action-based MLE bracketing deviations (`lem:action`),
repaired `FREEHAND-action` suboptimality guarantees (`thm_action_repaired`,
`thm_action_hard_margin`, `thm_action_of_le_half`), and a joint `H = 2` non-vacuity witness for
`arXiv:2305.14816v2` (*Provable Offline Preference-Based Reinforcement Learning*, `CC0-1.0`).

Corresponds to `action.tex` and `proof_action.tex`.
All literal Case 1 disproofs (`lem_action_literal_false` at `H = 1, N = 1, δ = 1`, plus the four
`thm:action` discrepancies on `rMax`, `(2 / β) ^ ((β - 2) / (β + 2))`, `hUniq`, and the
`[-2 * bMax, 2 * bMax]` interval) are formalized in `ActionBasedDisproofs.lean`. Repaired theorems
use standard Lean axioms only.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2305_14816

universe u v

/-! ### 1. Soft/Hard Margin, Performance Difference, and Concentrability -/

section MarginAndConcentrability

/-- Soft-margin condition for `QStar` with scale `α₀` and exponent `β`: for each stage `h`,
action `a`, and `α > 0`, the `πStar`-state-visitation probability of encountering
`0 < |QStar h s (πStar h s) - QStar h s a| < α` is at most `(α / α₀) ^ β`. -/
def HasSoftMargin {S : Type u} {A : Type v} [Fintype S] (H : ℕ) (PStar : FhTransition S A)
    (πStar : FhDetMarkovPolicy S A) (QStar : ℕ → S → A → ℝ) (α₀ β : ℝ) : Prop :=
  ∀ (h : Fin H) (a : A) {α : ℝ}, 0 < α →
    ∑ s : S, (fhStateVisitationPMF H PStar πStar.toHistoryPolicy h s).toReal *
      (if 0 < |QStar h.1 s (πStar h.1 s) - QStar h.1 s a| ∧
          |QStar h.1 s (πStar h.1 s) - QStar h.1 s a| < α then 1 else 0) ≤
      (α / α₀) ^ β

/-- Definitional unfolding of `HasSoftMargin`. -/
lemma hasSoftMargin_def {S : Type u} {A : Type v} [Fintype S] (H : ℕ)
    (PStar : FhTransition S A) (πStar : FhDetMarkovPolicy S A) (QStar : ℕ → S → A → ℝ)
    (α₀ β : ℝ) :
    HasSoftMargin H PStar πStar QStar α₀ β =
      ∀ (h : Fin H) (a : A) {α : ℝ}, 0 < α →
        ∑ s : S, (fhStateVisitationPMF H PStar πStar.toHistoryPolicy h s).toReal *
          (if 0 < |QStar h.1 s (πStar h.1 s) - QStar h.1 s a| ∧
              |QStar h.1 s (πStar h.1 s) - QStar h.1 s a| < α then 1 else 0) ≤
          (α / α₀) ^ β := by rw [HasSoftMargin]

/-- Characterization of `HasSoftMargin`. -/
@[simp] lemma hasSoftMargin_iff {S : Type u} {A : Type v} [Fintype S] (H : ℕ)
    (PStar : FhTransition S A) (πStar : FhDetMarkovPolicy S A) (QStar : ℕ → S → A → ℝ)
    (α₀ β : ℝ) :
    HasSoftMargin H PStar πStar QStar α₀ β ↔
      ∀ (h : Fin H) (a : A) {α : ℝ}, 0 < α →
        ∑ s : S, (fhStateVisitationPMF H PStar πStar.toHistoryPolicy h s).toReal *
          (if 0 < |QStar h.1 s (πStar h.1 s) - QStar h.1 s a| ∧
              |QStar h.1 s (πStar h.1 s) - QStar h.1 s a| < α then 1 else 0) ≤
          (α / α₀) ^ β := Iff.rfl

/-- Hard-margin (uniform gap `α₀`) condition on states reachable by `πStar`. -/
def HasHardMargin {S : Type u} {A : Type v} (H : ℕ) (PStar : FhTransition S A)
    (πStar : FhDetMarkovPolicy S A) (QStar : ℕ → S → A → ℝ) (α₀ : ℝ) : Prop :=
  ∀ (h : Fin H) (s : S) (a : A),
    0 < (fhStateVisitationPMF H PStar πStar.toHistoryPolicy h s).toReal →
    0 < |QStar h.1 s (πStar h.1 s) - QStar h.1 s a| →
    α₀ ≤ |QStar h.1 s (πStar h.1 s) - QStar h.1 s a|

/-- Definitional unfolding of `HasHardMargin`. -/
lemma hasHardMargin_def {S : Type u} {A : Type v} (H : ℕ) (PStar : FhTransition S A)
    (πStar : FhDetMarkovPolicy S A) (QStar : ℕ → S → A → ℝ) (α₀ : ℝ) :
    HasHardMargin H PStar πStar QStar α₀ =
      ∀ (h : Fin H) (s : S) (a : A),
        0 < (fhStateVisitationPMF H PStar πStar.toHistoryPolicy h s).toReal →
        0 < |QStar h.1 s (πStar h.1 s) - QStar h.1 s a| →
        α₀ ≤ |QStar h.1 s (πStar h.1 s) - QStar h.1 s a| := by rw [HasHardMargin]

/-- Characterization of `HasHardMargin`. -/
@[simp] lemma hasHardMargin_iff {S : Type u} {A : Type v} (H : ℕ) (PStar : FhTransition S A)
    (πStar : FhDetMarkovPolicy S A) (QStar : ℕ → S → A → ℝ) (α₀ : ℝ) :
    HasHardMargin H PStar πStar QStar α₀ ↔
      ∀ (h : Fin H) (s : S) (a : A),
        0 < (fhStateVisitationPMF H PStar πStar.toHistoryPolicy h s).toReal →
        0 < |QStar h.1 s (πStar h.1 s) - QStar h.1 s a| →
        α₀ ≤ |QStar h.1 s (πStar h.1 s) - QStar h.1 s a| := Iff.rfl

/-- A hard margin `α₀ > 0` implies the soft-margin condition for every exponent `β > 0`. -/
theorem hasSoftMargin_of_hasHardMargin {S : Type u} {A : Type v} [Fintype S] (H : ℕ)
    (PStar : FhTransition S A) (πStar : FhDetMarkovPolicy S A) (QStar : ℕ → S → A → ℝ)
    {α₀ β : ℝ} (hα₀ : 0 < α₀) (hβ : 0 < β) (hHard : HasHardMargin H PStar πStar QStar α₀) :
    HasSoftMargin H PStar πStar QStar α₀ β := by
  rw [hasSoftMargin_iff]; intro h a α hα; by_cases hle : α ≤ α₀
  · have hz : ∑ s : S, (fhStateVisitationPMF H PStar πStar.toHistoryPolicy h s).toReal *
        (if 0 < |QStar h.1 s (πStar h.1 s) - QStar h.1 s a| ∧
            |QStar h.1 s (πStar h.1 s) - QStar h.1 s a| < α then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ if h0 :
          (fhStateVisitationPMF H PStar πStar.toHistoryPolicy h s).toReal = 0 then by simp [h0]
        else by
          have hvp := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
          split_ifs with hg
          · exact absurd (hHard h s a hvp hg.1) (not_le.mpr (hg.2.trans_le hle))
          · ring
    exact hz.symm ▸ Real.rpow_nonneg (div_nonneg hα.le hα₀.le) β
  · exact (Finset.sum_le_sum fun s _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
      (by split_ifs <;> norm_num)).trans ((PMF.sum_toReal_eq_one _).le.trans
      (Real.one_le_rpow ((one_le_div hα₀).mpr (not_le.mp hle).le) hβ.le))

/-- **Performance difference lemma (`proof_action.tex`, `lem:performance2`)** for
deterministic Markov policies. -/
theorem lem_performance2 {S : Type u} {A : Type v} [Fintype S] [Fintype A] (H : ℕ)
    (PStar : FhTransition S A) (r : ℕ → S → A → ℝ) (π π' : FhDetMarkovPolicy S A) :
    fhTrajValue H (fhAdditiveReward H r) PStar π.toHistoryPolicy -
        fhTrajValue H (fhAdditiveReward H r) PStar π'.toHistoryPolicy =
      ∑ h : Fin H, ∑ s : S, (fhStateVisitationPMF H PStar π'.toHistoryPolicy h s).toReal *
        (fhMarkovQ H PStar r π.toMarkovPolicy h.1 s (π h.1 s) -
          fhMarkovQ H PStar r π.toMarkovPolicy h.1 s (π' h.1 s)) :=
  fhTrajValue_additive_sub_det_det_eq H PStar r π π'

private lemma toReal_mul_le_of_div_le {p q C : ℝ≥0∞} (hq : q ≠ ⊤) (hC : C ≠ ⊤) (hle : p / q ≤ C) :
    p.toReal ≤ C.toReal * q.toReal := by
  have hpq : p ≤ C * q := if h0 : q = 0 then if hp0 : p = 0 then by simp [hp0] else
    absurd (top_le_iff.mp (by rwa [h0, ENNReal.div_zero hp0] at hle)) hC
    else (ENNReal.div_le_iff h0 hq).mp hle
  simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono (ENNReal.mul_ne_top hC hq) hpq

/-- Density-ratio upper bound on `actionConc` (`action.tex`, lines 85–89). -/
theorem actionConc_le_densityRatio {S : Type u} {A : Type v} [Fintype S] [Fintype A] (H : ℕ)
    (PStar : FhTransition S A) (πStar : FhDetMarkovPolicy S A) (AStar : ℕ → S → A → ℝ)
    (𝒢Ah : Fin H → Set (S → A → ℝ)) (μ : Fin H → PMF S) (μ₀ μ₁ : Fin H → S → PMF A) :
    actionConc H PStar πStar AStar 𝒢Ah μ μ₀ μ₁ ≤
      (⨆ (h : Fin H) (s : S), fhStateVisitationPMF H PStar πStar.toHistoryPolicy h s / μ h s) *
        (⨆ (h : Fin H) (s : S) (a₀ : A), πStar.toMarkovPolicy h.1 s a₀ / μ₀ h s a₀) *
        ((1 / (Fintype.card A : ℝ≥0∞)) * ⨆ (h : Fin H) (s : S) (a₁ : A), 1 / μ₁ h s a₁) := by
  classical
  rw [actionConc_def]
  set Cs := ⨆ (h : Fin H) (s : S), fhStateVisitationPMF H PStar πStar.toHistoryPolicy h s / μ h s
  set C0 := ⨆ (h : Fin H) (s : S) (a₀ : A), πStar.toMarkovPolicy h.1 s a₀ / μ₀ h s a₀
  set U := ⨆ (h : Fin H) (s : S) (a₁ : A), 1 / μ₁ h s a₁
  set C1 := (1 / (Fintype.card A : ℝ≥0∞)) * U
  refine iSup₂_le fun h Ah ↦ ?_
  by_cases hS : IsEmpty S
  · simp
  rw [not_isEmpty_iff] at hS; obtain ⟨s₀⟩ := hS
  by_cases hA : IsEmpty A
  · simp
  rw [not_isEmpty_iff] at hA; obtain ⟨a₀⟩ := hA
  have hC0_le : ∀ s : S, 1 / μ₀ h s (πStar h.1 s) ≤ C0 := fun s ↦ by
    dsimp only [C0]
    have hle : πStar.toMarkovPolicy h.1 s (πStar h.1 s) / μ₀ h s (πStar h.1 s) ≤
        ⨆ (h' : Fin H) (s' : S) (a₀ : A), πStar.toMarkovPolicy h'.1 s' a₀ / μ₀ h' s' a₀ :=
      le_iSup_of_le h (le_iSup_of_le s (le_iSup_of_le (πStar h.1 s) le_rfl))
    simpa [FhDetMarkovPolicy.toMarkovPolicy_apply, one_div] using hle
  have hU_le : ∀ s a, 1 / μ₁ h s a ≤ U := fun s a ↦ by
    dsimp only [U]; exact le_iSup_of_le h (le_iSup_of_le s (le_iSup_of_le a le_rfl))
  have hC0_pos : C0 ≠ 0 := (lt_of_lt_of_le (ENNReal.div_pos one_ne_zero (PMF.apply_ne_top _ _))
    (hC0_le s₀)).ne'
  have hC1_pos : C1 ≠ 0 := mul_ne_zero (ENNReal.div_ne_zero.mpr
    ⟨one_ne_zero, ENNReal.natCast_ne_top _⟩)
    (lt_of_lt_of_le (ENNReal.div_pos one_ne_zero (PMF.apply_ne_top _ _)) (hU_le s₀ a₀)).ne'
  obtain ⟨s₁, hs₁⟩ := (fhStateVisitationPMF H PStar πStar.toHistoryPolicy h).support_nonempty
  have hCs_pos : Cs ≠ 0 := (lt_of_lt_of_le (ENNReal.div_pos hs₁ (PMF.apply_ne_top _ _))
    (by dsimp only [Cs]; exact le_iSup_of_le h (le_iSup_of_le s₁ le_rfl))).ne'
  by_cases hCs_top : Cs = ⊤
  · rw [hCs_top, ENNReal.top_mul hC0_pos, ENNReal.top_mul hC1_pos]; exact le_top
  by_cases hC0_top : C0 = ⊤
  · rw [hC0_top, ENNReal.mul_top hCs_pos, ENNReal.top_mul hC1_pos]; exact le_top
  by_cases hC1_top : C1 = ⊤
  · rw [hC1_top, ENNReal.mul_top (mul_ne_zero hCs_pos hC0_pos)]; exact le_top
  have hUt : U ≠ ⊤ := fun hU ↦ hC1_top (by
    dsimp [C1]; rw [hU, ENNReal.mul_top
      (ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.natCast_ne_top _⟩)])
  have hds := fun s ↦ toReal_mul_le_of_div_le (PMF.apply_ne_top _ _) hCs_top
    (by dsimp only [Cs]; exact le_iSup_of_le h (le_iSup_of_le s le_rfl))
  have hda0 : ∀ s, 1 ≤ C0.toReal * (μ₀ h s (πStar h.1 s)).toReal := fun s ↦ by
    simpa using toReal_mul_le_of_div_le (PMF.apply_ne_top _ _) hC0_top (hC0_le s)
  have hda1 : ∀ s a₁, 1 / (Fintype.card A : ℝ) ≤ C1.toReal * (μ₁ h s a₁).toReal := fun s a₁ ↦ by
    have hC1_eq : C1.toReal = (1 / (Fintype.card A : ℝ)) * U.toReal := by
      dsimp [C1]; rw [ENNReal.toReal_mul, ENNReal.toReal_div]; simp
    simpa [hC1_eq, mul_assoc] using mul_le_mul_of_nonneg_left
      (toReal_mul_le_of_div_le (PMF.apply_ne_top _ _) hUt (hU_le s a₁)) (by positivity)
  have hmul : ∑ s : S, (fhStateVisitationPMF H PStar πStar.toHistoryPolicy h s).toReal *
        ((1 / (Fintype.card A : ℝ)) *
          ∑ a₁ : A, actionAdvLoss (AStar h.1) Ah.1 s (πStar h.1 s) a₁) ≤
      (Cs.toReal * C0.toReal * C1.toReal) * ∑ s : S, (μ h s).toReal * ∑ a₀ : A,
        (μ₀ h s a₀).toReal * ∑ a₁ : A, (μ₁ h s a₁).toReal *
          actionAdvLoss (AStar h.1) Ah.1 s a₀ a₁ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
    have hsing := Finset.single_le_sum (f := fun a₀ ↦ (μ₀ h s a₀).toReal * ∑ a₁ : A,
      (μ₁ h s a₁).toReal * actionAdvLoss (AStar h.1) Ah.1 s a₀ a₁)
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (actionAdvLoss_nonneg ..)))
      (Finset.mem_univ (πStar h.1 s))
    have hinner : (fhStateVisitationPMF H PStar πStar.toHistoryPolicy h s).toReal *
          ((1 / (Fintype.card A : ℝ)) *
            ∑ a₁ : A, actionAdvLoss (AStar h.1) Ah.1 s (πStar h.1 s) a₁) ≤
        (Cs.toReal * C0.toReal * C1.toReal) * ((μ h s).toReal * ((μ₀ h s (πStar h.1 s)).toReal *
          ∑ a₁ : A, (μ₁ h s a₁).toReal *
            actionAdvLoss (AStar h.1) Ah.1 s (πStar h.1 s) a₁)) := by
      simp_rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a₁ _ ↦ ?_
      have hnn : 0 ≤ actionAdvLoss (AStar h.1) Ah.1 s (πStar h.1 s) a₁ :=
        actionAdvLoss_nonneg ..
      have h1 := mul_le_mul (hds s) (mul_le_mul (hda0 s)
        (mul_le_mul (hda1 s a₁) le_rfl hnn (by positivity))
        (mul_nonneg (by positivity) hnn) (by positivity))
        (mul_nonneg (by positivity) (mul_nonneg (by positivity) hnn)) (by positivity)
      exact (by ring : _ = _).trans_le (h1.trans_eq (by ring))
    exact hinner.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsing ENNReal.toReal_nonneg) (by positivity))
  refine ENNReal.div_le_of_le_mul' ((ENNReal.ofReal_le_ofReal hmul).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hCs_top,
    ENNReal.ofReal_toReal hC0_top, ENNReal.ofReal_toReal hC1_top, mul_comm]

end MarginAndConcentrability

/-! ### 2. Stagewise Action-Dataset Law Identification -/

section StagewiseLaw

private lemma nuStep_apply {S : Type u} {A : Type v} (μh : PMF S) (μ₀h μ₁h : S → PMF A)
    (t : S × A × A) :
    (μh.bind fun s ↦ (μ₀h s).bind fun a₀ ↦ (μ₁h s).map fun a₁ ↦ (s, a₀, a₁)) t =
      μh t.1 * μ₀h t.1 t.2.1 * μ₁h t.1 t.2.2 := by
  classical
  rw [PMF.bind_apply, tsum_eq_single t.1 (fun _ h ↦ mul_eq_zero_of_right _ (by
    rw [PMF.bind_apply]; refine tsum_eq_zero_iff.mpr fun _ ↦ mul_eq_zero_of_right _ (by
      rw [PMF.map_apply]; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [Prod.ext_iff, h.symm])))]
  rw [PMF.bind_apply, tsum_eq_single t.2.1 (fun _ h ↦ mul_eq_zero_of_right _ (by
    rw [PMF.map_apply]; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [Prod.ext_iff, h.symm]))]
  rw [PMF.map_apply, tsum_eq_single t.2.2 (fun _ h ↦ by simp [Prod.ext_iff, h.symm])]
  simp [mul_assoc]

/-- Pointwise evaluation of `actionStepSamplePMF` on `((s, a₀, a₁), o)`. -/
lemma actionStepSamplePMF_apply {S : Type u} {A : Type v} (μh : PMF S)
    (μ₀h μ₁h : S → PMF A) (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (QStarh : S → A → ℝ) (z : (S × A × A) × Bool) :
    actionStepSamplePMF μh μ₀h μ₁h Φ hΦ QStarh z =
      μh z.1.1 * μ₀h z.1.1 z.1.2.1 * μ₁h z.1.1 z.1.2.2 *
        actionPrefPMF Φ hΦ QStarh z.1.1 z.1.2.1 z.1.2.2 z.2 := by
  classical
  rw [actionStepSamplePMF_def, PMF.bind_apply, tsum_eq_single z.1 (fun _ h ↦
    mul_eq_zero_of_right _ (by
      rw [PMF.map_apply]; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [Prod.ext_iff, h.symm]))]
  rw [nuStep_apply, PMF.map_apply, tsum_eq_single z.2 (fun _ h ↦ by simp [Prod.ext_iff, h.symm])]
  simp

private lemma integral_nuStep_eq {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μh : PMF S) (μ₀h μ₁h : S → PMF A) (f : S × A × A → ℝ) :
    ∫ t, f t ∂(μh.bind fun s ↦ (μ₀h s).bind fun a₀ ↦ (μ₁h s).map fun a₁ ↦
        (s, a₀, a₁)).toMeasure =
      ∑ s : S, (μh s).toReal * ∑ a₀ : A, (μ₀h s a₀).toReal *
        ∑ a₁ : A, (μ₁h s a₁).toReal * f (s, a₀, a₁) := by
  rw [integral_fintype Integrable.of_finite]
  simp_rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    smul_eq_mul, nuStep_apply, ENNReal.toReal_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Stagewise pushforward bridge: projecting `ActionDataset S A H N` under `actionDatasetMeasure`
onto stage `h : Fin H` equals the `N`-fold product of `condSampleMeasure` for `(μ h, μ₀ h, μ₁ h)`
and conditional kernel `actionPrefTriplePMF Φ hΦ (QStar h.1)`. -/
theorem actionDatasetMeasure_map_step {S : Type u} {A : Type v} (H N : ℕ) [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Fin H → PMF S) (μ₀ μ₁ : Fin H → S → PMF A)
    (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (QStar : ℕ → S → A → ℝ) (h : Fin H) :
    let νh : PMF (S × A × A) :=
      (μ h).bind fun s ↦ (μ₀ h s).bind fun a₀ ↦ (μ₁ h s).map fun a₁ ↦ (s, a₀, a₁)
    (actionDatasetMeasure H N μ μ₀ μ₁ Φ hΦ QStar).map (fun D ↦ D h) =
      Measure.pi fun _ : Fin N ↦
        condSampleMeasure νh.toMeasure (actionPrefTriplePMF Φ hΦ (QStar h.1))
          (fun _ ↦ measurable_of_countable _) := by
  intro νh; rw [actionDatasetMeasure_def, (measurePreserving_eval _ h).map_eq]
  refine congrArg Measure.pi (funext fun _ ↦ ?_)
  rw [condSampleMeasure_eq_pmf_bind, actionStepSamplePMF_def]
  exact congrArg PMF.toMeasure
    (congrArg (PMF.bind νh) (funext fun _ ↦ by rw [actionPrefTriplePMF_apply]))

/-- Marginal law of a single sample `(D h n)` under `actionDatasetMeasure`. -/
lemma actionDatasetMeasure_map_coord {S : Type u} {A : Type v} (H N : ℕ)
    [MeasurableSpace S] [MeasurableSpace A] (μ : Fin H → PMF S) (μ₀ μ₁ : Fin H → S → PMF A)
    (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (QStar : ℕ → S → A → ℝ)
    (h : Fin H) (n : Fin N) :
    (actionDatasetMeasure H N μ μ₀ μ₁ Φ hΦ QStar).map (fun D ↦ D h n) =
      (actionStepSamplePMF (μ h) (μ₀ h) (μ₁ h) Φ hΦ (QStar h.1)).toMeasure := by
  rw [show (fun D : ActionDataset S A H N ↦ D h n) =
      (fun f : Fin N → (S × A × A) × Bool ↦ f n) ∘ (fun D ↦ D h) from rfl,
    ← Measure.map_map (measurable_pi_apply n) (measurable_pi_apply h),
    actionDatasetMeasure_def, (measurePreserving_eval _ h).map_eq,
    (measurePreserving_eval _ n).map_eq]

/-- If `actionStepSamplePMF` vanishes on a measurable set `Sn`, then observing `D h n ∈ Sn` has
measure `0` under `actionDatasetMeasure`. -/
lemma actionDatasetMeasure_coord_null {S : Type u} {A : Type v} {H N : ℕ}
    [MeasurableSpace S] [MeasurableSpace A] (μ : Fin H → PMF S) (μ₀ μ₁ : Fin H → S → PMF A)
    (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (QStar : ℕ → S → A → ℝ) (h : Fin H)
    (n : Fin N) (Sn : Set ((S × A × A) × Bool)) (hSnm : MeasurableSet Sn)
    (hSn0 : ∀ z ∈ Sn, actionStepSamplePMF (μ h) (μ₀ h) (μ₁ h) Φ hΦ (QStar h.1) z = 0) :
    actionDatasetMeasure H N μ μ₀ μ₁ Φ hΦ QStar {D | D h n ∈ Sn} = 0 := by
  have hm : Measurable (fun D : ActionDataset S A H N ↦ D h n) :=
    (measurable_pi_apply n).comp (measurable_pi_apply h)
  rw [show {D : ActionDataset S A H N | D h n ∈ Sn} = (fun D ↦ D h n) ⁻¹' Sn from rfl,
    ← Measure.map_apply hm hSnm, actionDatasetMeasure_map_coord,
    (actionStepSamplePMF (μ h) (μ₀ h) (μ₁ h) Φ hΦ (QStar h.1)).toMeasure_apply hSnm,
    tsum_eq_zero_iff]
  intro z; by_cases hz : z ∈ Sn
  · rw [Set.indicator_of_mem hz, hSn0 z hz]
  · simp [Set.indicator_of_notMem hz]

/-- Under a Dirac state distribution `μ h = PMF.pure s₀`, observing any other state has measure
`0`. -/
lemma actionDatasetMeasure_pure_state_null {S : Type u} {A : Type v} {H N : ℕ}
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A] (μ : Fin H → PMF S)
    (μ₀ μ₁ : Fin H → S → PMF A) (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (QStar : ℕ → S → A → ℝ) (h : Fin H) (n : Fin N) {s₀ : S} (hμ : μ h = PMF.pure s₀) :
    actionDatasetMeasure H N μ μ₀ μ₁ Φ hΦ QStar {D | (D h n).1.1 ≠ s₀} = 0 :=
  actionDatasetMeasure_coord_null μ μ₀ μ₁ Φ hΦ QStar h n
    ((fun z : (S × A × A) × Bool ↦ z.1.1) ⁻¹' {s₀}ᶜ)
    ((measurableSet_singleton s₀).compl.preimage (measurable_fst.comp measurable_fst))
    fun z hz ↦ by rw [actionStepSamplePMF_apply, hμ, PMF.pure_apply_of_ne _ _ hz]; simp

end StagewiseLaw

/-! ### 3. Action-Based MLE Bracketing Lemma and MVT Inversion -/

section ActionMLEAndMVT

private lemma actionAdv_mle_logLik_nonpos {S : Type u} {A : Type v} {N : ℕ} {Φ : ℝ → ℝ}
    {hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1} {𝒢Ah : Set (S → A → ℝ)}
    {Dh : Fin N → (S × A × A) × Bool} {AStarh AhHat : S → A → ℝ}
    (hAStar : AStarh ∈ 𝒢Ah) (hmle : IsAdvMLE Φ hΦ 𝒢Ah Dh AhHat)
    (hposStar : ∀ n : Fin N,
      0 < (actionPrefPMF Φ hΦ AStarh (Dh n).1.1 (Dh n).1.2.1 (Dh n).1.2.2 (Dh n).2).toReal) :
    (∀ n : Fin N,
      0 < (actionPrefPMF Φ hΦ AhHat (Dh n).1.1 (Dh n).1.2.1 (Dh n).1.2.2 (Dh n).2).toReal) ∧
      ∑ n : Fin N, Real.log
        ((actionPrefPMF Φ hΦ AStarh (Dh n).1.1 (Dh n).1.2.1 (Dh n).1.2.2 (Dh n).2).toReal /
          (actionPrefPMF Φ hΦ AhHat (Dh n).1.1 (Dh n).1.2.1 (Dh n).1.2.2 (Dh n).2).toReal) ≤
        0 := by
  have hmle' := (isAdvMLE_iff Φ hΦ 𝒢Ah Dh AhHat).mp hmle
  have hposHat : ∀ n : Fin N,
      0 < (actionPrefPMF Φ hΦ AhHat (Dh n).1.1 (Dh n).1.2.1 (Dh n).1.2.2 (Dh n).2).toReal := by
    by_contra hn; have hle := hmle'.2 AStarh hAStar
    rw [advLogLik_eq_bot hn, advLogLik_eq_coe hposStar] at hle
    exact not_le_of_gt (WithBot.bot_lt_coe _) hle
  have hle := hmle'.2 AStarh hAStar
  rw [advLogLik_eq_coe hposStar, advLogLik_eq_coe hposHat, WithBot.coe_le_coe] at hle
  refine ⟨hposHat, ?_⟩
  rw [Finset.sum_congr rfl fun n _ ↦ Real.log_div (hposStar n).ne' (hposHat n).ne',
    Finset.sum_sub_distrib]; linarith

/-- Positivity of the finite `.toNat` conditional bracketing number of `advPrefClass` when
`𝒢Ah` is nonempty. -/
lemma action_ng_pos_of_mem {S : Type u} {A : Type v} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) {𝒢Ah : Set (S → A → ℝ)} {ε : ℝ}
    (hfin : condBracketingNumber (advPrefClass Φ hΦ 𝒢Ah) ε ≠ ⊤)
    {Ah : S → A → ℝ} (hAh : Ah ∈ 𝒢Ah) :
    0 < (condBracketingNumber (advPrefClass Φ hΦ 𝒢Ah) ε).toNat :=
  ENat.toNat_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_condBracketingNumber_of_nonempty
    (ε := ε) ⟨actionPrefTriplePMF Φ hΦ Ah,
      (mem_advPrefClass_iff Φ hΦ 𝒢Ah _).mpr ⟨Ah, hAh, rfl⟩⟩))) hfin

private lemma union_iSup_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ} (hH : 0 < H) (E : Fin H → Set Ω)
    (hE : ∀ h : Fin H, MeasurableSet (E h)) {δ : ℝ} (hδ : 0 < δ)
    (hPE : ∀ h : Fin H, 1 - ENNReal.ofReal (δ / (H : ℝ)) ≤ P (E h)) :
    MeasurableSet (⋂ h : Fin H, E h) ∧ 1 - δ ≤ P.real (⋂ h : Fin H, E h) ∧
      1 - ENNReal.ofReal δ ≤ P (⋂ h : Fin H, E h) := by
  have hmeas := MeasurableSet.iInter hE
  have hcompl : P (⋂ h : Fin H, E h)ᶜ ≤ ENNReal.ofReal δ := by
    rw [Set.compl_iInter]; refine (measure_iUnion_le _).trans ?_; rw [tsum_fintype]
    calc ∑ h : Fin H, P (E h)ᶜ
        ≤ ∑ _h : Fin H, ENNReal.ofReal (δ / (H : ℝ)) := Finset.sum_le_sum fun h _ ↦ by
            rw [measure_compl (hE h) (measure_ne_top P _), measure_univ]
            exact tsub_le_iff_right.mpr (tsub_le_iff_left.mp (hPE h))
      _ = ENNReal.ofReal δ := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              mul_div_cancel₀ δ (Nat.cast_pos.mpr hH).ne']
  have hP : 1 - ENNReal.ofReal δ ≤ P (⋂ h : Fin H, E h) := by
    have hu := measure_add_measure_compl hmeas (μ := P)
    rw [measure_univ] at hu
    exact tsub_le_iff_right.mpr (hu.symm.trans_le (add_le_add le_rfl hcompl))
  have hrc :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcompl).trans_eq (ENNReal.toReal_ofReal hδ.le)
  have hrs : P.real (⋂ h : Fin H, E h) + (P (⋂ h : Fin H, E h)ᶜ).toReal = 1 := by
    rw [Measure.real, ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
      measure_add_measure_compl hmeas, measure_univ, ENNReal.toReal_one]
  exact ⟨hmeas, by linarith, hP⟩

/-- **Repaired action-based MLE bracketing lemma (`proof_action.tex`, `lem:action`)**:
with probability at least `1 - δ`, uniformly over all stages `h : Fin H`, any advantage MLE
`AhHat` satisfies the squared TV bound
`(16 / N) * Real.log (Real.exp 1 * H * N_{𝒢_{A_h}} / δ)`. -/
theorem lem_action_repaired {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Fin H → PMF S) (μ₀ μ₁ : Fin H → S → PMF A)
    (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (𝒢Ah : Fin H → Set (S → A → ℝ))
    (AStar : ℕ → S → A → ℝ) (hAStar : ∀ h : Fin H, AStar h.1 ∈ 𝒢Ah h) (hH : 0 < H) (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ)
    (hfin : ∀ h : Fin H, condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ)) ≠ ⊤) :
    let ζA : Fin H → ℝ := fun h ↦
      Real.log (Real.exp 1 * (H : ℝ) *
        ((condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ))).toNat : ℝ) / δ)
    ∃ E : Set (ActionDataset S A H N), MeasurableSet E ∧
      1 - δ ≤ (actionDatasetMeasure H N μ μ₀ μ₁ Φ hΦ AStar).real E ∧
      1 - ENNReal.ofReal δ ≤ actionDatasetMeasure H N μ μ₀ μ₁ Φ hΦ AStar E ∧
      ∀ D ∈ E, ∀ (h : Fin H) (AhHat : S → A → ℝ), IsAdvMLE Φ hΦ (𝒢Ah h) (D h) AhHat →
        ∑ s : S, (μ h s).toReal * ∑ a₀ : A, (μ₀ h s a₀).toReal * ∑ a₁ : A, (μ₁ h s a₁).toReal *
          (∑ b : Bool, |(actionPrefPMF Φ hΦ AhHat s a₀ a₁ b).toReal -
            (actionPrefPMF Φ hΦ (AStar h.1) s a₀ a₁ b).toReal|) ^ 2 ≤ (16 / (N : ℝ)) * ζA h := by
  classical
  intro ζA; have hHp : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hstep : ∀ h : Fin H, ∃ Eh : Set (ActionDataset S A H N), MeasurableSet Eh ∧
      1 - ENNReal.ofReal (δ / (H : ℝ)) ≤ actionDatasetMeasure H N μ μ₀ μ₁ Φ hΦ AStar Eh ∧
      ∀ D ∈ Eh, ∀ (AhHat : S → A → ℝ), IsAdvMLE Φ hΦ (𝒢Ah h) (D h) AhHat →
        ∑ s : S, (μ h s).toReal * ∑ a₀ : A, (μ₀ h s a₀).toReal * ∑ a₁ : A, (μ₁ h s a₁).toReal *
          (∑ b : Bool, |(actionPrefPMF Φ hΦ AhHat s a₀ a₁ b).toReal -
            (actionPrefPMF Φ hΦ (AStar h.1) s a₀ a₁ b).toReal|) ^ 2 ≤
          (16 / (N : ℝ)) * ζA h := fun h ↦ by
    let νh : PMF (S × A × A) :=
      (μ h).bind fun s ↦ (μ₀ h s).bind fun a₀ ↦ (μ₁ h s).map fun a₁ ↦ (s, a₀, a₁)
    obtain ⟨Eh, hEh_meas, _, hEh_prob, hω⟩ := bracketedMLE_hellinger_tv_le
      (P := actionDatasetMeasure H N μ μ₀ μ₁ Φ hΦ AStar) (fun _ : Fin N ↦ νh.toMeasure)
      (actionPrefTriplePMF Φ hΦ (AStar h.1)) (measurable_pi_apply h)
      (actionDatasetMeasure_map_step H N μ μ₀ μ₁ Φ hΦ AStar h) (div_nonneg zero_le_one hNp.le)
      (hfin h) (div_pos hδ hHp)
    refine ⟨Eh, hEh_meas, hEh_prob, fun D hD AhHat hmle ↦ ?_⟩
    obtain ⟨hpS, htv⟩ := hω D hD
    obtain ⟨hposHat, hlik_le⟩ := actionAdv_mle_logLik_nonpos (hAStar h) hmle (by simpa using hpS)
    have hraw := (htv (actionPrefTriplePMF Φ hΦ AhHat) ((mem_advPrefClass_iff Φ hΦ (𝒢Ah h) _).mpr
      ⟨AhHat, ((isAdvMLE_iff _ _ _ _ _).mp hmle).1, rfl⟩) (by simpa using hposHat)).2
    simp only [actionPrefTriplePMF_apply, Fintype.card_fin, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul] at hraw
    rw [integral_nuStep_eq] at hraw
    have hNGp : (0 : ℝ) < (condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ))).toNat :=
      Nat.cast_pos.mpr (action_ng_pos_of_mem Φ hΦ (hfin h) (hAStar h))
    have hlog_eq : 1 + Real.log (((condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h))
        (1 / (N : ℝ))).toNat : ℝ) / (δ / H)) = ζA h := by
      dsimp [ζA]
      rw [show Real.exp 1 * H * ((condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h))
          (1 / (N : ℝ))).toNat : ℝ) / δ = Real.exp 1 * (((condBracketingNumber
          (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ))).toNat : ℝ) / (δ / H)) by
        field_simp [hHp.ne', hδ.ne'], Real.log_mul (Real.exp_pos 1).ne'
        (div_pos hNGp (div_pos hδ hHp)).ne', Real.log_exp]
    have hlik_term : 8 * ∑ n : Fin N, Real.log
        ((actionPrefPMF Φ hΦ (AStar h.1) (D h n).1.1 (D h n).1.2.1
            (D h n).1.2.2 (D h n).2).toReal /
          (actionPrefPMF Φ hΦ AhHat (D h n).1.1 (D h n).1.2.1 (D h n).1.2.2 (D h n).2).toReal) ≤
        0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) hlik_le
    have hmul : (N : ℝ) * ∑ s : S, (μ h s).toReal * ∑ a₀ : A, (μ₀ h s a₀).toReal *
        ∑ a₁ : A, (μ₁ h s a₁).toReal * (∑ b : Bool, |(actionPrefPMF Φ hΦ AhHat s a₀ a₁ b).toReal -
          (actionPrefPMF Φ hΦ (AStar h.1) s a₀ a₁ b).toReal|) ^ 2 ≤ 16 * ζA h := by
      linarith [hraw, hlog_eq, show 16 * (N : ℝ) * (1 / (N : ℝ)) = 16 by
        rw [mul_assoc, mul_one_div_cancel hNp.ne', mul_one]]
    have hdiv := div_le_div_of_nonneg_right hmul hNp.le
    rw [mul_div_cancel_left₀ _ hNp.ne'] at hdiv; exact hdiv.trans_eq (by ring)
  choose E hEm hEp hEbd using hstep
  obtain ⟨hIm, hIr, hIP⟩ := union_iSup_prob hH E hEm hδ hEp
  exact ⟨⋂ h : Fin H, E h, hIm, hIr, hIP, fun D hD h AhHat hmle ↦
    hEbd h D (Set.mem_iInter.mp hD h) AhHat hmle⟩

private lemma action_log_exp_le_three_log {H N_G : ℕ} (hH : 0 < H) (hNG : 0 < N_G)
    {δ : ℝ} (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    Real.log (Real.exp 1 * (H : ℝ) * (N_G : ℝ) / δ) ≤
      3 * Real.log ((H : ℝ) * (N_G : ℝ) / δ) := by
  have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hH
  have hNG1 : (1 : ℝ) ≤ N_G := Nat.one_le_cast.mpr hNG
  have hlog2 := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ (H : ℝ) * (N_G : ℝ) / δ by
    rw [le_div_iff₀ hδ]; nlinarith)
  have hexp_lt : (1 : ℝ) < 2 * Real.log 2 := by
    have h := Real.log_lt_log (Real.exp_pos 1)
      (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < (2 : ℝ) ^ (2 : ℕ)))
    rwa [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at h
  have hsplit : Real.log (Real.exp 1 * (H : ℝ) * (N_G : ℝ) / δ) =
      1 + Real.log ((H : ℝ) * (N_G : ℝ) / δ) := by
    rw [show Real.exp 1 * (H : ℝ) * (N_G : ℝ) / δ =
      Real.exp 1 * ((H : ℝ) * (N_G : ℝ) / δ) by ring, Real.log_mul (Real.exp_pos 1).ne'
      (by positivity), Real.log_exp]
  linarith

/-- Specialization of `lem_action_repaired` for `δ ∈ (0, 1 / 2]` recovering the `log(H * N_G / δ)`
form (`proof_action.tex`, `lem:action`) with constant `48 / N`. -/
theorem lem_action_of_le_half {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Fin H → PMF S) (μ₀ μ₁ : Fin H → S → PMF A)
    (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (𝒢Ah : Fin H → Set (S → A → ℝ))
    (AStar : ℕ → S → A → ℝ) (hAStar : ∀ h : Fin H, AStar h.1 ∈ 𝒢Ah h) (hH : 0 < H) (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hfin : ∀ h : Fin H, condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ)) ≠ ⊤) :
    ∃ E : Set (ActionDataset S A H N), MeasurableSet E ∧
      1 - δ ≤ (actionDatasetMeasure H N μ μ₀ μ₁ Φ hΦ AStar).real E ∧
      1 - ENNReal.ofReal δ ≤ actionDatasetMeasure H N μ μ₀ μ₁ Φ hΦ AStar E ∧
      ∀ D ∈ E, ∀ (h : Fin H) (AhHat : S → A → ℝ), IsAdvMLE Φ hΦ (𝒢Ah h) (D h) AhHat →
        ∑ s : S, (μ h s).toReal * ∑ a₀ : A, (μ₀ h s a₀).toReal * ∑ a₁ : A, (μ₁ h s a₁).toReal *
          (∑ b : Bool, |(actionPrefPMF Φ hΦ AhHat s a₀ a₁ b).toReal -
            (actionPrefPMF Φ hΦ (AStar h.1) s a₀ a₁ b).toReal|) ^ 2 ≤
          (48 / (N : ℝ)) * Real.log ((H : ℝ) *
            ((condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ))).toNat : ℝ) /
              δ) := by
  obtain ⟨E, hEm, hEr, hEP, hEbd⟩ :=
    lem_action_repaired μ μ₀ μ₁ Φ hΦ 𝒢Ah AStar hAStar hH hN hδ hfin
  refine ⟨E, hEm, hEr, hEP, fun D hD h AhHat hmle ↦ (hEbd D hD h AhHat hmle).trans
    ((mul_le_mul_of_nonneg_left (action_log_exp_le_three_log hH
      (action_ng_pos_of_mem Φ hΦ (hfin h) (hAStar h)) hδ hδ_half)
      (by positivity)).trans_eq (by ring))⟩

private lemma sq_diff_adv_le_of_tv_pt {S : Type u} {A : Type v} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) {AStarh Ah : S → A → ℝ} {bMax cMin : ℝ}
    (hcMin : 0 < cMin) (hAStar : ∀ s a, |AStarh s a| ≤ bMax) (hAh : ∀ s a, |Ah s a| ≤ bMax)
    (hdiff : Differentiable ℝ Φ)
    (hderiv : ∀ x ∈ Set.Icc (-(2 * bMax)) (2 * bMax), cMin ≤ deriv Φ x) (s : S) (a₀ a₁ : A) :
    let κ := 1 / cMin
    actionAdvLoss AStarh Ah s a₀ a₁ ≤
      (κ ^ 2 / 4) * (∑ b : Bool, |(actionPrefPMF Φ hΦ Ah s a₀ a₁ b).toReal -
        (actionPrefPMF Φ hΦ AStarh s a₀ a₁ b).toReal|) ^ 2 := by
  intro κ; let x := Ah s a₁ - Ah s a₀; let y := AStarh s a₁ - AStarh s a₀
  have hx : x ∈ Set.Icc (-(2 * bMax)) (2 * bMax) :=
    ⟨by linarith [(abs_le.mp (hAh s a₁)).1, (abs_le.mp (hAh s a₀)).2],
     by linarith [(abs_le.mp (hAh s a₁)).2, (abs_le.mp (hAh s a₀)).1]⟩
  have hy : y ∈ Set.Icc (-(2 * bMax)) (2 * bMax) :=
    ⟨by linarith [(abs_le.mp (hAStar s a₁)).1, (abs_le.mp (hAStar s a₀)).2],
     by linarith [(abs_le.mp (hAStar s a₁)).2, (abs_le.mp (hAStar s a₀)).1]⟩
  have hsum_tv : ∑ b : Bool, |(actionPrefPMF Φ hΦ Ah s a₀ a₁ b).toReal -
      (actionPrefPMF Φ hΦ AStarh s a₀ a₁ b).toReal| = 2 * |Φ x - Φ y| := by
    rw [Fintype.sum_bool, actionPrefPMF_true_toReal, actionPrefPMF_true_toReal,
      actionPrefPMF_false_toReal, actionPrefPMF_false_toReal,
      show (1 - Φ x) - (1 - Φ y) = -(Φ x - Φ y) by ring, abs_neg]; ring
  have hmvt : ∀ a b, a ∈ Set.Icc (-(2 * bMax)) (2 * bMax) →
      b ∈ Set.Icc (-(2 * bMax)) (2 * bMax) → a ≤ b → b - a ≤ κ * |Φ b - Φ a| :=
    fun a b ha hb hab ↦ if heq : a = b then by simp [heq] else by
      obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope Φ (lt_of_le_of_ne hab heq)
        hdiff.continuous.continuousOn hdiff.differentiableOn
      have hcm := hderiv c ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩
      rw [hsl, le_div_iff₀ (sub_pos.mpr (lt_of_le_of_ne hab heq))] at hcm
      rw [abs_of_nonneg ((mul_nonneg hcMin.le (sub_nonneg.mpr hab)).trans hcm)]
      exact (show b - a = κ * (cMin * (b - a)) by dsimp [κ]; field_simp [hcMin.ne']).trans_le
        (mul_le_mul_of_nonneg_left hcm (one_div_nonneg.mpr hcMin.le))
  have hlin : |x - y| ≤ κ * |Φ x - Φ y| := by
    rcases le_total y x with hyx | hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hmvt y x hy hx hyx
    · rw [abs_sub_comm x y, abs_sub_comm (Φ x) (Φ y), abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hmvt x y hx hy hxy
  rw [actionAdvLoss_apply,
    show AStarh s a₀ - AStarh s a₁ - Ah s a₀ + Ah s a₁ = x - y by dsimp [x, y]; ring, hsum_tv]
  exact ((sq_abs (x - y)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hlin 2).trans_eq (by ring)

/-- **Mean-value theorem inversion (`proof_action.tex`, Eq. `eq:action-1`)** on the doubled
advantage-difference interval `[-2 * bMax, 2 * bMax]`: under `0 < cMin ≤ deriv Φ` on
`[-2 * bMax, 2 * bMax]` and `|A_h s a| ≤ bMax`, the expected squared advantage-difference loss
is bounded by `(κ_A ^ 2 / 4)` times the expected squared TV error, where `κ_A = 1 / cMin`. -/
theorem sq_diff_adv_le_of_tv {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (μh : PMF S) (μ₀h μ₁h : S → PMF A) (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    {AStarh Ah : S → A → ℝ} {bMax cMin : ℝ} (hcMin : 0 < cMin)
    (hAStar : ∀ s a, |AStarh s a| ≤ bMax) (hAh : ∀ s a, |Ah s a| ≤ bMax)
    (hdiff : Differentiable ℝ Φ)
    (hderiv : ∀ x ∈ Set.Icc (-(2 * bMax)) (2 * bMax), cMin ≤ deriv Φ x) :
    let κA := 1 / cMin
    ∑ s : S, (μh s).toReal * ∑ a₀ : A, (μ₀h s a₀).toReal *
        ∑ a₁ : A, (μ₁h s a₁).toReal * actionAdvLoss AStarh Ah s a₀ a₁ ≤
      (κA ^ 2 / 4) * ∑ s : S, (μh s).toReal * ∑ a₀ : A, (μ₀h s a₀).toReal *
        ∑ a₁ : A, (μ₁h s a₁).toReal *
          (∑ b : Bool, |(actionPrefPMF Φ hΦ Ah s a₀ a₁ b).toReal -
            (actionPrefPMF Φ hΦ AStarh s a₀ a₁ b).toReal|) ^ 2 := by
  intro κA; simp_rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a₀ _ ↦ Finset.sum_le_sum fun a₁ _ ↦
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sq_diff_adv_le_of_tv_pt Φ hΦ hcMin hAStar hAh hdiff hderiv s a₀ a₁)
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).trans_eq (by ring)

end ActionMLEAndMVT

/-- Any two-element advantage class has conditional bracketing number at most `2`. -/
lemma action_bracketing_pair_le_two {S : Type u} {A : Type v} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (A₁ A₂ : S → A → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    condBracketingNumber (advPrefClass Φ hΦ {A₁, A₂}) ε ≤ 2 := by
  classical
  let f₁ : (S × A × A) → ℝ := fun t ↦ (actionPrefTriplePMF Φ hΦ A₁ t true).toReal
  let f₂ : (S × A × A) → ℝ := fun t ↦ (actionPrefTriplePMF Φ hΦ A₂ t true).toReal
  refine (condBracketingNumber_bool_le_of_linfCover _ hε {f₁, f₂} fun p hp ↦ ?_).trans
    (by exact_mod_cast Finset.card_le_two)
  rcases (mem_advPrefClass_iff _ _ _ _).mp hp with ⟨Ah, rfl | rfl, rfl⟩
  · refine ⟨f₁, Finset.mem_insert_self _ _, fun _ ↦ ?_⟩
    simp only [f₁, actionPrefTriplePMF_apply, actionPrefPMF_true_toReal, sub_self, abs_zero]
    positivity
  · refine ⟨f₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun _ ↦ ?_⟩
    simp only [f₂, actionPrefTriplePMF_apply, actionPrefPMF_true_toReal, sub_self, abs_zero]
    positivity

/-! ### 4. Repaired `FREEHAND-action` Suboptimality Guarantees and Non-Vacuity -/

section ActionBasedTheorem

/-- Advantage preference model `actionPrefPMF Φ hΦ (fhOptAdv H PStar rStep h)` coincides with
`actionPrefPMF Φ hΦ (fhOptQ H PStar rStep h)` since subtracting `fhOptV` cancels in pairwise
differences. -/
lemma actionPrefPMF_fhOptAdv_eq_fhOptQ {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    [Nonempty A] (H : ℕ) (PStar : FhTransition S A) (rStep : ℕ → S → A → ℝ) (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (h : ℕ) :
    actionPrefPMF Φ hΦ (fhOptAdv H PStar rStep h) =
      actionPrefPMF Φ hΦ (fhOptQ H PStar rStep h) := by
  funext s a₀ a₁
  simp only [actionPrefPMF_def, fhOptAdv_apply, sub_sub_sub_cancel_right]

/-- The action-comparison dataset measure generated by `fhOptAdv` equals that generated by
`fhOptQ`. -/
lemma actionDatasetMeasure_fhOptAdv_eq_fhOptQ {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    [Nonempty A] (H N : ℕ) [MeasurableSpace S] [MeasurableSpace A] (μ : Fin H → PMF S)
    (μ₀ μ₁ : Fin H → S → PMF A) (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (PStar : FhTransition S A) (rStep : ℕ → S → A → ℝ) :
    actionDatasetMeasure H N μ μ₀ μ₁ Φ hΦ (fhOptAdv H PStar rStep) =
      actionDatasetMeasure H N μ μ₀ μ₁ Φ hΦ (fhOptQ H PStar rStep) := by
  simp only [actionDatasetMeasure_def, actionStepSamplePMF_def, actionPrefPMF_fhOptAdv_eq_fhOptQ]

private lemma action_reach_large_gap_le {S : Type u} {A : Type v} {H : ℕ}
    [Fintype S] [Fintype A] [Nonempty A] (μ : Fin H → PMF S) (μ₀ μ₁ : Fin H → S → PMF A)
    (PStar : FhTransition S A) (rStep : ℕ → S → A → ℝ) (𝒢Ah : Fin H → Set (S → A → ℝ))
    (hC_ne : actionConc H PStar (fhOptPolicy H PStar rStep)
      (fhOptAdv H PStar rStep) 𝒢Ah μ μ₀ μ₁ ≠ ⊤)
    {AhHat : Fin H → S → A → ℝ} (hAhHat : ∀ h : Fin H, AhHat h ∈ 𝒢Ah h)
    {hpi : FhDetMarkovPolicy S A} (hgreedy : IsGreedyAdvPolicy AhHat hpi)
    {U : ℝ} (hloss : ∀ h : Fin H, ∑ s : S, (μ h s).toReal * ∑ a₀ : A, (μ₀ h s a₀).toReal *
      ∑ a₁ : A, (μ₁ h s a₁).toReal *
        actionAdvLoss (fhOptAdv H PStar rStep h.1) (AhHat h) s a₀ a₁ ≤ U)
    (h : Fin H) {α : ℝ} (hα : 0 < α) :
    let πStar := fhOptPolicy H PStar rStep
    let QStar := fhOptQ H PStar rStep
    let C_act := (actionConc H PStar πStar (fhOptAdv H PStar rStep) 𝒢Ah μ μ₀ μ₁).toReal
    ∑ s : S, (fhStateVisitationPMF H PStar πStar.toHistoryPolicy h s).toReal *
      (if α ≤ QStar h.1 s (πStar h.1 s) - QStar h.1 s (hpi h.1 s) then 1 else 0) ≤
      (Fintype.card A : ℝ) * C_act * U / α ^ 2 := by
  intro πStar QStar C_act
  have hA_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  let num := ∑ s : S, (fhStateVisitationPMF H PStar πStar.toHistoryPolicy h s).toReal *
    ((1 / (Fintype.card A : ℝ)) *
      ∑ a₁ : A, actionAdvLoss (fhOptAdv H PStar rStep h.1) (AhHat h) s (πStar h.1 s) a₁)
  let den := ∑ s : S, (μ h s).toReal * ∑ a₀ : A, (μ₀ h s a₀).toReal *
    ∑ a₁ : A, (μ₁ h s a₁).toReal *
      actionAdvLoss (fhOptAdv H PStar rStep h.1) (AhHat h) s a₀ a₁
  have hnum_nn : 0 ≤ num := Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ actionAdvLoss_nonneg ..))
  have hden_nn : 0 ≤ den := Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (actionAdvLoss_nonneg ..)))
  have hconc_le : ENNReal.ofReal num / ENNReal.ofReal den ≤
      actionConc H PStar πStar (fhOptAdv H PStar rStep) 𝒢Ah μ μ₀ μ₁ := by
    rw [actionConc_def]
    exact le_iSup₂_of_le h (⟨AhHat h, hAhHat h⟩ : 𝒢Ah h) le_rfl
  have hconc := toReal_mul_le_of_div_le ENNReal.ofReal_ne_top hC_ne hconc_le
  rw [ENNReal.toReal_ofReal hnum_nn, ENNReal.toReal_ofReal hden_nn] at hconc
  have hnum_le : num ≤ C_act * U :=
    hconc.trans (mul_le_mul_of_nonneg_left (hloss h) ENNReal.toReal_nonneg)
  have hpt : ∀ s : S, (if α ≤ QStar h.1 s (πStar h.1 s) - QStar h.1 s (hpi h.1 s)
      then (1 : ℝ) else 0) ≤ ((Fintype.card A : ℝ) / α ^ 2) * ((1 / (Fintype.card A : ℝ)) *
      ∑ a₁ : A, actionAdvLoss (fhOptAdv H PStar rStep h.1) (AhHat h) s (πStar h.1 s) a₁) := by
    intro s; split_ifs with hgap
    · have hg : AhHat h s (πStar h.1 s) ≤ AhHat h s (hpi h.1 s) :=
        (isGreedyAdvPolicy_iff AhHat hpi).mp hgreedy h s (πStar h.1 s)
      have hdiff_ge : α ≤ fhOptAdv H PStar rStep h.1 s (πStar h.1 s) -
          fhOptAdv H PStar rStep h.1 s (hpi h.1 s) - AhHat h s (πStar h.1 s) +
          AhHat h s (hpi h.1 s) := by
        simp only [fhOptAdv_apply, QStar] at *; linarith
      have hsq : α ^ 2 ≤ actionAdvLoss (fhOptAdv H PStar rStep h.1) (AhHat h) s
          (πStar h.1 s) (hpi h.1 s) := by
        rw [actionAdvLoss_apply]; exact pow_le_pow_left₀ hα.le hdiff_ge 2
      have hsum_ge : α ^ 2 ≤ ∑ a₁ : A,
          actionAdvLoss (fhOptAdv H PStar rStep h.1) (AhHat h) s (πStar h.1 s) a₁ :=
        hsq.trans (Finset.single_le_sum (fun b _ ↦
          actionAdvLoss_nonneg (fhOptAdv H PStar rStep h.1) (AhHat h) s (πStar h.1 s) b)
          (Finset.mem_univ (hpi h.1 s)))
      calc (1 : ℝ) = ((Fintype.card A : ℝ) / α ^ 2) * ((1 / (Fintype.card A : ℝ)) * α ^ 2) := by
            field_simp [hA_pos.ne', hα.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_ge (by positivity)) (by positivity)
    · exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ actionAdvLoss_nonneg ..))
  have hsum : ∑ s : S, (fhStateVisitationPMF H PStar πStar.toHistoryPolicy h s).toReal *
      (if α ≤ QStar h.1 s (πStar h.1 s) - QStar h.1 s (hpi h.1 s) then 1 else 0) ≤
      ((Fintype.card A : ℝ) / α ^ 2) * num := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ ↦
      (mul_le_mul_of_nonneg_left (hpt s) ENNReal.toReal_nonneg).trans_eq (by ring)
  exact hsum.trans ((mul_le_mul_of_nonneg_left hnum_le (by positivity)).trans_eq (by ring))

private lemma action_subopt_of_adv_loss_le {S : Type u} {A : Type v} {H : ℕ}
    [Fintype S] [Fintype A] [Nonempty A] (μ : Fin H → PMF S) (μ₀ μ₁ : Fin H → S → PMF A)
    (PStar : FhTransition S A) (rStep : ℕ → S → A → ℝ) (𝒢Ah : Fin H → Set (S → A → ℝ))
    {rMax α₀ β : ℝ}
    (hbound : ∀ τ : Fin H → S × A,
      0 ≤ fhAdditiveReward H rStep τ ∧ fhAdditiveReward H rStep τ ≤ rMax)
    (hUniq : ∀ h : Fin H, ∀ s : S, 0 < (fhStateVisitationPMF H PStar
        (fhOptPolicy H PStar rStep).toHistoryPolicy h s).toReal →
      ∀ a ≠ fhOptPolicy H PStar rStep h.1 s,
        fhOptQ H PStar rStep h.1 s a < fhOptV H PStar rStep h.1 s)
    (hSoft : HasSoftMargin H PStar (fhOptPolicy H PStar rStep) (fhOptQ H PStar rStep) α₀ β)
    (hC_ne : actionConc H PStar (fhOptPolicy H PStar rStep)
      (fhOptAdv H PStar rStep) 𝒢Ah μ μ₀ μ₁ ≠ ⊤)
    {AhHat : Fin H → S → A → ℝ} (hAhHat : ∀ h : Fin H, AhHat h ∈ 𝒢Ah h)
    {hpi : FhDetMarkovPolicy S A} (hgreedy : IsGreedyAdvPolicy AhHat hpi)
    {U : ℝ} (hloss : ∀ h : Fin H, ∑ s : S, (μ h s).toReal * ∑ a₀ : A, (μ₀ h s a₀).toReal *
      ∑ a₁ : A, (μ₁ h s a₁).toReal *
        actionAdvLoss (fhOptAdv H PStar rStep h.1) (AhHat h) s a₀ a₁ ≤ U)
    {α : ℝ} (hα : 0 < α) :
    let C_act := (actionConc H PStar (fhOptPolicy H PStar rStep)
      (fhOptAdv H PStar rStep) 𝒢Ah μ μ₀ μ₁).toReal
    fhTrajValue H (fhAdditiveReward H rStep) PStar
        (fhOptPolicy H PStar rStep).toHistoryPolicy -
      fhTrajValue H (fhAdditiveReward H rStep) PStar hpi.toHistoryPolicy ≤
      rMax * (H : ℝ) * (Fintype.card A : ℝ) * ((α / α₀) ^ β + C_act * U / α ^ 2) := by
  intro C_act
  obtain ⟨τ₀, _⟩ :=
    (fhTrajPMF H PStar (fhOptPolicy H PStar rStep).toHistoryPolicy).support_nonempty
  have hrMax : 0 ≤ rMax := (hbound τ₀).1.trans (hbound τ₀).2
  have hsub := fhTrajValue_sub_le_sum_reach_subopt H PStar rStep (fhOptPolicy H PStar rStep) hpi
    rMax (fhMarkovV_fhOptPolicy_eq H PStar rStep) hUniq hbound
  refine hsub.trans ?_
  have hstage : ∀ h : Fin H, ∑ s : S, (fhStateVisitationPMF H PStar
      (fhOptPolicy H PStar rStep).toHistoryPolicy h s).toReal *
      (if fhOptQ H PStar rStep h.1 s (hpi h.1 s) <
          fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) then 1 else 0) ≤
      (Fintype.card A : ℝ) * ((α / α₀) ^ β + C_act * U / α ^ 2) := fun h ↦ by
    have hsplit : ∀ s : S, (if fhOptQ H PStar rStep h.1 s (hpi h.1 s) <
          fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) then (1 : ℝ) else 0) ≤
        (∑ a : A, if 0 < |fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) -
            fhOptQ H PStar rStep h.1 s a| ∧
            |fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) -
            fhOptQ H PStar rStep h.1 s a| < α then 1 else 0) +
        (if α ≤ fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) -
            fhOptQ H PStar rStep h.1 s (hpi h.1 s) then 1 else 0) := fun s ↦ by
      split_ifs with hlt hge
      · exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
          le_rfl
      · refine le_add_of_le_of_nonneg ?_ le_rfl
        have hpos : 0 < |fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) -
            fhOptQ H PStar rStep h.1 s (hpi h.1 s)| := abs_pos.mpr (sub_ne_zero.mpr hlt.ne')
        have hlt_a : |fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) -
            fhOptQ H PStar rStep h.1 s (hpi h.1 s)| < α := by
          rw [abs_of_pos (sub_pos.mpr hlt)]; exact not_le.mp hge
        have h1 : (if 0 < |fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) -
              fhOptQ H PStar rStep h.1 s (hpi h.1 s)| ∧
              |fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) -
              fhOptQ H PStar rStep h.1 s (hpi h.1 s)| < α then (1 : ℝ) else 0) = 1 :=
          ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hpos, hlt_a⟩ hc
        exact h1.symm.trans_le (Finset.single_le_sum (f := fun a : A ↦
          if 0 < |fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) -
              fhOptQ H PStar rStep h.1 s a| ∧
              |fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) -
              fhOptQ H PStar rStep h.1 s a| < α then (1 : ℝ) else 0)
          (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ (hpi h.1 s)))
      · positivity
      · exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) le_rfl
    have hsum1 : ∑ s : S, (fhStateVisitationPMF H PStar
        (fhOptPolicy H PStar rStep).toHistoryPolicy h s).toReal *
        (if fhOptQ H PStar rStep h.1 s (hpi h.1 s) <
            fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) then 1 else 0) ≤
        (∑ a : A, ∑ s : S, (fhStateVisitationPMF H PStar
          (fhOptPolicy H PStar rStep).toHistoryPolicy h s).toReal *
          (if 0 < |fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) -
              fhOptQ H PStar rStep h.1 s a| ∧
              |fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) -
              fhOptQ H PStar rStep h.1 s a| < α then 1 else 0)) +
        ∑ s : S, (fhStateVisitationPMF H PStar
          (fhOptPolicy H PStar rStep).toHistoryPolicy h s).toReal *
          (if α ≤ fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) -
              fhOptQ H PStar rStep h.1 s (hpi h.1 s) then 1 else 0) := by
      calc _ ≤ ∑ s : S, (fhStateVisitationPMF H PStar
            (fhOptPolicy H PStar rStep).toHistoryPolicy h s).toReal *
            ((∑ a : A, if 0 < |fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) -
                fhOptQ H PStar rStep h.1 s a| ∧
                |fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) -
                fhOptQ H PStar rStep h.1 s a| < α then 1 else 0) +
              (if α ≤ fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) -
                  fhOptQ H PStar rStep h.1 s (hpi h.1 s) then 1 else 0)) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hsplit s) ENNReal.toReal_nonneg
        _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
          exact Finset.sum_comm
    have hsoft_bd : ∑ a : A, ∑ s : S, (fhStateVisitationPMF H PStar
        (fhOptPolicy H PStar rStep).toHistoryPolicy h s).toReal *
        (if 0 < |fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) -
            fhOptQ H PStar rStep h.1 s a| ∧
            |fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) -
            fhOptQ H PStar rStep h.1 s a| < α then 1 else 0) ≤
        (Fintype.card A : ℝ) * (α / α₀) ^ β :=
      (Finset.sum_le_sum fun a _ ↦ (hasSoftMargin_iff ..).mp hSoft h a hα).trans_eq
        (by simp [nsmul_eq_mul])
    have hlarge_bd := action_reach_large_gap_le μ μ₀ μ₁ PStar rStep 𝒢Ah hC_ne hAhHat hgreedy hloss
      h hα
    exact hsum1.trans ((add_le_add hsoft_bd hlarge_bd).trans_eq (by dsimp [C_act]; ring))
  have hsum_h : ∑ h : Fin H, ∑ s : S, (fhStateVisitationPMF H PStar
      (fhOptPolicy H PStar rStep).toHistoryPolicy h s).toReal *
      (if fhOptQ H PStar rStep h.1 s (hpi h.1 s) <
          fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) then 1 else 0) ≤
      (H : ℝ) * ((Fintype.card A : ℝ) * ((α / α₀) ^ β + C_act * U / α ^ 2)) :=
    (Finset.sum_le_sum fun h _ ↦ hstage h).trans_eq (by simp [nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left hsum_h hrMax).trans_eq (by ring)

private lemma action_optimize_alpha {gap M α₀ β W : ℝ} (hα₀ : 0 < α₀) (hβ : 0 < β)
    (hW : 0 ≤ W) (hgap : ∀ α : ℝ, 0 < α → gap ≤ M * ((α / α₀) ^ β + W / α ^ 2)) :
    gap ≤ M * ((2 / β) ^ (β / (β + 2)) * (1 + β / 2)) *
      (1 / α₀) ^ (2 * β / (β + 2)) * W ^ (β / (β + 2)) := by
  have hbp : 0 < β + 2 := by linarith
  rcases eq_or_lt_of_le hW with rfl | hWp
  · have hle0 : gap ≤ 0 := by
      by_contra hlt; push Not at hlt
      have hMp : 0 < M := by
        have h1 := hgap 1 zero_lt_one; rw [zero_div, add_zero] at h1
        exact lt_of_not_ge fun hle ↦ by
          nlinarith [Real.rpow_nonneg (div_nonneg zero_le_one hα₀.le) β]
      let α := α₀ * (gap / (2 * M)) ^ (1 / β)
      have hαp : 0 < α := mul_pos hα₀ (Real.rpow_pos_of_pos (div_pos hlt (by positivity)) _)
      have hα_bd := hgap α hαp
      have hr : (α / α₀) ^ β = gap / (2 * M) := by
        dsimp [α]; rw [mul_div_cancel_left₀ _ hα₀.ne',
          ← Real.rpow_mul (div_pos hlt (by positivity)).le, one_div_mul_cancel hβ.ne',
          Real.rpow_one]
      rw [hr, zero_div, add_zero, show M * (gap / (2 * M)) = gap / 2 by field_simp [hMp.ne']]
        at hα_bd
      linarith
    have h0r : (0 : ℝ) ^ (β / (β + 2)) = 0 := Real.zero_rpow (div_pos hβ hbp).ne'
    rw [h0r, mul_zero]; exact hle0
  · let K := (2 / β) * α₀ ^ β * W
    have hKp : 0 < K := by positivity
    let α := K ^ (1 / (β + 2))
    have hαp : 0 < α := Real.rpow_pos_of_pos hKp _
    have hα_pow_b : α ^ β = K ^ (β / (β + 2)) := by
      dsimp [α]; rw [← Real.rpow_mul hKp.le, one_div_mul_eq_div]
    have hα_sq : α ^ 2 = K ^ (2 / (β + 2)) := by
      rw [← Real.rpow_natCast α 2]
      dsimp [α]; rw [← Real.rpow_mul hKp.le]; congr 1; norm_num; ring
    have hK_prod : K ^ (β / (β + 2)) * α ^ 2 = K := by
      rw [hα_sq, ← Real.rpow_add hKp, show β / (β + 2) + 2 / (β + 2) = 1 by
        field_simp [hbp.ne'], Real.rpow_one]
    have hratio : (α / α₀) ^ β = K ^ (β / (β + 2)) / α₀ ^ β := by
      rw [Real.div_rpow hαp.le hα₀.le, hα_pow_b]
    have hW_eq : W / α ^ 2 = (β / 2) * (α / α₀) ^ β := by
      have hα0b : 0 < α₀ ^ β := Real.rpow_pos_of_pos hα₀ β
      rw [hratio, div_eq_iff (pow_ne_zero 2 hαp.ne')]
      calc W = (β / 2) * ((2 / β) * α₀ ^ β * W) / α₀ ^ β := by
              field_simp [hβ.ne', hα0b.ne']
        _ = (β / 2) * K / α₀ ^ β := rfl
        _ = (β / 2) * (K ^ (β / (β + 2)) * α ^ 2) / α₀ ^ β := by nth_rw 1 [← hK_prod]
        _ = (β / 2) * (K ^ (β / (β + 2)) / α₀ ^ β) * α ^ 2 := by ring
    have hK_split : K ^ (β / (β + 2)) / α₀ ^ β = (2 / β) ^ (β / (β + 2)) *
        (1 / α₀) ^ (2 * β / (β + 2)) * W ^ (β / (β + 2)) := by
      have hα_exp : (α₀ ^ β) ^ (β / (β + 2)) / α₀ ^ β = (1 / α₀) ^ (2 * β / (β + 2)) := by
        rw [← Real.rpow_mul hα₀.le, ← Real.rpow_sub hα₀, one_div, Real.inv_rpow hα₀.le,
          ← Real.rpow_neg hα₀.le]
        exact congrArg (α₀ ^ ·) (by field_simp [hbp.ne']; ring)
      dsimp [K]
      rw [Real.mul_rpow (by positivity) hWp.le,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hα₀.le β), ← hα_exp]
      ring
    refine (hgap α hαp).trans ?_
    rw [hW_eq, hratio, hK_split]; exact le_of_eq (by ring)

private lemma action_mle_advLoss_bound {S : Type u} {A : Type v} {H N : ℕ}
    [Fintype S] [Fintype A] [Nonempty A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] (μ : Fin H → PMF S)
    (μ₀ μ₁ : Fin H → S → PMF A) (PStar : FhTransition S A) (rStep : ℕ → S → A → ℝ)
    (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (𝒢Ah : Fin H → Set (S → A → ℝ))
    {bMax cMin δ : ℝ} (hH : 0 < H) (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hcMin : 0 < cMin) (h𝒢Ah : ∀ h : Fin H, fhOptAdv H PStar rStep h.1 ∈ 𝒢Ah h)
    (hbd : ∀ h : Fin H, ∀ Ah ∈ 𝒢Ah h, ∀ s a, |Ah s a| ≤ bMax)
    (hdiff : Differentiable ℝ Φ)
    (hderiv : ∀ x ∈ Set.Icc (-(2 * bMax)) (2 * bMax), cMin ≤ deriv Φ x)
    (hfin : ∀ h : Fin H, condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ)) ≠ ⊤) :
    let N_A := Finset.univ.sup fun h : Fin H ↦
      (condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ))).toNat
    let U := 4 * (1 / cMin) ^ 2 * Real.log (Real.exp 1 * (H : ℝ) * (N_A : ℝ) / δ) / (N : ℝ)
    0 < N_A ∧ 0 ≤ U ∧ ∃ E : Set (ActionDataset S A H N), MeasurableSet E ∧
      1 - δ ≤ (actionDatasetMeasure H N μ μ₀ μ₁ Φ hΦ (fhOptQ H PStar rStep)).real E ∧
      ∀ D ∈ E, ∀ (AhHat : Fin H → S → A → ℝ),
        (∀ h : Fin H, IsAdvMLE Φ hΦ (𝒢Ah h) (D h) (AhHat h)) →
        (∀ h : Fin H, AhHat h ∈ 𝒢Ah h) ∧ ∀ h : Fin H,
          ∑ s : S, (μ h s).toReal * ∑ a₀ : A, (μ₀ h s a₀).toReal *
            ∑ a₁ : A, (μ₁ h s a₁).toReal *
              actionAdvLoss (fhOptAdv H PStar rStep h.1) (AhHat h) s a₀ a₁ ≤ U := by
  intro N_A U
  have h0_pos := action_ng_pos_of_mem Φ hΦ (hfin ⟨0, hH⟩) (h𝒢Ah ⟨0, hH⟩)
  have hNA_pos : 0 < N_A :=
    lt_of_lt_of_le h0_pos (Finset.le_sup (f := fun h : Fin H ↦
      (condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ))).toNat)
      (Finset.mem_univ (⟨0, hH⟩ : Fin H)))
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 * (H : ℝ) * (N_A : ℝ) / δ) := Real.log_nonneg
    ((one_le_div hδ).mpr (by
      have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hH
      have hNA1 : (1 : ℝ) ≤ N_A := Nat.one_le_cast.mpr hNA_pos
      have hHNA : (1 : ℝ) ≤ (H : ℝ) * (N_A : ℝ) := one_le_mul_of_one_le_of_one_le hH1 hNA1
      nlinarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0), hδ1, hHNA]))
  have hU_nn : 0 ≤ U := by dsimp [U]; positivity
  obtain ⟨E, hEm, hEr, _, hEbd⟩ := lem_action_repaired μ μ₀ μ₁ Φ hΦ 𝒢Ah
    (fhOptAdv H PStar rStep) h𝒢Ah hH hN hδ hfin
  rw [actionDatasetMeasure_fhOptAdv_eq_fhOptQ] at hEr
  refine ⟨hNA_pos, hU_nn, E, hEm, hEr, fun D hDE AhHat hmle ↦
    ⟨fun h ↦ ((isAdvMLE_iff ..).mp (hmle h)).1, fun h ↦ ?_⟩⟩
  have hNG_pos := action_ng_pos_of_mem Φ hΦ (hfin h) (h𝒢Ah h)
  have hNG_le : ((condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ))).toNat : ℝ) ≤
      (N_A : ℝ) :=
    Nat.cast_le.mpr (Finset.le_sup (f := fun h : Fin H ↦
      (condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ))).toNat)
      (Finset.mem_univ h))
  have hlog_le : Real.log (Real.exp 1 * (H : ℝ) * ((condBracketingNumber (advPrefClass Φ hΦ
      (𝒢Ah h)) (1 / (N : ℝ))).toNat : ℝ) / δ) ≤
      Real.log (Real.exp 1 * (H : ℝ) * (N_A : ℝ) / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNG_le (by positivity)) hδ.le)
  have htv := hEbd D hDE h (AhHat h) (hmle h)
  have hmvt := sq_diff_adv_le_of_tv (μ h) (μ₀ h) (μ₁ h) Φ hΦ hcMin
    (fun s a ↦ hbd h _ (h𝒢Ah h) s a) (fun s a ↦ hbd h _ ((isAdvMLE_iff ..).mp (hmle h)).1 s a)
    hdiff hderiv
  calc _ ≤ ((1 / cMin) ^ 2 / 4) * ((16 / (N : ℝ)) * Real.log (Real.exp 1 * (H : ℝ) *
        ((condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ))).toNat : ℝ) / δ)) :=
        hmvt.trans (mul_le_mul_of_nonneg_left htv (by positivity))
    _ ≤ ((1 / cMin) ^ 2 / 4) * ((16 / (N : ℝ)) *
        Real.log (Real.exp 1 * (H : ℝ) * (N_A : ℝ) / δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (by positivity))
          (by positivity)
    _ = U := by dsimp [U]; ring

/-- **Repaired action-based comparison theorem (`action.tex:111–118`, `thm:action`)** under
soft-margin and MVT inversion on `[-2 * bMax, 2 * bMax]`: with probability at least `1 - δ`, a
greedy policy `hpi` for any empirical advantage MLE `AhHat` satisfies the `O((C_act *
log(e H N_A / δ) / N) ^ (β / (β + 2)))` suboptimality bound with
`(2 / β) ^ (β / (β + 2)) * (1 + β / 2)` prefactor and `rMax * H * |A|`. Uses standard Lean axioms
only. -/
theorem thm_action_repaired {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    [Nonempty A] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Fin H → PMF S) (μ₀ μ₁ : Fin H → S → PMF A)
    (PStar : FhTransition S A) (rStep : ℕ → S → A → ℝ) (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (𝒢Ah : Fin H → Set (S → A → ℝ))
    {rMax bMax cMin α₀ β δ : ℝ} (hH : 0 < H) (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hcMin : 0 < cMin) (hα₀ : 0 < α₀) (hβ : 0 < β)
    (hbound : ∀ τ : Fin H → S × A,
      0 ≤ fhAdditiveReward H rStep τ ∧ fhAdditiveReward H rStep τ ≤ rMax)
    (hUniq : ∀ h : Fin H, ∀ s : S, 0 < (fhStateVisitationPMF H PStar
        (fhOptPolicy H PStar rStep).toHistoryPolicy h s).toReal →
      ∀ a ≠ fhOptPolicy H PStar rStep h.1 s,
        fhOptQ H PStar rStep h.1 s a < fhOptV H PStar rStep h.1 s)
    (hSoft : HasSoftMargin H PStar (fhOptPolicy H PStar rStep) (fhOptQ H PStar rStep) α₀ β)
    (h𝒢Ah : ∀ h : Fin H, fhOptAdv H PStar rStep h.1 ∈ 𝒢Ah h)
    (hbd : ∀ h : Fin H, ∀ Ah ∈ 𝒢Ah h, ∀ s a, |Ah s a| ≤ bMax)
    (hdiff : Differentiable ℝ Φ)
    (hderiv : ∀ x ∈ Set.Icc (-(2 * bMax)) (2 * bMax), cMin ≤ deriv Φ x)
    (hC_ne : actionConc H PStar (fhOptPolicy H PStar rStep)
      (fhOptAdv H PStar rStep) 𝒢Ah μ μ₀ μ₁ ≠ ⊤)
    (hfin : ∀ h : Fin H, condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ)) ≠ ⊤) :
    let N_A := Finset.univ.sup fun h : Fin H ↦
      (condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ))).toNat
    let C_act := (actionConc H PStar (fhOptPolicy H PStar rStep)
      (fhOptAdv H PStar rStep) 𝒢Ah μ μ₀ μ₁).toReal
    ∃ E : Set (ActionDataset S A H N), MeasurableSet E ∧
      1 - δ ≤ (actionDatasetMeasure H N μ μ₀ μ₁ Φ hΦ (fhOptQ H PStar rStep)).real E ∧
      ∀ D ∈ E, ∀ (AhHat : Fin H → S → A → ℝ) (hpi : FhDetMarkovPolicy S A),
        (∀ h : Fin H, IsAdvMLE Φ hΦ (𝒢Ah h) (D h) (AhHat h)) →
        IsGreedyAdvPolicy AhHat hpi →
        fhTrajValue H (fhAdditiveReward H rStep) PStar
            (fhOptPolicy H PStar rStep).toHistoryPolicy -
          fhTrajValue H (fhAdditiveReward H rStep) PStar hpi.toHistoryPolicy ≤
          rMax * (H : ℝ) * (Fintype.card A : ℝ) * ((2 / β) ^ (β / (β + 2)) * (1 + β / 2)) *
            (1 / α₀) ^ (2 * β / (β + 2)) * (4 * (1 / cMin) ^ 2 * C_act *
              Real.log (Real.exp 1 * (H : ℝ) * (N_A : ℝ) / δ) / (N : ℝ)) ^ (β / (β + 2)) := by
  intro N_A C_act
  obtain ⟨_, hU_nn, E, hEm, hEr, hEbd⟩ := action_mle_advLoss_bound μ μ₀ μ₁ PStar rStep Φ hΦ 𝒢Ah
    hH hN hδ hδ1 hcMin h𝒢Ah hbd hdiff hderiv hfin
  obtain ⟨τ₀, _⟩ :=
    (fhTrajPMF H PStar (fhOptPolicy H PStar rStep).toHistoryPolicy).support_nonempty
  have hrMax : 0 ≤ rMax := (hbound τ₀).1.trans (hbound τ₀).2
  refine ⟨E, hEm, hEr, fun D hDE AhHat hpi hmle hgreedy ↦ ?_⟩
  obtain ⟨hmem, hloss⟩ := hEbd D hDE AhHat hmle
  refine (action_optimize_alpha hα₀ hβ
    (mul_nonneg ENNReal.toReal_nonneg hU_nn) fun α hα ↦
      action_subopt_of_adv_loss_le μ μ₀ μ₁ PStar rStep 𝒢Ah hbound hUniq hSoft hC_ne hmem hgreedy
        hloss hα).trans_eq ?_
  dsimp [N_A, C_act]; ring_nf

/-- **Hard-margin specialization of `thm_action_repaired`**: under `HasHardMargin ... α₀`,
setting `α = α₀` avoids the `β` optimization and yields the `O(1 / (α₀^2 * N))` suboptimality
bound. Uses standard Lean axioms only. -/
theorem thm_action_hard_margin {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    [Nonempty A] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Fin H → PMF S) (μ₀ μ₁ : Fin H → S → PMF A)
    (PStar : FhTransition S A) (rStep : ℕ → S → A → ℝ) (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (𝒢Ah : Fin H → Set (S → A → ℝ))
    {rMax bMax cMin α₀ δ : ℝ} (hH : 0 < H) (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hcMin : 0 < cMin) (hα₀ : 0 < α₀)
    (hbound : ∀ τ : Fin H → S × A,
      0 ≤ fhAdditiveReward H rStep τ ∧ fhAdditiveReward H rStep τ ≤ rMax)
    (hUniq : ∀ h : Fin H, ∀ s : S, 0 < (fhStateVisitationPMF H PStar
        (fhOptPolicy H PStar rStep).toHistoryPolicy h s).toReal →
      ∀ a ≠ fhOptPolicy H PStar rStep h.1 s,
        fhOptQ H PStar rStep h.1 s a < fhOptV H PStar rStep h.1 s)
    (hHard : HasHardMargin H PStar (fhOptPolicy H PStar rStep) (fhOptQ H PStar rStep) α₀)
    (h𝒢Ah : ∀ h : Fin H, fhOptAdv H PStar rStep h.1 ∈ 𝒢Ah h)
    (hbd : ∀ h : Fin H, ∀ Ah ∈ 𝒢Ah h, ∀ s a, |Ah s a| ≤ bMax)
    (hdiff : Differentiable ℝ Φ)
    (hderiv : ∀ x ∈ Set.Icc (-(2 * bMax)) (2 * bMax), cMin ≤ deriv Φ x)
    (hC_ne : actionConc H PStar (fhOptPolicy H PStar rStep)
      (fhOptAdv H PStar rStep) 𝒢Ah μ μ₀ μ₁ ≠ ⊤)
    (hfin : ∀ h : Fin H, condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ)) ≠ ⊤) :
    let C_act := (actionConc H PStar (fhOptPolicy H PStar rStep)
      (fhOptAdv H PStar rStep) 𝒢Ah μ μ₀ μ₁).toReal
    let N_A := Finset.univ.sup fun h : Fin H ↦
      (condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ))).toNat
    ∃ E : Set (ActionDataset S A H N), MeasurableSet E ∧
      1 - δ ≤ (actionDatasetMeasure H N μ μ₀ μ₁ Φ hΦ (fhOptQ H PStar rStep)).real E ∧
      ∀ D ∈ E, ∀ AhHat hpi, (∀ h : Fin H, IsAdvMLE Φ hΦ (𝒢Ah h) (D h) (AhHat h)) →
        IsGreedyAdvPolicy AhHat hpi →
        fhTrajValue H (fhAdditiveReward H rStep) PStar
            (fhOptPolicy H PStar rStep).toHistoryPolicy -
          fhTrajValue H (fhAdditiveReward H rStep) PStar hpi.toHistoryPolicy ≤
          rMax * (H : ℝ) * (Fintype.card A : ℝ) * (4 * (1 / cMin) ^ 2 * C_act *
            Real.log (Real.exp 1 * (H : ℝ) * (N_A : ℝ) / δ) / (α₀ ^ 2 * (N : ℝ))) := by
  intro C_act N_A
  obtain ⟨_, _, E, hEm, hEr, hEbd⟩ := action_mle_advLoss_bound μ μ₀ μ₁ PStar rStep Φ hΦ 𝒢Ah
    hH hN hδ hδ1 hcMin h𝒢Ah hbd hdiff hderiv hfin
  obtain ⟨τ₀, _⟩ :=
    (fhTrajPMF H PStar (fhOptPolicy H PStar rStep).toHistoryPolicy).support_nonempty
  have hrMax : 0 ≤ rMax := (hbound τ₀).1.trans (hbound τ₀).2
  refine ⟨E, hEm, hEr, fun D hDE AhHat hpi hmle hgreedy ↦ ?_⟩
  obtain ⟨hmem, hloss⟩ := hEbd D hDE AhHat hmle
  have hsub := fhTrajValue_sub_le_sum_reach_subopt H PStar rStep (fhOptPolicy H PStar rStep) hpi
    rMax (fhMarkovV_fhOptPolicy_eq H PStar rStep) hUniq hbound
  have hstage : ∀ h : Fin H, ∑ s : S, (fhStateVisitationPMF H PStar
      (fhOptPolicy H PStar rStep).toHistoryPolicy h s).toReal *
      (if fhOptQ H PStar rStep h.1 s (hpi h.1 s) <
          fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) then 1 else 0) ≤
      (Fintype.card A : ℝ) * C_act * (4 * (1 / cMin) ^ 2 *
        Real.log (Real.exp 1 * (H : ℝ) * (N_A : ℝ) / δ) / (N : ℝ)) / α₀ ^ 2 := fun h ↦ by
    have hpt : ∑ s : S, (fhStateVisitationPMF H PStar
        (fhOptPolicy H PStar rStep).toHistoryPolicy h s).toReal *
        (if fhOptQ H PStar rStep h.1 s (hpi h.1 s) <
            fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) then 1 else 0) ≤
        ∑ s : S, (fhStateVisitationPMF H PStar
          (fhOptPolicy H PStar rStep).toHistoryPolicy h s).toReal *
          (if α₀ ≤ fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) -
              fhOptQ H PStar rStep h.1 s (hpi h.1 s) then 1 else 0) :=
      Finset.sum_le_sum fun s _ ↦ if h0 : (fhStateVisitationPMF H PStar
          (fhOptPolicy H PStar rStep).toHistoryPolicy h s).toReal = 0 then by simp [h0] else by
        have hvp := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
        refine mul_le_mul_of_nonneg_left ?_ hvp.le
        split_ifs with hlt hge
        · rfl
        · have hpos : 0 < |fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) -
              fhOptQ H PStar rStep h.1 s (hpi h.1 s)| := abs_pos.mpr (sub_ne_zero.mpr hlt.ne')
          have hm := (hasHardMargin_iff ..).mp hHard h s (hpi h.1 s) hvp hpos
          rw [abs_of_pos (sub_pos.mpr hlt)] at hm; exact absurd hm hge
        · exact zero_le_one
        · rfl
    exact hpt.trans (action_reach_large_gap_le μ μ₀ μ₁ PStar rStep 𝒢Ah hC_ne hmem hgreedy hloss
      h hα₀)
  have hsum_h : ∑ h : Fin H, ∑ s : S, (fhStateVisitationPMF H PStar
      (fhOptPolicy H PStar rStep).toHistoryPolicy h s).toReal *
      (if fhOptQ H PStar rStep h.1 s (hpi h.1 s) <
          fhOptQ H PStar rStep h.1 s (fhOptPolicy H PStar rStep h.1 s) then 1 else 0) ≤
      (H : ℝ) * ((Fintype.card A : ℝ) * C_act * (4 * (1 / cMin) ^ 2 *
        Real.log (Real.exp 1 * (H : ℝ) * (N_A : ℝ) / δ) / (N : ℝ)) / α₀ ^ 2) :=
    (Finset.sum_le_sum fun h _ ↦ hstage h).trans_eq (by simp [nsmul_eq_mul])
  exact hsub.trans ((mul_le_mul_of_nonneg_left hsum_h hrMax).trans_eq (by
    dsimp [C_act, N_A]; ring))

/-- **Specialization of `thm_action_repaired` for `δ ∈ (0, 1 / 2]`**: replaces
`Real.log (Real.exp 1 * H * N_A / δ)` by `3 * Real.log (H * N_A / δ)`, yielding constant `12`
inside the `(β / (β + 2))` power. Uses standard Lean axioms only. -/
theorem thm_action_of_le_half {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    [Nonempty A] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Fin H → PMF S) (μ₀ μ₁ : Fin H → S → PMF A)
    (PStar : FhTransition S A) (rStep : ℕ → S → A → ℝ) (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (𝒢Ah : Fin H → Set (S → A → ℝ))
    {rMax bMax cMin α₀ β δ : ℝ} (hH : 0 < H) (hN : 0 < N) (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hcMin : 0 < cMin) (hα₀ : 0 < α₀) (hβ : 0 < β)
    (hbound : ∀ τ : Fin H → S × A,
      0 ≤ fhAdditiveReward H rStep τ ∧ fhAdditiveReward H rStep τ ≤ rMax)
    (hUniq : ∀ h : Fin H, ∀ s : S, 0 < (fhStateVisitationPMF H PStar
        (fhOptPolicy H PStar rStep).toHistoryPolicy h s).toReal →
      ∀ a ≠ fhOptPolicy H PStar rStep h.1 s,
        fhOptQ H PStar rStep h.1 s a < fhOptV H PStar rStep h.1 s)
    (hSoft : HasSoftMargin H PStar (fhOptPolicy H PStar rStep) (fhOptQ H PStar rStep) α₀ β)
    (h𝒢Ah : ∀ h : Fin H, fhOptAdv H PStar rStep h.1 ∈ 𝒢Ah h)
    (hbd : ∀ h : Fin H, ∀ Ah ∈ 𝒢Ah h, ∀ s a, |Ah s a| ≤ bMax)
    (hC_ne : actionConc H PStar (fhOptPolicy H PStar rStep)
      (fhOptAdv H PStar rStep) 𝒢Ah μ μ₀ μ₁ ≠ ⊤)
    (hdiff : Differentiable ℝ Φ)
    (hderiv : ∀ x ∈ Set.Icc (-(2 * bMax)) (2 * bMax), cMin ≤ deriv Φ x)
    (hfin : ∀ h : Fin H, condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ)) ≠ ⊤) :
    ∃ E : Set (ActionDataset S A H N), MeasurableSet E ∧
      1 - δ ≤ (actionDatasetMeasure H N μ μ₀ μ₁ Φ hΦ (fhOptQ H PStar rStep)).real E ∧
      ∀ D ∈ E, ∀ AhHat hpi,
        (∀ h : Fin H, IsAdvMLE Φ hΦ (𝒢Ah h) (D h) (AhHat h)) →
        IsGreedyAdvPolicy AhHat hpi →
        let N_A := Finset.univ.sup fun h : Fin H ↦
          (condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ))).toNat
        let C_act := (actionConc H PStar (fhOptPolicy H PStar rStep)
          (fhOptAdv H PStar rStep) 𝒢Ah μ μ₀ μ₁).toReal
        fhTrajValue H (fhAdditiveReward H rStep) PStar
            (fhOptPolicy H PStar rStep).toHistoryPolicy -
          fhTrajValue H (fhAdditiveReward H rStep) PStar hpi.toHistoryPolicy ≤
          rMax * (H : ℝ) * (Fintype.card A : ℝ) * ((2 / β) ^ (β / (β + 2)) * (1 + β / 2)) *
            (1 / α₀) ^ (2 * β / (β + 2)) * (12 * (1 / cMin) ^ 2 * C_act *
              Real.log ((H : ℝ) * (N_A : ℝ) / δ) / (N : ℝ)) ^ (β / (β + 2)) := by
  let N_A := Finset.univ.sup fun h : Fin H ↦
    (condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ))).toNat
  let C_act := (actionConc H PStar (fhOptPolicy H PStar rStep)
    (fhOptAdv H PStar rStep) 𝒢Ah μ μ₀ μ₁).toReal
  obtain ⟨E, hEm, hEr, hEbd⟩ := thm_action_repaired μ μ₀ μ₁ PStar rStep Φ hΦ 𝒢Ah hH hN hδ
    (hδ_half.trans (by norm_num)) hcMin hα₀ hβ hbound hUniq hSoft h𝒢Ah hbd hdiff hderiv hC_ne hfin
  have h0_pos := action_ng_pos_of_mem Φ hΦ (hfin ⟨0, hH⟩) (h𝒢Ah ⟨0, hH⟩)
  have hNA_pos : 0 < N_A := lt_of_lt_of_le h0_pos
    (Finset.le_sup (f := fun h : Fin H ↦
      (condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (N : ℝ))).toNat)
      (Finset.mem_univ (⟨0, hH⟩ : Fin H)))
  have hlog_le := action_log_exp_le_three_log hH hNA_pos hδ hδ_half
  have hC_nn : 0 ≤ C_act := ENNReal.toReal_nonneg
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 * (H : ℝ) * (N_A : ℝ) / δ) := Real.log_nonneg
    ((one_le_div hδ).mpr (by
      have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hH
      have hNA1 : (1 : ℝ) ≤ N_A := Nat.one_le_cast.mpr hNA_pos
      have hHNA : (1 : ℝ) ≤ (H : ℝ) * (N_A : ℝ) := one_le_mul_of_one_le_of_one_le hH1 hNA1
      nlinarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0), hδ_half, hHNA]))
  obtain ⟨τ₀, _⟩ :=
    (fhTrajPMF H PStar (fhOptPolicy H PStar rStep).toHistoryPolicy).support_nonempty
  have hrMax : 0 ≤ rMax := (hbound τ₀).1.trans (hbound τ₀).2
  refine ⟨E, hEm, hEr, fun D hDE AhHat hpi hmle hgreedy ↦ (hEbd D hDE AhHat hpi hmle hgreedy).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
      (by positivity))⟩
  have hmul := mul_le_mul_of_nonneg_left hlog_le
    (div_nonneg (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (1 / cMin) ^ 2) hC_nn)
      (by norm_num : (0 : ℝ) ≤ 4)) (Nat.cast_nonneg N))
  exact (le_of_eq (by dsimp [N_A, C_act]; ring)).trans
    (hmul.trans_eq (by dsimp [N_A, C_act]; ring))

private def actWitUnifBool : PMF Bool :=
  PMF.ofFintype (fun _ ↦ (1 / 2 : ℝ≥0∞)) (by rw [Fintype.sum_bool]; exact ENNReal.add_halves 1)

private lemma actWitUnifBool_apply (b : Bool) : actWitUnifBool b = 1 / 2 := rfl

private lemma actWit_sigmoid_deriv {x : ℝ} (hx : x ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) :
    (1 / 16 : ℝ) ≤ deriv Real.sigmoid x := by
  have hexp := (Real.exp_le_exp.mpr (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_lt Real.exp_one_lt_d9
  have hlo : (1 / 4 : ℝ) < Real.sigmoid (-(1 / 4 : ℝ)) := by
    rw [Real.sigmoid_def, neg_neg, inv_eq_one_div, lt_div_iff₀ (by positivity)]; linarith
  have hhi : Real.sigmoid (1 / 4 : ℝ) < 3 / 4 := by linarith [hlo, Real.sigmoid_neg (1 / 4 : ℝ)]
  rw [Real.deriv_sigmoid]
  nlinarith [hlo.le.trans (Real.sigmoid_monotone hx.1), (Real.sigmoid_monotone hx.2).trans hhi.le]

private lemma actWit_opt (PStar : FhTransition Bool Bool) (rStep : ℕ → Bool → Bool → ℝ)
    (hP : PStar = ⟨PMF.pure false, fun _ _ a ↦ PMF.pure a⟩)
    (hr : rStep = fun _ _ a ↦ if a then (1 / 8 : ℝ) else 0) (s a : Bool) :
    (fhOptQ 2 PStar rStep 1 s a = if a then 1 / 8 else 0) ∧
    (fhOptV 2 PStar rStep 1 s = 1 / 8) ∧
    (fhOptPolicy 2 PStar rStep 1 s = true) ∧
    (fhOptAdv 2 PStar rStep 1 s a = if a then 0 else -(1 / 8)) ∧
    (fhOptQ 2 PStar rStep 0 s a = if a then 1 / 4 else 1 / 8) ∧
    (fhOptV 2 PStar rStep 0 s = 1 / 4) ∧
    (fhOptPolicy 2 PStar rStep 0 s = true) ∧
    (fhOptAdv 2 PStar rStep 0 s a = if a then 0 else -(1 / 8)) := by
  subst hP; subst hr
  let P0 : FhTransition Bool Bool := ⟨PMF.pure false, fun _ _ a ↦ PMF.pure a⟩
  let r0 : ℕ → Bool → Bool → ℝ := fun _ _ a ↦ if a then (1 / 8 : ℝ) else 0
  have hQ1 (s' b : Bool) : fhOptQ 2 P0 r0 1 s' b = if b then 1 / 8 else 0 := by
    rw [fhOptQ_eq]; simp [r0]
  have hV1 (s' : Bool) : fhOptV 2 P0 r0 1 s' = 1 / 8 := by
    rw [fhOptV_step 2 _ _ (by decide)]
    exact le_antisymm (Finset.sup'_le _ _ fun b _ ↦ by rw [hQ1]; cases b <;> norm_num)
      ((hQ1 s' true).symm.trans_le (Finset.le_sup' (fun b : Bool ↦ fhOptQ 2 P0 r0 1 s' b)
        (Finset.mem_univ true)))
  have hP1 : fhOptPolicy 2 P0 r0 1 s = true := by
    have h := fhOptQ_fhOptPolicy_eq_fhOptV 2 P0 r0 (by decide : 1 < 2) s
    rw [hQ1, hV1] at h; cases hp : fhOptPolicy 2 P0 r0 1 s <;> [norm_num [hp] at h; rfl]
  have hQ0 (b : Bool) : fhOptQ 2 P0 r0 0 s b = if b then 1 / 4 else 1 / 8 := by
    rw [fhOptQ_eq, Finset.sum_eq_single b (fun _ _ h ↦ by simp [P0, h]) (by simp)]
    simp only [r0, P0, PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hV1 b]
    cases b <;> norm_num
  have hV0 : fhOptV 2 P0 r0 0 s = 1 / 4 := by
    rw [fhOptV_step 2 _ _ (by decide)]
    exact le_antisymm (Finset.sup'_le _ _ fun b _ ↦ by rw [hQ0]; cases b <;> norm_num)
      ((hQ0 true).symm.trans_le (Finset.le_sup' (fun b : Bool ↦ fhOptQ 2 P0 r0 0 s b)
        (Finset.mem_univ true)))
  have hP0 : fhOptPolicy 2 P0 r0 0 s = true := by
    have h := fhOptQ_fhOptPolicy_eq_fhOptV 2 P0 r0 (by decide : 0 < 2) s
    rw [hQ0, hV0] at h; cases hp : fhOptPolicy 2 P0 r0 0 s <;> [norm_num [hp] at h; rfl]
  refine ⟨hQ1 s a, hV1 s, hP1, ?_, hQ0 a, hV0, hP0, ?_⟩ <;>
    [rw [fhOptAdv_apply, hQ1 s a, hV1 s]; rw [fhOptAdv_apply, hQ0 a, hV0]] <;>
    cases a <;> norm_num

/-- Joint non-vacuity witness showing that all standing hypotheses of `thm_action_repaired` and
`thm_action_hard_margin` hold simultaneously on a nontrivial `H = 2` MDP (`S = Bool, A = Bool,
N = 1, δ = 1/2, rMax = 1/4, bMax = 1/8, cMin = 1/16, α₀ = 1/8, β = 2`) with strictly positive
`actionConc.toReal = 1`, nonempty good event `E`, MLE attainment, greedy policy extraction, and the
final suboptimality bound. Uses standard Lean axioms only. -/
theorem exists_freehand_action_nonvacuous_witness :
    ∃ (μ : Fin 2 → PMF Bool) (μ₀ μ₁ : Fin 2 → Bool → PMF Bool)
      (PStar : FhTransition Bool Bool) (rStep : ℕ → Bool → Bool → ℝ)
      (𝒢Ah : Fin 2 → Set (Bool → Bool → ℝ)) (AhHat : Fin 2 → Bool → Bool → ℝ)
      (hpi : FhDetMarkovPolicy Bool Bool) (D : ActionDataset Bool Bool 2 1)
      (E : Set (ActionDataset Bool Bool 2 1)),
      let hΦ : ∀ x : ℝ, Real.sigmoid x ∈ Set.Icc (0 : ℝ) 1 :=
        fun x ↦ ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩
      let N_A := Finset.univ.sup fun h : Fin 2 ↦
        (condBracketingNumber (advPrefClass Real.sigmoid hΦ (𝒢Ah h)) (1 / (1 : ℝ))).toNat
      let C_act := (actionConc 2 PStar (fhOptPolicy 2 PStar rStep)
        (fhOptAdv 2 PStar rStep) 𝒢Ah μ μ₀ μ₁).toReal
      (∀ τ : Fin 2 → Bool × Bool,
        0 ≤ fhAdditiveReward 2 rStep τ ∧ fhAdditiveReward 2 rStep τ ≤ 1 / 4) ∧
      (∀ h : Fin 2, ∀ s : Bool, 0 < (fhStateVisitationPMF 2 PStar
          (fhOptPolicy 2 PStar rStep).toHistoryPolicy h s).toReal →
        ∀ a ≠ fhOptPolicy 2 PStar rStep h.1 s,
          fhOptQ 2 PStar rStep h.1 s a < fhOptV 2 PStar rStep h.1 s) ∧
      HasHardMargin 2 PStar (fhOptPolicy 2 PStar rStep) (fhOptQ 2 PStar rStep) (1 / 8) ∧
      HasSoftMargin 2 PStar (fhOptPolicy 2 PStar rStep) (fhOptQ 2 PStar rStep) (1 / 8) 2 ∧
      (∀ h : Fin 2, fhOptAdv 2 PStar rStep h.1 ∈ 𝒢Ah h) ∧
      (∀ h : Fin 2, ∀ Ah ∈ 𝒢Ah h, ∀ s a, |Ah s a| ≤ 1 / 8) ∧
      actionConc 2 PStar (fhOptPolicy 2 PStar rStep) (fhOptAdv 2 PStar rStep) 𝒢Ah μ μ₀ μ₁ ≠ ⊤ ∧
      0 < C_act ∧
      (∀ h : Fin 2,
        condBracketingNumber (advPrefClass Real.sigmoid hΦ (𝒢Ah h)) (1 / (1 : ℝ)) ≠ ⊤) ∧
      MeasurableSet E ∧
      1 - (1 / 2 : ℝ) ≤
        (actionDatasetMeasure 2 1 μ μ₀ μ₁ Real.sigmoid hΦ (fhOptQ 2 PStar rStep)).real E ∧
      D ∈ E ∧ (∀ h : Fin 2, IsAdvMLE Real.sigmoid hΦ (𝒢Ah h) (D h) (AhHat h)) ∧
      IsGreedyAdvPolicy AhHat hpi ∧
      fhTrajValue 2 (fhAdditiveReward 2 rStep) PStar
          (fhOptPolicy 2 PStar rStep).toHistoryPolicy -
        fhTrajValue 2 (fhAdditiveReward 2 rStep) PStar hpi.toHistoryPolicy ≤
        (1 / 4 : ℝ) * (2 : ℝ) * (Fintype.card Bool : ℝ) *
          ((2 / (2 : ℝ)) ^ ((2 : ℝ) / (2 + 2)) * (1 + (2 : ℝ) / 2)) *
          (1 / (1 / 8 : ℝ)) ^ (2 * (2 : ℝ) / (2 + 2)) *
          (4 * (1 / (1 / 16 : ℝ)) ^ 2 * C_act *
            Real.log (Real.exp 1 * (2 : ℝ) * (N_A : ℝ) / (1 / 2)) / (1 : ℝ)) ^
            ((2 : ℝ) / (2 + 2)) := by
  classical
  let hΦ : ∀ x : ℝ, Real.sigmoid x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩
  let PStar : FhTransition Bool Bool := ⟨PMF.pure false, fun _ _ a ↦ PMF.pure a⟩
  let rStep : ℕ → Bool → Bool → ℝ := fun _ _ a ↦ if a then 1 / 8 else 0
  let μ : Fin 2 → PMF Bool := fun h ↦ if h = 0 then PMF.pure false else PMF.pure true
  let μ₀ : Fin 2 → Bool → PMF Bool := fun _ _ ↦ PMF.pure true
  let μ₁ : Fin 2 → Bool → PMF Bool := fun _ _ ↦ actWitUnifBool
  let ABad : Bool → Bool → ℝ := fun _ a ↦ if a then -(1 / 8 : ℝ) else 0
  let 𝒢Ah : Fin 2 → Set (Bool → Bool → ℝ) := fun h ↦ {fhOptAdv 2 PStar rStep h.1, ABad}
  have hopt := fun s a ↦ actWit_opt PStar rStep rfl rfl s a
  have hbound : ∀ τ : Fin 2 → Bool × Bool,
      0 ≤ fhAdditiveReward 2 rStep τ ∧ fhAdditiveReward 2 rStep τ ≤ 1 / 4 := fun τ ↦ by
    simp only [fhAdditiveReward_apply, Fin.sum_univ_two, rStep]
    split_ifs <;> norm_num
  have hUniq : ∀ h : Fin 2, ∀ s : Bool, 0 < (fhStateVisitationPMF 2 PStar
      (fhOptPolicy 2 PStar rStep).toHistoryPolicy h s).toReal →
      ∀ a ≠ fhOptPolicy 2 PStar rStep h.1 s,
        fhOptQ 2 PStar rStep h.1 s a < fhOptV 2 PStar rStep h.1 s := fun h s _ a ha ↦ by
    fin_cases h <;> cases a <;> simp [(hopt s true).2.2.1, (hopt s true).2.2.2.2.2.2.1] at ha
    · norm_num [(hopt s false).2.2.2.2.1, (hopt s true).2.2.2.2.2.1]
    · norm_num [(hopt s false).1, (hopt s true).2.1]
  have hHard : HasHardMargin 2 PStar (fhOptPolicy 2 PStar rStep) (fhOptQ 2 PStar rStep) (1 / 8) :=
    (hasHardMargin_iff ..).mpr fun h s a _ hpos ↦ by
      fin_cases h <;> cases a <;> simp [(hopt s true).2.2.1, (hopt s true).2.2.2.2.2.2.1] at hpos ⊢
      · norm_num [(hopt s true).2.2.2.2.1, (hopt s false).2.2.2.2.1]
      · norm_num [(hopt s true).1, (hopt s false).1]
  have hSoft := hasSoftMargin_of_hasHardMargin 2 PStar (fhOptPolicy 2 PStar rStep)
    (fhOptQ 2 PStar rStep) (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (0 : ℝ) < 2) hHard
  have hbd : ∀ h : Fin 2, ∀ Ah ∈ 𝒢Ah h, ∀ s a, |Ah s a| ≤ 1 / 8 := fun h Ah hAh s a ↦ by
    fin_cases h <;> rcases hAh with rfl | rfl
    · rw [(hopt s a).2.2.2.2.2.2.2]; cases a <;> norm_num
    · dsimp [ABad]; cases a <;> norm_num
    · rw [(hopt s a).2.2.2.1]; cases a <;> norm_num
    · dsimp [ABad]; cases a <;> norm_num
  have hvis : ∀ h : Fin 2, fhStateVisitationPMF 2 PStar
      (fhOptPolicy 2 PStar rStep).toHistoryPolicy h = μ h := fun h ↦ by
    fin_cases h
    · exact fhStateVisitationPMF_zero PStar _ (by decide)
    · have hv0 : fhVisitationPMF 2 PStar
          (fhOptPolicy 2 PStar rStep).toHistoryPolicy ⟨0, by decide⟩ = PMF.pure (false, true) := by
        rw [FhDetMarkovPolicy.toHistoryPolicy_def, fhVisitationPMF_markov,
          fhStateVisitationPMF_zero (H := 2) PStar _ (by decide), PMF.pure_bind]
        simp only [PStar, (hopt false true).2.2.2.2.2.2.1, FhDetMarkovPolicy.toMarkovPolicy_apply]
        exact PMF.pure_map _ _
      change fhStateVisitationPMF 2 PStar (fhOptPolicy 2 PStar rStep).toHistoryPolicy
        ⟨1, by decide⟩ = PMF.pure true
      rw [fhStateVisitationPMF_succ PStar _ (by decide), hv0, PMF.pure_bind]
  have hC_eq : actionConc 2 PStar (fhOptPolicy 2 PStar rStep)
      (fhOptAdv 2 PStar rStep) 𝒢Ah μ μ₀ μ₁ = 1 := by
    rw [actionConc_def]
    have hnd (h : Fin 2) (Ah : Bool → Bool → ℝ) :
        ∑ s : Bool, (fhStateVisitationPMF 2 PStar
            (fhOptPolicy 2 PStar rStep).toHistoryPolicy h s).toReal *
          ((1 / (Fintype.card Bool : ℝ)) * ∑ a₁ : Bool,
            actionAdvLoss (fhOptAdv 2 PStar rStep h.1) Ah s
              (fhOptPolicy 2 PStar rStep h.1 s) a₁) =
        ∑ s : Bool, (μ h s).toReal * ∑ a₀ : Bool, (μ₀ h s a₀).toReal *
          ∑ a₁ : Bool, (μ₁ h s a₁).toReal *
            actionAdvLoss (fhOptAdv 2 PStar rStep h.1) Ah s a₀ a₁ := by
      have hp : ∀ s : Bool, fhOptPolicy 2 PStar rStep h.1 s = true := fun s ↦ by
        fin_cases h <;> [exact (hopt s true).2.2.2.2.2.2.1; exact (hopt s true).2.2.1]
      rw [hvis h]; simp [μ₀, μ₁, hp, actWitUnifBool_apply]
    refine le_antisymm (iSup₂_le fun h Ah ↦ ?_) (le_iSup₂_of_le (0 : Fin 2) ⟨ABad, Or.inr rfl⟩ ?_)
    · rw [hnd h Ah.1]; exact ENNReal.div_le_of_le_mul' (by rw [mul_one])
    · rw [hnd 0 ABad]
      have hpos : 0 < ∑ s : Bool, (μ 0 s).toReal * ∑ a₀ : Bool, (μ₀ 0 s a₀).toReal *
          ∑ a₁ : Bool, (μ₁ 0 s a₁).toReal *
            actionAdvLoss (fhOptAdv 2 PStar rStep (0 : Fin 2).1) ABad s a₀ a₁ := by
        have hval : ∑ s : Bool, (μ 0 s).toReal * ∑ a₀ : Bool, (μ₀ 0 s a₀).toReal *
            ∑ a₁ : Bool, (μ₁ 0 s a₁).toReal *
              actionAdvLoss (fhOptAdv 2 PStar rStep (0 : Fin 2).1) ABad s a₀ a₁ = 1 / 32 := by
          simp_rw [actionAdvLoss_apply, Fin.val_zero, (hopt _ _).2.2.2.2.2.2.2]
          simp [μ, μ₀, μ₁, actWitUnifBool_apply, ABad]
          norm_num
        rw [hval]; norm_num
      rw [ENNReal.div_self (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
  have hC_ne : actionConc 2 PStar (fhOptPolicy 2 PStar rStep)
      (fhOptAdv 2 PStar rStep) 𝒢Ah μ μ₀ μ₁ ≠ ⊤ := by rw [hC_eq]; simp
  have hC_pos : 0 < (actionConc 2 PStar (fhOptPolicy 2 PStar rStep)
      (fhOptAdv 2 PStar rStep) 𝒢Ah μ μ₀ μ₁).toReal := by rw [hC_eq]; simp
  have hfin : ∀ h : Fin 2, condBracketingNumber
      (advPrefClass Real.sigmoid hΦ (𝒢Ah h)) (1 / (1 : ℝ)) ≠ ⊤ := fun h ↦
    ne_top_of_le_ne_top (by decide : (2 : ℕ∞) ≠ ⊤)
      (action_bracketing_pair_le_two Real.sigmoid hΦ _ _ (by norm_num))
  obtain ⟨E, hEm, hEr, hEbd⟩ := thm_action_repaired (N := 1) μ μ₀ μ₁ PStar rStep Real.sigmoid hΦ
    𝒢Ah (by decide) (by decide) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (0 : ℝ) < 2)
    hbound hUniq hSoft (fun _ ↦ Or.inl rfl) hbd
    (fun x ↦ (Real.hasDerivAt_sigmoid x).differentiableAt)
    (fun x hx ↦ actWit_sigmoid_deriv ⟨by linarith [hx.1], by linarith [hx.2]⟩) hC_ne
    (by simpa using hfin)
  obtain ⟨D, hDE⟩ : E.Nonempty := by
    by_contra he; rw [Set.not_nonempty_iff_eq_empty.mp he, measureReal_empty] at hEr; linarith
  have hex : ∀ h : Fin 2, ∃ Ah ∈ ({fhOptAdv 2 PStar rStep h.1, ABad} : Finset (Bool → Bool → ℝ)),
      ∀ A' ∈ ({fhOptAdv 2 PStar rStep h.1, ABad} : Finset (Bool → Bool → ℝ)),
        advLogLik Real.sigmoid hΦ A' (D h) ≤ advLogLik Real.sigmoid hΦ Ah (D h) := fun h ↦
    ({fhOptAdv 2 PStar rStep h.1, ABad} : Finset _).exists_max_image
      (fun Ah ↦ advLogLik Real.sigmoid hΦ Ah (D h)) ⟨ABad, by simp⟩
  choose AhHat hAh_mem hAh_max using hex
  have hmle : ∀ h : Fin 2, IsAdvMLE Real.sigmoid hΦ (𝒢Ah h) (D h) (AhHat h) := fun h ↦
    (isAdvMLE_iff ..).mpr ⟨by simpa [𝒢Ah] using hAh_mem h,
      fun A' hA' ↦ hAh_max h A' (by simpa [𝒢Ah] using hA')⟩
  let hpi : FhDetMarkovPolicy Bool Bool :=
    fun h s ↦ if AhHat ⟨h % 2, by omega⟩ s false ≤ AhHat ⟨h % 2, by omega⟩ s true then true
      else false
  have hgreedy : IsGreedyAdvPolicy AhHat hpi := (isGreedyAdvPolicy_iff ..).mpr fun h s a ↦ by
    dsimp [hpi]
    have hmod : (⟨h.1 % 2, by omega⟩ : Fin 2) = h := Fin.ext (Nat.mod_eq_of_lt h.2)
    rw [hmod]; split_ifs with hle <;> cases a <;> simp [hle]; linarith
  refine ⟨μ, μ₀, μ₁, PStar, rStep, 𝒢Ah, AhHat, hpi, D, E, hbound, hUniq, hHard, hSoft,
    fun _ ↦ Or.inl rfl, hbd, hC_ne, hC_pos, hfin, hEm, hEr, hDE, hmle, hgreedy, ?_⟩
  simpa using hEbd D hDE AhHat hpi hmle hgreedy

end ActionBasedTheorem

end Papers.arxiv_2305_14816

end
end
