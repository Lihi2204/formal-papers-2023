module

public import PaperLib.Statistics.Nonparametric.BracketedMLE
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2305_14816.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Known-Transition FREEHAND Analysis (`known.tex`, `sketch.tex`)

Sample-law bridge, disproofs and repaired deviations for `lem:mle` and `lem:tv`, mean-value
inversion, `FREEHAND` PAC suboptimality guarantees (`thm:main`), concentrability and linear
specializations, and a joint non-vacuity witness for `arXiv:2305.14816v2` (*Provable Offline
Preference-Based Reinforcement Learning*, `CC0-1.0`).

Corresponds to `known.tex` (lines 57–154) and `sketch.tex`.
Literal `log(N_{G_r}(1/N) / δ)` bounds in `lem:mle` and `lem:tv` fail at `N = 1, δ = 1`;
repaired bounds use `2 * exp 1 * N_{G_r}(1/N) / δ` (and `8 / N` in `lem_tv_repaired`).
`thm_main_of_le_half` recovers `known.tex` for `δ ∈ (0, 1 / 2]`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2305_14816

universe u v

/-! ### 1. Sample-Law Identification and Confidence-Set Membership -/

section SampleLawAndConfSet

private lemma nuPair_apply {S : Type u} {A : Type v} {H : ℕ} (μ₀ μ₁ : PMF (Traj S A H))
    (p : Traj S A H × Traj S A H) :
    (μ₀.bind fun τ₀ ↦ μ₁.map fun τ₁ ↦ (τ₀, τ₁)) p = μ₀ p.1 * μ₁ p.2 := by
  classical
  rw [PMF.bind_apply, tsum_eq_single p.1]
  · rw [PMF.map_apply, tsum_eq_single p.2 (fun _ h ↦ by simp [Prod.ext_iff, h.symm])]; simp
  · exact fun _ h ↦ mul_eq_zero_of_right _ (by
      rw [PMF.map_apply]; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [Prod.ext_iff, h.symm])

private lemma integral_nuPair_eq {S : Type u} {A : Type v} {H : ℕ} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ₀ μ₁ : PMF (Traj S A H)) (f : Traj S A H × Traj S A H → ℝ) :
    ∫ p, f p ∂(μ₀.bind fun τ₀ ↦ μ₁.map fun τ₁ ↦ (τ₀, τ₁)).toMeasure =
      ∑ τ₀, ∑ τ₁, (μ₀ τ₀).toReal * (μ₁ τ₁).toReal * f (τ₀, τ₁) := by
  rw [integral_fintype Integrable.of_finite]; simp_rw [Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), smul_eq_mul, nuPair_apply,
    ENNReal.toReal_mul]; rw [Fintype.sum_prod_type]

/-- The conditional sample measure with pair marginal `μ₀ ⊗ μ₁` and binary preference kernel
`prefPairPMF Φ hΦ rStar` coincides with `(trajSamplePMF μ₀ μ₁ Φ hΦ rStar).toMeasure`. -/
theorem trajSamplePMF_toMeasure_eq {S : Type u} {A : Type v} {H : ℕ} [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ₀ μ₁ : PMF (Traj S A H)) (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (rStar : Traj S A H → ℝ) :
    let νPair := μ₀.bind fun τ₀ ↦ μ₁.map fun τ₁ ↦ (τ₀, τ₁)
    condSampleMeasure νPair.toMeasure (prefPairPMF Φ hΦ rStar)
        (fun _ ↦ measurable_of_countable _) = (trajSamplePMF μ₀ μ₁ Φ hΦ rStar).toMeasure := by
  intro νPair; rw [condSampleMeasure_eq_pmf_bind, trajSamplePMF_def]
  exact congrArg PMF.toMeasure
    (congrArg (PMF.bind νPair) (funext fun _ ↦ by rw [prefPairPMF_apply]))

private lemma sum_log_div_eq {S : Type u} {A : Type v} {H N : ℕ} {Φ : ℝ → ℝ}
    {hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1} {D : TrajDataset S A H N} {r₁ r₂ : Traj S A H → ℝ}
    (h₁ : ∀ n : Fin N, 0 < (prefPMF Φ hΦ r₁ (D n).1.1 (D n).1.2 (D n).2).toReal)
    (h₂ : ∀ n : Fin N, 0 < (prefPMF Φ hΦ r₂ (D n).1.1 (D n).1.2 (D n).2).toReal) :
    ∑ n : Fin N, Real.log ((prefPMF Φ hΦ r₁ (D n).1.1 (D n).1.2 (D n).2).toReal /
        (prefPMF Φ hΦ r₂ (D n).1.1 (D n).1.2 (D n).2).toReal) =
      (∑ n : Fin N, Real.log (prefPMF Φ hΦ r₁ (D n).1.1 (D n).1.2 (D n).2).toReal) -
        ∑ n : Fin N, Real.log (prefPMF Φ hΦ r₂ (D n).1.1 (D n).1.2 (D n).2).toReal :=
  by rw [Finset.sum_congr rfl fun n _ ↦ Real.log_div (h₁ n).ne' (h₂ n).ne',
      Finset.sum_sub_distrib]

/-- If `rStar ∈ 𝒢r` assigns positive probability to every observed sample and every positive
reward `r ∈ 𝒢r` satisfies `∑ log(P_r / P_{r*}) ≤ ζ`, then `rStar ∈ rewardConfSet`. -/
theorem mem_rewardConfSet_of_mle_logLik {S : Type u} {A : Type v} {H N : ℕ} {Φ : ℝ → ℝ}
    {hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1} {𝒢r : Set (Traj S A H → ℝ)} {D : TrajDataset S A H N}
    {rHat rStar : Traj S A H → ℝ} {ζ : ℝ} (hrStar : rStar ∈ 𝒢r)
    (hmle : IsRewardMLE Φ hΦ 𝒢r D rHat)
    (hposStar : ∀ n : Fin N, 0 < (prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal)
    (hbound : ∀ r ∈ 𝒢r, (∀ n : Fin N, 0 < (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) →
      ∑ n : Fin N, Real.log ((prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal /
        (prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal) ≤ ζ) :
    rStar ∈ rewardConfSet Φ hΦ 𝒢r D rHat ζ := by
  have hmle' := (isRewardMLE_iff Φ hΦ 𝒢r D rHat).mp hmle
  have hposHat : ∀ n, 0 < (prefPMF Φ hΦ rHat (D n).1.1 (D n).1.2 (D n).2).toReal := by
    by_contra hn; have hle := hmle'.2 rStar hrStar; rw [rewardLogLik_eq_bot hn,
      rewardLogLik_eq_coe hposStar] at hle; exact not_le_of_gt (WithBot.bot_lt_coe _) hle
  have hlog := hbound rHat hmle'.1 hposHat; rw [sum_log_div_eq hposHat hposStar] at hlog
  rw [mem_rewardConfSet_iff, rewardLogLik_eq_coe hposHat, rewardLogLik_eq_coe hposStar,
    ← WithBot.coe_add, WithBot.coe_le_coe]; exact ⟨hrStar, by linarith⟩

/-- Any reward `r` in `rewardConfSet` (for an MLE `rHat` when `rStar ∈ 𝒢r` is positive on `D`)
is strictly positive on every observed sample and satisfies `∑ log (P_{r*} / P_r) ≤ ζ`. -/
theorem pos_and_logLik_of_mem_rewardConfSet {S : Type u} {A : Type v} {H N : ℕ} {Φ : ℝ → ℝ}
    {hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1} {𝒢r : Set (Traj S A H → ℝ)} {D : TrajDataset S A H N}
    {rHat rStar r : Traj S A H → ℝ} {ζ : ℝ} (hr : r ∈ rewardConfSet Φ hΦ 𝒢r D rHat ζ)
    (hrStar : rStar ∈ 𝒢r) (hmle : IsRewardMLE Φ hΦ 𝒢r D rHat)
    (hposStar : ∀ n : Fin N, 0 < (prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal) :
    (∀ n : Fin N, 0 < (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) ∧
      ∑ n : Fin N, Real.log ((prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal /
        (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) ≤ ζ := by
  have hmle' := (isRewardMLE_iff Φ hΦ 𝒢r D rHat).mp hmle
  have hle := (hmle'.2 rStar hrStar).trans (mem_rewardConfSet_iff.mp hr).2
  have hpos : ∀ n, 0 < (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal := by
    by_contra hn; rw [rewardLogLik_eq_coe hposStar, rewardLogLik_eq_bot hn,
      WithBot.bot_add] at hle; exact not_le_of_gt (WithBot.bot_lt_coe _) hle
  rw [rewardLogLik_eq_coe hposStar, rewardLogLik_eq_coe hpos, ← WithBot.coe_add,
    WithBot.coe_le_coe] at hle; rw [sum_log_div_eq hposStar hpos]; exact ⟨hpos, by linarith⟩

end SampleLawAndConfSet

/-! ### 2. MLE and TV Bracketing Lemmas: Disproofs and Repaired Bounds -/

section MLEAndTVLemmas

private def ceTau0 : Traj Bool Bool 1 := fun _ ↦ (false, false)
private def ceTau1 : Traj Bool Bool 1 := fun _ ↦ (true, true)
private def ceMu0 : PMF (Traj Bool Bool 1) := PMF.pure ceTau0
private def ceMu1 : PMF (Traj Bool Bool 1) := PMF.pure ceTau1
private def ceRStar : Traj Bool Bool 1 → ℝ := fun _ ↦ 0
private def ceR1 : Traj Bool Bool 1 → ℝ := fun τ ↦ if (τ 0).1 then (1 / 4 : ℝ) else 0
private def ceR2 : Traj Bool Bool 1 → ℝ := fun τ ↦ if (τ 0).1 then 0 else (1 / 4 : ℝ)
private def ceClass : Set (Traj Bool Bool 1 → ℝ) := {ceRStar, ceR1, ceR2}
private lemma ceHPhi : ∀ x : ℝ, Real.sigmoid x ∈ Set.Icc (0 : ℝ) 1 :=
  fun x ↦ ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩
private lemma ce_sigmoid_neg_quarter : (1 / 4 : ℝ) < Real.sigmoid (-(1 / 4 : ℝ)) := by
  have hexp := (Real.exp_le_exp.mpr (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_lt Real.exp_one_lt_d9
  rw [Real.sigmoid_def, neg_neg, inv_eq_one_div, lt_div_iff₀ (by positivity)]; linarith
private lemma ce_sigmoid_quarter_lt : Real.sigmoid (1 / 4 : ℝ) < 3 / 4 := by
  linarith [ce_sigmoid_neg_quarter, Real.sigmoid_neg (1 / 4 : ℝ)]
private lemma ce_half_lt_sigmoid_quarter : (1 / 2 : ℝ) < Real.sigmoid (1 / 4 : ℝ) := by
  linarith [Real.sigmoid_strictMono (by norm_num : (0 : ℝ) < 1 / 4), Real.sigmoid_zero]
private lemma ce_class_bounded : ∀ r ∈ ceClass, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) (1 / 4) := by
  rintro r (rfl | rfl | rfl) τ <;> dsimp [ceRStar, ceR1, ceR2] <;>
    [norm_num; (split_ifs <;> norm_num); (split_ifs <;> norm_num)]
private lemma ce_deriv_sigmoid_ge :
    ∀ x ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4), (1 / 16 : ℝ) ≤ deriv Real.sigmoid x := fun x hx ↦ by
  rw [Real.deriv_sigmoid]
  nlinarith [ce_sigmoid_neg_quarter.le.trans (Real.sigmoid_monotone hx.1),
    (Real.sigmoid_monotone hx.2).trans ce_sigmoid_quarter_lt.le]

private lemma ce_bracketing_one_of_bounded {𝒢r : Set (Traj Bool Bool 1 → ℝ)}
    (hne : 𝒢r.Nonempty) (hbd : ∀ r ∈ 𝒢r, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    condBracketingNumber (prefClass Real.sigmoid ceHPhi 𝒢r) (1 / (1 : ℝ)) = 1 := by
  let b : ((Traj Bool Bool 1 × Traj Bool Bool 1) → Bool → ℝ) ×
      ((Traj Bool Bool 1 × Traj Bool Bool 1) → Bool → ℝ) := (fun _ _ ↦ 1 / 4, fun _ _ ↦ 3 / 4)
  have hcov : IsCondBracketingCover (prefClass Real.sigmoid ceHPhi 𝒢r) (1 / (1 : ℝ)) {b} := by
    rw [isCondBracketingCover_iff]
    refine ⟨fun b' hb' ↦ ?_, fun p hp ↦ ⟨b, Finset.mem_singleton_self b, fun x y ↦ ?_⟩⟩
    · rw [Finset.mem_singleton.mp hb', isL1CondBracket_iff]
      exact ⟨fun _ _ ↦ by dsimp [b]; norm_num, fun _ ↦ by simp [b]; norm_num⟩
    · rcases (mem_prefClass_iff _ _ _ _).mp hp with ⟨r, hr, rfl⟩
      have hlo := ce_sigmoid_neg_quarter.le.trans (Real.sigmoid_monotone
        (by linarith [(hbd r hr x.1).2, (hbd r hr x.2).1] : -(1 / 4 : ℝ) ≤ r x.2 - r x.1))
      have hhi := (Real.sigmoid_monotone (by
        linarith [(hbd r hr x.1).1, (hbd r hr x.2).2] : r x.2 - r x.1 ≤ 1 / 4)).trans
        ce_sigmoid_quarter_lt.le
      rw [prefPairPMF_apply]; cases y <;> simp only [prefPMF_false_toReal, prefPMF_true_toReal] <;>
        dsimp [b] <;> exact ⟨by linarith, by linarith⟩
  obtain ⟨r₀, hr₀⟩ := hne
  exact le_antisymm (by simpa using condBracketingNumber_le_card hcov)
    (one_le_condBracketingNumber_of_nonempty (ε := 1 / (1 : ℝ))
      ⟨prefPairPMF Real.sigmoid ceHPhi r₀, (mem_prefClass_iff _ _ _ _).mpr ⟨r₀, hr₀, rfl⟩⟩)

private lemma ce_subset_good_zero {E : Set (TrajDataset Bool Bool 1 1)}
    (hsub : ∀ D, (D 0).1 = (ceTau0, ceTau1) → D ∉ E) :
    (trajDatasetMeasure ceMu0 ceMu1 Real.sigmoid ceHPhi ceRStar 1).real E = 0 := by
  let S₀ : Set ((Traj Bool Bool 1 × Traj Bool Bool 1) × Bool) := {z | z.1 ≠ (ceTau0, ceTau1)}
  have hc0 : trajDatasetMeasure ceMu0 ceMu1 Real.sigmoid ceHPhi ceRStar 1
      {D : TrajDataset Bool Bool 1 1 | (D 0).1 = (ceTau0, ceTau1)}ᶜ = 0 := by
    rw [show {D : TrajDataset Bool Bool 1 1 | (D 0).1 = (ceTau0, ceTau1)}ᶜ =
          (Function.eval (0 : Fin 1)) ⁻¹' S₀ from by ext D; simp [S₀],
      ← Measure.map_apply (measurable_pi_apply 0) (Set.to_countable S₀).measurableSet,
      trajDatasetMeasure_def, (measurePreserving_eval _ 0).map_eq, trajSamplePMF_def, ceMu0, ceMu1,
      PMF.pure_bind, PMF.pure_map, PMF.pure_bind, PMF.toMeasure_map_apply _ _ _
        (measurable_of_countable _) (Set.to_countable S₀).measurableSet,
      show (fun o : Bool ↦ ((ceTau0, ceTau1), o)) ⁻¹' S₀ = ∅ from by ext o; simp [S₀],
      measure_empty]
  rw [Measure.real, le_antisymm ((measure_mono (show E ⊆ {D : TrajDataset Bool Bool 1 1 |
      (D 0).1 = (ceTau0, ceTau1)}ᶜ from fun D hDE hg ↦ hsub D hg hDE)).trans_eq hc0)
    bot_le, ENNReal.toReal_zero]

private lemma ce_witness_logLik_gap {D : TrajDataset Bool Bool 1 1}
    (hgood : (D 0).1 = (ceTau0, ceTau1)) :
    ∃ r ∈ ceClass,
      (∀ n : Fin 1, 0 < (prefPMF Real.sigmoid ceHPhi r (D n).1.1 (D n).1.2 (D n).2).toReal) ∧
      (∑ n : Fin 1, Real.log ((prefPMF Real.sigmoid ceHPhi r (D n).1.1 (D n).1.2 (D n).2).toReal /
        (prefPMF Real.sigmoid ceHPhi ceRStar (D n).1.1 (D n).1.2 (D n).2).toReal) =
        Real.log (2 * Real.sigmoid (1 / 4))) ∧
      (∑ n : Fin 1, Real.log ((prefPMF Real.sigmoid ceHPhi ceRStar (D n).1.1 (D n).1.2
          (D n).2).toReal / (prefPMF Real.sigmoid ceHPhi r (D n).1.1 (D n).1.2 (D n).2).toReal) =
        -Real.log (2 * Real.sigmoid (1 / 4))) := by
  have hp := Prod.ext_iff.mp hgood; let r := if (D 0).2 then ceR1 else ceR2
  have hval : (prefPMF Real.sigmoid ceHPhi r (D 0).1.1 (D 0).1.2 (D 0).2).toReal =
      Real.sigmoid (1 / 4) := by
    rw [hp.1, hp.2]; cases h : (D 0).2 <;> simp [r, h, ceR1, ceR2, ceTau0, ceTau1, Real.sigmoid_neg]
  have hstar : (prefPMF Real.sigmoid ceHPhi ceRStar (D 0).1.1 (D 0).1.2 (D 0).2).toReal =
      1 / 2 := by
    rw [hp.1, hp.2]; cases (D 0).2 <;> simp [ceRStar, Real.sigmoid_zero, one_div]; norm_num
  refine ⟨r, by cases h : (D 0).2 <;> simp [r, h, ceClass],
    fun n ↦ Subsingleton.elim n 0 ▸ hval.symm ▸ Real.sigmoid_pos _, ?_, ?_⟩
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hval, hstar]
    rw [show Real.sigmoid (1 / 4) / (1 / 2 : ℝ) = 2 * Real.sigmoid (1 / 4) by ring]
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hval, hstar]
    rw [show (1 / 2 : ℝ) / Real.sigmoid (1 / 4) = (2 * Real.sigmoid (1 / 4))⁻¹ by
      rw [div_div, one_div], Real.log_inv]

private lemma ce_no_subset_of_zero {E₁ : Set (TrajDataset Bool Bool 1 1)} {δ : ℝ} (hδ1 : δ ≤ 1)
    (hz : ∀ E ⊆ E₁, (trajDatasetMeasure ceMu0 ceMu1 Real.sigmoid ceHPhi ceRStar 1).real E = 0) :
    (trajDatasetMeasure ceMu0 ceMu1 Real.sigmoid ceHPhi ceRStar 1).real E₁ = 0 ∧ 0 < 1 - δ / 2 ∧
      ¬ ∃ E : Set (TrajDataset Bool Bool 1 1), MeasurableSet E ∧
        1 - δ / 2 ≤ (trajDatasetMeasure ceMu0 ceMu1 Real.sigmoid ceHPhi ceRStar 1).real E ∧
        E ⊆ E₁ :=
  ⟨hz E₁ Set.Subset.rfl, by linarith, fun ⟨E, _, hp, hs⟩ ↦ by linarith [hz E hs]⟩

private lemma ce_log_inv_lt {δ : ℝ} (hδ : δ ∈ Set.Ioc (1 / (2 * Real.sigmoid (1 / 4))) 1) :
    0 < δ ∧ Real.log (1 / δ) < Real.log (2 * Real.sigmoid (1 / 4)) := by
  have hsp : 0 < 2 * Real.sigmoid (1 / 4) := by linarith [ce_half_lt_sigmoid_quarter]
  have hδp := lt_trans (div_pos one_pos hsp) hδ.1
  exact ⟨hδp, Real.log_lt_log (div_pos one_pos hδp)
    ((div_lt_iff₀ hδp).mpr (by linarith [(div_lt_iff₀ hsp).mp hδ.1]))⟩

/-- **Disproof of the literal MLE bracketing lemma (`sketch.tex`, `lem:mle`)**:
at `N = 1, N_{𝒢_r}(1) = 1`, the literal `c_MLE * log(N_{𝒢_r}(1/N) / δ)` good event has
measure `0 < 1 - δ / 2` at `δ = 1` for every `c_MLE > 0` (and for `c_MLE ∈ (0, 1]` at every
`δ ∈ (1 / (2 * Real.sigmoid (1 / 4)), 1]`). -/
theorem lem_mle_literal_false :
    ∃ (μ₀ μ₁ : PMF (Traj Bool Bool 1)) (𝒢r : Set (Traj Bool Bool 1 → ℝ))
      (rStar : Traj Bool Bool 1 → ℝ),
      let hΦ : ∀ x : ℝ, Real.sigmoid x ∈ Set.Icc (0 : ℝ) 1 :=
        fun x ↦ ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩
      StrictMono Real.sigmoid ∧ Differentiable ℝ Real.sigmoid ∧
      (∃ cMin > 0, ∀ x ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4), cMin ≤ deriv Real.sigmoid x) ∧
      rStar ∈ 𝒢r ∧ (∀ r ∈ 𝒢r, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) (1 / 4)) ∧
      condBracketingNumber (prefClass Real.sigmoid hΦ 𝒢r) (1 / (1 : ℝ)) = 1 ∧
      (∀ cMLE : ℝ, 0 < cMLE →
        let E₁ : Set (TrajDataset Bool Bool 1 1) := {D | ∀ r ∈ 𝒢r,
          (∀ n : Fin 1, 0 < (prefPMF Real.sigmoid hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) →
          ∑ n : Fin 1, Real.log ((prefPMF Real.sigmoid hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal /
            (prefPMF Real.sigmoid hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal) ≤
          cMLE * Real.log
            (((condBracketingNumber (prefClass Real.sigmoid hΦ 𝒢r) (1 / (1 : ℝ))).toNat : ℝ) / 1)}
        (trajDatasetMeasure μ₀ μ₁ Real.sigmoid hΦ rStar 1).real E₁ = 0 ∧ (0 : ℝ) < 1 - 1 / 2 ∧
        ¬ ∃ E : Set (TrajDataset Bool Bool 1 1), MeasurableSet E ∧
          1 - (1 : ℝ) / 2 ≤ (trajDatasetMeasure μ₀ μ₁ Real.sigmoid hΦ rStar 1).real E ∧ E ⊆ E₁) ∧
      (∀ cMLE ∈ Set.Ioc (0 : ℝ) 1, ∀ δ ∈ Set.Ioc (1 / (2 * Real.sigmoid (1 / 4))) 1,
        let E₁ : Set (TrajDataset Bool Bool 1 1) := {D | ∀ r ∈ 𝒢r,
          (∀ n : Fin 1, 0 < (prefPMF Real.sigmoid hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) →
          ∑ n : Fin 1, Real.log ((prefPMF Real.sigmoid hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal /
            (prefPMF Real.sigmoid hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal) ≤
          cMLE * Real.log (((condBracketingNumber
            (prefClass Real.sigmoid hΦ 𝒢r) (1 / (1 : ℝ))).toNat : ℝ) / δ)}
        (trajDatasetMeasure μ₀ μ₁ Real.sigmoid hΦ rStar 1).real E₁ = 0 ∧ 0 < 1 - δ / 2 ∧
        ¬ ∃ E : Set (TrajDataset Bool Bool 1 1), MeasurableSet E ∧
          1 - δ / 2 ≤ (trajDatasetMeasure μ₀ μ₁ Real.sigmoid hΦ rStar 1).real E ∧ E ⊆ E₁) := by
  have hN1 := ce_bracketing_one_of_bounded ⟨ceRStar, Or.inl rfl⟩ ce_class_bounded
  have hz : ∀ (B : ℝ) (E : Set (TrajDataset Bool Bool 1 1)),
      B < Real.log (2 * Real.sigmoid (1 / 4)) → (∀ D ∈ E, ∀ r ∈ ceClass, (∀ n : Fin 1,
          0 < (prefPMF Real.sigmoid ceHPhi r (D n).1.1 (D n).1.2 (D n).2).toReal) →
        ∑ n : Fin 1, Real.log (
            (prefPMF Real.sigmoid ceHPhi r (D n).1.1 (D n).1.2 (D n).2).toReal /
            (prefPMF Real.sigmoid ceHPhi ceRStar (D n).1.1 (D n).1.2 (D n).2).toReal) ≤ B) →
      (trajDatasetMeasure ceMu0 ceMu1 Real.sigmoid ceHPhi ceRStar 1).real E = 0 :=
    fun _ _ _ hE ↦ ce_subset_good_zero fun D hg hDE ↦ by
      obtain ⟨r, hr, hp, hgap, _⟩ := ce_witness_logLik_gap hg; linarith [hE D hDE r hr hp]
  refine ⟨ceMu0, ceMu1, ceClass, ceRStar, Real.sigmoid_strictMono,
    fun x ↦ (Real.hasDerivAt_sigmoid x).differentiableAt,
    ⟨1 / 16, by norm_num, ce_deriv_sigmoid_ge⟩, Or.inl rfl, ce_class_bounded, hN1, ?_, ?_⟩
  · refine fun _ _ ↦ ce_no_subset_of_zero le_rfl fun E hs ↦ hz 0 E
      (Real.log_pos (by linarith [ce_half_lt_sigmoid_quarter])) fun D hDE r hr hp ↦ ?_
    have hle := hs hDE r hr hp
    rwa [hN1, ENat.toNat_one, Nat.cast_one, div_one, Real.log_one, mul_zero] at hle
  · intro cMLE hcMLE δ hδ; obtain ⟨hδp, _⟩ := ce_log_inv_lt hδ
    refine ce_no_subset_of_zero hδ.2 fun E hs ↦ hz _ E ((mul_le_mul_of_nonneg_right hcMLE.2
      (Real.log_nonneg ((one_le_div hδp).mpr hδ.2))).trans_lt (by linarith)) fun D hDE r hr hp ↦ ?_
    have hle := hs hDE r hr hp; rwa [hN1, ENat.toNat_one, Nat.cast_one] at hle

private lemma log_two_exp_mul_eq {N_G : ℕ} (hNG : 0 < N_G) {δ : ℝ} (hδ : 0 < δ) :
    (1 : ℝ) + Real.log ((N_G : ℝ) / (δ / 2)) = Real.log (2 * Real.exp 1 * (N_G : ℝ) / δ) := by
  rw [show 2 * Real.exp 1 * (N_G : ℝ) / δ = Real.exp 1 * ((N_G : ℝ) / (δ / 2)) by ring,
    Real.log_mul (Real.exp_pos 1).ne' (div_pos (Nat.cast_pos.mpr hNG) (half_pos hδ)).ne',
    Real.log_exp]

private lemma ng_pos_of_mem {S : Type u} {A : Type v} {H : ℕ} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) {𝒢r : Set (Traj S A H → ℝ)} {ε : ℝ}
    (hfin : condBracketingNumber (prefClass Φ hΦ 𝒢r) ε ≠ ⊤) {r : Traj S A H → ℝ} (hr : r ∈ 𝒢r) :
    0 < (condBracketingNumber (prefClass Φ hΦ 𝒢r) ε).toNat :=
  ENat.toNat_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_condBracketingNumber_of_nonempty
    (ε := ε) ⟨prefPairPMF Φ hΦ r, (mem_prefClass_iff Φ hΦ 𝒢r _).mpr ⟨r, hr, rfl⟩⟩))) hfin

/-- **Repaired MLE bracketing deviation lemma (`sketch.tex`, `lem:mle`)**:
with probability at least `1 - δ / 2`, `rStar` assigns positive probability to every observed
sample and every `r ∈ 𝒢r` satisfies both the positive-sample log-likelihood ratio bound and the
`WithBot ℝ` bound with slack `Real.log (2 * Real.exp 1 * N_G / δ)`. -/
theorem lem_mle_repaired {S : Type u} {A : Type v} {H N : ℕ} [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ₀ μ₁ : PMF (Traj S A H)) (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ)
    (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (hfin : condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ)) ≠ ⊤) :
    let N_G := (condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ))).toNat
    let ζ := Real.log (2 * Real.exp 1 * (N_G : ℝ) / δ)
    ∃ E₁ : Set (TrajDataset S A H N), MeasurableSet E₁ ∧
      1 - δ / 2 ≤ (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N).real E₁ ∧
      1 - ENNReal.ofReal (δ / 2) ≤ trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N E₁ ∧
      ∀ D ∈ E₁,
        (∀ n : Fin N, 0 < (prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal) ∧
        (∀ r ∈ 𝒢r, (∀ n : Fin N, 0 < (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) →
          ∑ n : Fin N, Real.log ((prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal /
            (prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal) ≤ ζ) ∧
        (∀ r ∈ 𝒢r, rewardLogLik Φ hΦ r D ≤ rewardLogLik Φ hΦ rStar D + (ζ : WithBot ℝ)) := by
  intro N_G ζ; have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨E₁, hE₁, hPr, hPE, hω⟩ := bracketedMLE_logLik_le
    (P := trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N)
    (fun _ : Fin N ↦ (μ₀.bind fun τ₀ ↦ μ₁.map fun τ₁ ↦ (τ₀, τ₁)).toMeasure)
    (prefPairPMF Φ hΦ rStar) measurable_id
    (by rw [Measure.map_id, trajDatasetMeasure_def, trajSamplePMF_toMeasure_eq])
    (div_nonneg zero_le_one hNp.le) hfin (half_pos hδ)
  refine ⟨E₁, hE₁, hPr, hPE, fun D hD ↦ ?_⟩; obtain ⟨hpS, hlog⟩ := hω D hD
  have hpS' : ∀ n, 0 < (prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal := by simpa using hpS
  have hreal : ∀ r ∈ 𝒢r, (∀ n : Fin N, 0 < (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) →
      ∑ n : Fin N, Real.log ((prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal /
        (prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal) ≤ ζ := fun r hr hposr ↦ by
    have hraw := hlog (prefPairPMF Φ hΦ r) ((mem_prefClass_iff Φ hΦ 𝒢r _).mpr ⟨r, hr, rfl⟩)
      (by simpa using hposr); simp only [id_eq, prefPairPMF_apply, Fintype.card_fin] at hraw
    rwa [mul_one_div_cancel hNp.ne', log_two_exp_mul_eq (ng_pos_of_mem Φ hΦ hfin hr) hδ] at hraw
  refine ⟨hpS', hreal, fun r hr ↦ ?_⟩
  by_cases hposr : ∀ n : Fin N, 0 < (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal
  · rw [rewardLogLik_eq_coe hposr, rewardLogLik_eq_coe hpS', ← WithBot.coe_add,
      WithBot.coe_le_coe]; have hbd := hreal r hr hposr; rw [sum_log_div_eq hposr hpS'] at hbd
    linarith
  · rw [rewardLogLik_eq_bot hposr]; exact bot_le

/-- **Disproof of the literal TV bracketing lemma (`sketch.tex`, `lem:tv`)**:
on the same `N = 1`, `N_{𝒢_r}(1) = 1` BTL instance, for every `c_TV > 0` and every
`δ ∈ (1 / (2 * Real.sigmoid (1 / 4)), 1]` (in particular `δ = 1`), the literal TV event
has measure `0 < 1 - δ / 2`. -/
theorem lem_tv_literal_false :
    ∃ (μ₀ μ₁ : PMF (Traj Bool Bool 1)) (𝒢r : Set (Traj Bool Bool 1 → ℝ))
      (rStar : Traj Bool Bool 1 → ℝ),
      let hΦ : ∀ x : ℝ, Real.sigmoid x ∈ Set.Icc (0 : ℝ) 1 :=
        fun x ↦ ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩
      StrictMono Real.sigmoid ∧ Differentiable ℝ Real.sigmoid ∧
      (∃ cMin > 0, ∀ x ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4), cMin ≤ deriv Real.sigmoid x) ∧
      rStar ∈ 𝒢r ∧ (∀ r ∈ 𝒢r, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) (1 / 4)) ∧
      condBracketingNumber (prefClass Real.sigmoid hΦ 𝒢r) (1 / (1 : ℝ)) = 1 ∧
      ∀ cTV : ℝ, 0 < cTV → ∀ δ ∈ Set.Ioc (1 / (2 * Real.sigmoid (1 / 4))) 1,
        let E₂ : Set (TrajDataset Bool Bool 1 1) := {D | ∀ r ∈ 𝒢r,
          (∀ n : Fin 1, 0 < (prefPMF Real.sigmoid hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) →
          ∑ τ₀ : Traj Bool Bool 1, ∑ τ₁ : Traj Bool Bool 1, (μ₀ τ₀).toReal * (μ₁ τ₁).toReal *
            (∑ b : Bool, |(prefPMF Real.sigmoid hΦ r τ₀ τ₁ b).toReal -
              (prefPMF Real.sigmoid hΦ rStar τ₀ τ₁ b).toReal|) ^ 2 ≤
          (cTV / 1) * (∑ n : Fin 1, Real.log
              ((prefPMF Real.sigmoid hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal /
                (prefPMF Real.sigmoid hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) +
            Real.log (((condBracketingNumber
              (prefClass Real.sigmoid hΦ 𝒢r) (1 / (1 : ℝ))).toNat : ℝ) / δ))}
        (trajDatasetMeasure μ₀ μ₁ Real.sigmoid hΦ rStar 1).real E₂ = 0 ∧ 0 < 1 - δ / 2 ∧
        ¬ ∃ E : Set (TrajDataset Bool Bool 1 1), MeasurableSet E ∧
          1 - δ / 2 ≤ (trajDatasetMeasure μ₀ μ₁ Real.sigmoid hΦ rStar 1).real E ∧ E ⊆ E₂ := by
  have hN1 := ce_bracketing_one_of_bounded ⟨ceRStar, Or.inl rfl⟩ ce_class_bounded
  refine ⟨ceMu0, ceMu1, ceClass, ceRStar, Real.sigmoid_strictMono,
    fun x ↦ (Real.hasDerivAt_sigmoid x).differentiableAt,
    ⟨1 / 16, by norm_num, ce_deriv_sigmoid_ge⟩, Or.inl rfl, ce_class_bounded, hN1, ?_⟩
  intro cTV hcTV δ hδ
  refine ce_no_subset_of_zero hδ.2 fun E hs ↦ ce_subset_good_zero fun D hg hDE ↦ ?_
  obtain ⟨r, hr, hpos, _, hinv⟩ := ce_witness_logLik_gap hg
  have hle := hs hDE r hr hpos; rw [hN1, ENat.toNat_one, Nat.cast_one, hinv, div_one] at hle
  have htv0 : 0 ≤ ∑ τ₀, ∑ τ₁, (ceMu0 τ₀).toReal * (ceMu1 τ₁).toReal * (∑ b : Bool,
      |(prefPMF Real.sigmoid ceHPhi r τ₀ τ₁ b).toReal -
        (prefPMF Real.sigmoid ceHPhi ceRStar τ₀ τ₁ b).toReal|) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith [mul_neg_of_pos_of_neg hcTV (by linarith [(ce_log_inv_lt hδ).2] :
    -Real.log (2 * Real.sigmoid (1 / 4)) + Real.log (1 / δ) < 0)]

/-- **Repaired TV bracketing deviation lemma (`sketch.tex`, `lem:tv`)**:
with probability at least `1 - δ / 2`, `rStar` is positive on every sample and every `r ∈ 𝒢r`
positive on `D` satisfies the squared total-variation bound with `8 / N` on the empirical
log-likelihood ratio and `16 / N` on `Real.log (2 * Real.exp 1 * N_G / δ)`. -/
theorem lem_tv_repaired {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ₀ μ₁ : PMF (Traj S A H)) (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ)
    (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (hfin : condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ)) ≠ ⊤) :
    let N_G := (condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ))).toNat
    let ζ := Real.log (2 * Real.exp 1 * (N_G : ℝ) / δ)
    ∃ E₂ : Set (TrajDataset S A H N), MeasurableSet E₂ ∧
      1 - δ / 2 ≤ (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N).real E₂ ∧
      1 - ENNReal.ofReal (δ / 2) ≤ trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N E₂ ∧
      ∀ D ∈ E₂,
        (∀ n : Fin N, 0 < (prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal) ∧
        ∀ r ∈ 𝒢r, (∀ n : Fin N, 0 < (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) →
          ∑ τ₀ : Traj S A H, ∑ τ₁ : Traj S A H, (μ₀ τ₀).toReal * (μ₁ τ₁).toReal *
            (∑ b : Bool, |(prefPMF Φ hΦ r τ₀ τ₁ b).toReal -
              (prefPMF Φ hΦ rStar τ₀ τ₁ b).toReal|) ^ 2 ≤
          (8 / (N : ℝ)) * ∑ n : Fin N, Real.log
              ((prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal /
                (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) + (16 / (N : ℝ)) * ζ := by
  intro N_G ζ; have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨E₂, hE₂, hPr, hPE, hω⟩ := bracketedMLE_hellinger_tv_le
    (P := trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N)
    (fun _ : Fin N ↦ (μ₀.bind fun τ₀ ↦ μ₁.map fun τ₁ ↦ (τ₀, τ₁)).toMeasure)
    (prefPairPMF Φ hΦ rStar) measurable_id
    (by rw [Measure.map_id, trajDatasetMeasure_def, trajSamplePMF_toMeasure_eq])
    (div_nonneg zero_le_one hNp.le) hfin (half_pos hδ)
  refine ⟨E₂, hE₂, hPr, hPE, fun D hD ↦ ?_⟩; obtain ⟨hpS, htv⟩ := hω D hD
  refine ⟨by simpa using hpS, fun r hr hposr ↦ ?_⟩
  have hraw := (htv (prefPairPMF Φ hΦ r) ((mem_prefClass_iff Φ hΦ 𝒢r _).mpr ⟨r, hr, rfl⟩)
    (by simpa using hposr)).2
  simp only [id_eq, prefPairPMF_apply, Fintype.card_fin] at hraw
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, integral_nuPair_eq] at hraw
  dsimp only at hraw
  have hmul : (N : ℝ) * ∑ τ₀, ∑ τ₁, (μ₀ τ₀).toReal * (μ₁ τ₁).toReal * (∑ b : Bool,
      |(prefPMF Φ hΦ r τ₀ τ₁ b).toReal - (prefPMF Φ hΦ rStar τ₀ τ₁ b).toReal|) ^ 2 ≤
      8 * ∑ n : Fin N, Real.log ((prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal /
        (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) + 16 * ζ := by
    dsimp only [ζ]; linarith [log_two_exp_mul_eq (ng_pos_of_mem Φ hΦ hfin hr) hδ,
      show 16 * (N : ℝ) * (1 / (N : ℝ)) = 16 by rw [mul_assoc, mul_one_div_cancel hNp.ne', mul_one]]
  have hdiv := div_le_div_of_nonneg_right hmul hNp.le
  rw [mul_div_cancel_left₀ _ hNp.ne'] at hdiv; exact hdiv.trans_eq (by ring)

private lemma one_sub_compl_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) {δ : ℝ} (hδ : 0 < δ)
    (hc : P Eᶜ ≤ ENNReal.ofReal δ) : 1 - δ ≤ P.real E ∧ 1 - ENNReal.ofReal δ ≤ P E := by
  have hPE : 1 - ENNReal.ofReal δ ≤ P E := tsub_le_iff_left.mpr (tsub_le_iff_right.mp
    (by rwa [measure_compl hE (measure_ne_top P E), measure_univ] at hc))
  have hrc := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans_eq (ENNReal.toReal_ofReal hδ.le)
  have hrs : P.real E + (P Eᶜ).toReal = 1 := by
    rw [Measure.real, ← ENNReal.toReal_add (measure_ne_top P E) (measure_ne_top P Eᶜ),
      measure_add_measure_compl hE, measure_univ, ENNReal.toReal_one]
  exact ⟨by linarith, hPE⟩

private lemma emp_r_lintegral_le_one {S : Type u} {A : Type v} {H : ℕ} [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (νPair : PMF (Traj S A H × Traj S A H))
    (pStar : (Traj S A H × Traj S A H) → PMF Bool)
    {b : ((Traj S A H × Traj S A H) → Bool → ℝ) × ((Traj S A H × Traj S A H) → Bool → ℝ)}
    {ε : ℝ} (hbr : IsL1CondBracket ε b.1 b.2) {p_b : (Traj S A H × Traj S A H) → PMF Bool}
    (hp_b : ∀ x y, b.1 x y ≤ (p_b x y).toReal ∧ (p_b x y).toReal ≤ b.2 x y) :
    let h_b := fun x ↦ ∑ y : Bool, (√((pStar x y).toReal) - √(b.2 x y)) ^ 2
    ∫⁻ z, ENNReal.ofReal (Real.exp ((1 / 2) * h_b z.1 - ε / 2) *
        √(b.2 z.1 z.2 / (pStar z.1 z.2).toReal))
      ∂condSampleMeasure νPair.toMeasure pStar (fun _ ↦ measurable_of_countable _) ≤ 1 := by
  intro h_b; rw [lintegral_condSampleMeasure νPair.toMeasure pStar _ (measurable_of_countable _)]
  have hb_nn := IsL1CondBracket.nonneg_upper_of_mem hp_b
  have hb_sum := hbr.sum_upper_le_one_add hp_b
  have hpt : ∀ x, ∑ y : Bool, pStar x y * ENNReal.ofReal (Real.exp ((1 / 2) * h_b x - ε / 2) *
      √(b.2 x y / (pStar x y).toReal)) ≤ 1 := fun x ↦ by
    have hterm : ∀ y : Bool, pStar x y * ENNReal.ofReal (Real.exp ((1 / 2) * h_b x - ε / 2) *
        √(b.2 x y / (pStar x y).toReal)) = ENNReal.ofReal (Real.exp ((1 / 2) * h_b x - ε / 2) *
        (√((pStar x y).toReal) * √(b.2 x y))) := fun y ↦
      if hp : 0 < (pStar x y).toReal then by
        conv_lhs => arg 1; rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
        rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, Real.sqrt_div (hb_nn x y)]; congr 1
        conv_lhs => arg 1; rw [(Real.mul_self_sqrt ENNReal.toReal_nonneg).symm]
        field_simp [(Real.sqrt_pos.mpr hp).ne']
      else by
        have h0 := le_antisymm (not_lt.mp hp) ENNReal.toReal_nonneg
        simp [show pStar x y = 0 by
          rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), h0, ENNReal.ofReal_zero]]
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y,
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_; rw [← Finset.mul_sum]
    have hid : h_b x = 1 + ∑ y : Bool, b.2 x y -
        2 * ∑ y : Bool, √((pStar x y).toReal) * √(b.2 x y) := by
      rw [show h_b x = ∑ y : Bool, ((pStar x y).toReal + b.2 x y - 2 * (√((pStar x y).toReal) *
            √(b.2 x y))) from Finset.sum_congr rfl fun y _ ↦ by
          ring_nf; rw [Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt (hb_nn x y)],
        Finset.sum_sub_distrib, Finset.sum_add_distrib, PMF.sum_toReal_eq_one, ← Finset.mul_sum]
    have hs := (by linarith [hb_sum x] : ∑ y : Bool, √((pStar x y).toReal) * √(b.2 x y) ≤
      ε / 2 - (1 / 2) * h_b x + 1).trans (Real.add_one_le_exp _)
    exact (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; simp)
  exact (lintegral_mono hpt).trans_eq (by simp)

private lemma emp_pt_tv_le_hellinger {X : Type*} {ε : ℝ} (pStar p : X → PMF Bool)
    {b : (X → Bool → ℝ) × (X → Bool → ℝ)} (hbr : IsL1CondBracket ε b.1 b.2)
    (hbp : ∀ x y, b.1 x y ≤ (p x y).toReal ∧ (p x y).toReal ≤ b.2 x y) (x : X) :
    (∑ y : Bool, |(p x y).toReal - (pStar x y).toReal|) ^ 2 ≤
      8 * (∑ y : Bool, (√((pStar x y).toReal) - √(b.2 x y)) ^ 2) + 8 * ε := by
  have hfac : ∀ y : Bool, |(p x y).toReal - (pStar x y).toReal| =
      |√((pStar x y).toReal) - √((p x y).toReal)| * (√((p x y).toReal) + √((pStar x y).toReal)) :=
    fun y ↦ by
      have hsq : √((p x y).toReal) ^ 2 - √((pStar x y).toReal) ^ 2 = (√((p x y).toReal) -
          √((pStar x y).toReal)) * (√((p x y).toReal) + √((pStar x y).toReal)) := by ring
      rw [Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg] at hsq
      rw [hsq, abs_mul, abs_sub_comm (√((p x y).toReal)),
        abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hadd : ∑ y : Bool, (√((p x y).toReal) + √((pStar x y).toReal)) ^ 2 ≤ 4 := calc
    _ ≤ ∑ y : Bool, (2 * (p x y).toReal + 2 * (pStar x y).toReal) := Finset.sum_le_sum fun y _ ↦ by
        nlinarith [sq_nonneg (√((p x y).toReal) - √((pStar x y).toReal)),
          Real.sq_sqrt (ENNReal.toReal_nonneg : 0 ≤ (p x y).toReal),
          Real.sq_sqrt (ENNReal.toReal_nonneg : 0 ≤ (pStar x y).toReal)]
    _ = 4 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one]; norm_num
  have htv4 : (∑ y : Bool, |(p x y).toReal - (pStar x y).toReal|) ^ 2 ≤
      4 * ∑ y : Bool, (√((pStar x y).toReal) - √((p x y).toReal)) ^ 2 := by
    rw [Finset.sum_congr rfl fun y _ ↦ hfac y]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_; simp_rw [sq_abs]
    exact (mul_le_mul_of_nonneg_left hadd (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq
      (mul_comm _ _)
  have htri : ∑ y : Bool, (√((pStar x y).toReal) - √((p x y).toReal)) ^ 2 ≤
      2 * (∑ y : Bool, (√((pStar x y).toReal) - √(b.2 x y)) ^ 2) +
        2 * ∑ y : Bool, (√(b.2 x y) - √((p x y).toReal)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [show (√((pStar x y).toReal) - √((p x y).toReal)) ^ 2 =
      ((√((pStar x y).toReal) - √(b.2 x y)) + (√(b.2 x y) - √((p x y).toReal))) ^ 2 by ring]
    nlinarith [sq_nonneg ((√((pStar x y).toReal) - √(b.2 x y)) - (√(b.2 x y) - √((p x y).toReal)))]
  have hbp_le : ∑ y : Bool, (√(b.2 x y) - √((p x y).toReal)) ^ 2 ≤ ε := calc
    _ ≤ ∑ y : Bool, (b.2 x y - (p x y).toReal) := Finset.sum_le_sum fun y _ ↦ by
        have hp0 : 0 ≤ (p x y).toReal := ENNReal.toReal_nonneg; have hle := (hbp x y).2
        have hmul : (√(b.2 x y) - √((p x y).toReal)) ^ 2 ≤
            (√(b.2 x y) - √((p x y).toReal)) * (√(b.2 x y) + √((p x y).toReal)) := by
          rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (p x y).toReal])
            (sub_nonneg.mpr (Real.sqrt_le_sqrt hle))
        refine hmul.trans_eq ?_; ring_nf; rw [Real.sq_sqrt (hp0.trans hle), Real.sq_sqrt hp0]
    _ ≤ ∑ y : Bool, (b.2 x y - b.1 x y) := Finset.sum_le_sum fun y _ ↦ sub_le_sub_left (hbp x y).1 _
    _ ≤ ε := ((isL1CondBracket_iff _ _ _).mp hbr).2 x
  linarith

/-- **Empirical TV bracketing deviation lemma**:
with probability at least `1 - δ / 2`, `rStar` is positive on every sample and every `r ∈ 𝒢r`
positive on `D` satisfies the empirical averaged squared total-variation bound on `(D n).1`
with the same `8 / N` and `16 / N` constants as `lem_tv_repaired`. -/
theorem lem_emp_tv_repaired {S : Type u} {A : Type v} {H N : ℕ} [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ₀ μ₁ : PMF (Traj S A H)) (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ)
    (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (hfin : condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ)) ≠ ⊤) :
    let N_G := (condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ))).toNat
    let ζ := Real.log (2 * Real.exp 1 * (N_G : ℝ) / δ)
    ∃ E₂' : Set (TrajDataset S A H N), MeasurableSet E₂' ∧
      1 - δ / 2 ≤ (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N).real E₂' ∧
      1 - ENNReal.ofReal (δ / 2) ≤ trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N E₂' ∧
      ∀ D ∈ E₂',
        (∀ n : Fin N, 0 < (prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal) ∧
        ∀ r ∈ 𝒢r, (∀ n : Fin N, 0 < (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) →
          (1 / (N : ℝ)) * ∑ n : Fin N, (∑ b : Bool, |(prefPMF Φ hΦ r (D n).1.1 (D n).1.2 b).toReal
            - (prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 b).toReal|) ^ 2 ≤
          (8 / (N : ℝ)) * ∑ n : Fin N, Real.log
              ((prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal /
                (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) + (16 / (N : ℝ)) * ζ := by
  classical
  intro N_G ζ; let P := trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N
  let νPair := μ₀.bind fun τ₀ ↦ μ₁.map fun τ₁ ↦ (τ₀, τ₁); let pStar := prefPairPMF Φ hΦ rStar
  let ε : ℝ := 1 / (N : ℝ); have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨F, hcov, hcard⟩ := exists_isCondBracketingCover_of_ne_top hfin
  have htoNat : F.card = N_G := by dsimp [N_G]; rw [← hcard, ENat.toNat_natCast]
  obtain ⟨F', _, hF'card, hcov', hmem'⟩ := hcov.exists_pruned
  let N₀ : Set (TrajDataset S A H N) :=
    {D | ¬ ∀ n : Fin N, 0 < (prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal}
  have hN₀_meas : MeasurableSet N₀ := by
    let S₀ : Set ((Traj S A H × Traj S A H) × Bool) :=
      {z | ¬ 0 < (prefPMF Φ hΦ rStar z.1.1 z.1.2 z.2).toReal}
    rw [show N₀ = ⋃ n : Fin N, (Function.eval n) ⁻¹' S₀ by ext D; simp [N₀, S₀]]
    exact MeasurableSet.iUnion fun n ↦
      (Set.to_countable S₀).measurableSet.preimage (measurable_pi_apply n)
  have hN₀_zero : P N₀ = 0 := by
    by_contra hnz; have hεp := ENNReal.toReal_pos hnz (measure_ne_top P N₀)
    obtain ⟨E, hE, _, hPE, hω⟩ := lem_mle_repaired μ₀ μ₁ Φ hΦ 𝒢r rStar hN hεp hfin
    have hEc : P Eᶜ ≤ ENNReal.ofReal ((P N₀).toReal / 2) := by
      rw [measure_compl hE (measure_ne_top P E), measure_univ]
      exact tsub_le_iff_right.mpr (tsub_le_iff_left.mp hPE)
    linarith [(ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono
      (show N₀ ⊆ Eᶜ from fun D hDN hDE ↦ hDN (hω D hDE).1)).trans hEc)).trans_eq
      (ENNReal.toReal_ofReal (half_pos hεp).le)]
  exact if hF'ne : F'.Nonempty then by
    have hF'pos : (0 : ℝ) < F'.card := Nat.cast_pos.mpr hF'ne.card_pos; have hδ₂ := half_pos hδ
    let rFun : ((Traj S A H × Traj S A H) → Bool → ℝ) × ((Traj S A H × Traj S A H) → Bool → ℝ) →
        (Traj S A H × Traj S A H) × Bool → ℝ≥0∞ := fun b z ↦ ENNReal.ofReal (Real.exp ((1 / 2) *
      (∑ y : Bool, (√((pStar z.1 y).toReal) - √(b.2 z.1 y)) ^ 2) - ε / 2) *
      √(b.2 z.1 z.2 / (pStar z.1 z.2).toReal))
    let tReal := (F'.card : ℝ) / (δ / 2); have ht_pos : 0 < tReal := div_pos hF'pos hδ₂
    let Z : _ → TrajDataset S A H N → ℝ≥0∞ := fun b D ↦ ∏ n : Fin N, rFun b (D n)
    have hZ_meas : ∀ b, Measurable (Z b) := fun b ↦ Finset.measurable_prod _ fun n _ ↦
      (measurable_of_countable (rFun b)).comp (measurable_pi_apply n)
    let bad : _ → Set (TrajDataset S A H N) := fun b ↦ {D | ENNReal.ofReal tReal ≤ Z b D}
    have hbad_le : ∀ b ∈ F', P (bad b) ≤ ENNReal.ofReal ((δ / 2) / F'.card) := fun b hb ↦ by
      obtain ⟨_, _, hp_b⟩ := hmem' b hb
      have hZ_int : ∫⁻ D, Z b D ∂P ≤ 1 := by
        rw [show P = Measure.pi fun _ : Fin N ↦ condSampleMeasure νPair.toMeasure pStar
            (fun _ ↦ measurable_of_countable _) by
            dsimp [P]; rw [trajDatasetMeasure_def, trajSamplePMF_toMeasure_eq],
          TauCeti.lintegral_fintype_prod_eq_prod _ (fun _ ↦ measurable_of_countable _)]
        exact (Finset.prod_le_prod fun _ _ ↦ emp_r_lintegral_le_one νPair pStar
          (((isCondBracketingCover_iff _ _ _).mp hcov').1 b hb) hp_b).trans_eq (by simp)
      refine (meas_ge_le_lintegral_div (hZ_meas b).aemeasurable (ENNReal.ofReal_pos.mpr
        ht_pos).ne' ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right hZ_int _).trans_eq
        (by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos ht_pos]; congr 1
            dsimp [tReal]; field_simp [hF'pos.ne', hδ₂.ne']))
    let B : Set (TrajDataset S A H N) := ⋃ b ∈ F', bad b
    have hB_meas : MeasurableSet B := MeasurableSet.biUnion F'.countable_toSet
      fun b _ ↦ measurableSet_le measurable_const (hZ_meas b)
    have hcompl : P (N₀ ∪ B)ᶜᶜ ≤ ENNReal.ofReal (δ / 2) := by
      rw [compl_compl]; refine (measure_union_le N₀ B).trans ?_
      rw [hN₀_zero, zero_add]; exact (measure_biUnion_finset_le F' bad).trans <|
        (Finset.sum_le_sum hbad_le).trans_eq <| by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; field_simp [hF'pos.ne']
    obtain ⟨hPr, hPE⟩ := one_sub_compl_le (hN₀_meas.union hB_meas).compl hδ₂ hcompl
    refine ⟨(N₀ ∪ B)ᶜ, (hN₀_meas.union hB_meas).compl, hPr, hPE, fun D hD ↦ ?_⟩
    have hpS : ∀ n : Fin N, 0 < (prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal := by
      simpa [N₀] using fun h ↦ hD (Or.inl h)
    have hpS' : ∀ n : Fin N, 0 < (pStar (D n).1 (D n).2).toReal := by
      simpa only [pStar, prefPairPMF_apply] using hpS
    refine ⟨hpS, fun r hr hposr ↦ ?_⟩
    obtain ⟨b, hbF', hbp⟩ := ((isCondBracketingCover_iff _ _ _).mp hcov').2 (prefPairPMF Φ hΦ r)
      ((mem_prefClass_iff Φ hΦ 𝒢r _).mpr ⟨r, hr, rfl⟩)
    let h_b := fun x ↦ ∑ y : Bool, (√((pStar x y).toReal) - √(b.2 x y)) ^ 2
    have hb_pos : ∀ n, 0 < b.2 (D n).1 (D n).2 :=
      fun n ↦ lt_of_lt_of_le (by simpa using hposr n) (hbp _ _).2
    let fT : Fin N → ℝ := fun n ↦ Real.exp ((1 / 2) * h_b (D n).1 - ε / 2) *
      √(b.2 (D n).1 (D n).2 / (pStar (D n).1 (D n).2).toReal)
    have hf_pos : ∀ n, 0 < fT n := fun n ↦
      mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (div_pos (hb_pos n) (hpS' n)))
    have hsum_log : ∑ n : Fin N, Real.log (fT n) ≤ Real.log ((N_G : ℝ) / (δ / 2)) := by
      have hprod_lt := (ENNReal.ofReal_lt_ofReal_iff ht_pos).mp (by
        rw [ENNReal.ofReal_prod_of_nonneg fun n _ ↦ (hf_pos n).le]
        exact not_le.mp fun hge ↦ hD (Or.inr (Set.mem_biUnion hbF' hge)))
      rw [← Real.log_prod fun n _ ↦ (hf_pos n).ne']
      exact (Real.log_le_log (Finset.prod_pos fun n _ ↦ hf_pos n) hprod_lt.le).trans
        (Real.log_le_log ht_pos (div_le_div_of_nonneg_right (Nat.cast_le.mpr
          (hF'card.trans htoNat.le)) hδ₂.le))
    have hlog_ex : ∑ n : Fin N, Real.log (fT n) = (1 / 2) * ∑ n : Fin N, h_b (D n).1 -
        (N : ℝ) * (ε / 2) + (1 / 2) * ∑ n : Fin N,
          Real.log (b.2 (D n).1 (D n).2 / (pStar (D n).1 (D n).2).toReal) := by
      have ht : ∀ n : Fin N, Real.log (fT n) = ((1 / 2) * h_b (D n).1 - ε / 2) +
          (1 / 2) * Real.log (b.2 (D n).1 (D n).2 / (pStar (D n).1 (D n).2).toReal) := fun n ↦ by
        dsimp [fT]; rw [Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_pos.mpr (div_pos (hb_pos n)
          (hpS' n))).ne', Real.log_exp, Real.log_sqrt (div_pos (hb_pos n) (hpS' n)).le]; ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hlog_ratio : -∑ n : Fin N, Real.log ((pStar (D n).1 (D n).2).toReal /
          (prefPairPMF Φ hΦ r (D n).1 (D n).2).toReal) ≤
        ∑ n : Fin N, Real.log (b.2 (D n).1 (D n).2 / (pStar (D n).1 (D n).2).toReal) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [← Real.log_inv, inv_div]; refine Real.log_le_log (div_pos (by simpa using hposr n)
        (hpS' n)) (div_le_div_of_nonneg_right (hbp _ _).2 (hpS' n).le)
    have hN_eps : (N : ℝ) * ε = 1 := mul_one_div_cancel hNp.ne'
    have h1 : ∑ n : Fin N, (∑ y : Bool, |(prefPairPMF Φ hΦ r (D n).1 y).toReal -
        (pStar (D n).1 y).toReal|) ^ 2 ≤ 8 * ∑ n : Fin N, h_b (D n).1 + 8 * ((N : ℝ) * ε) := calc
      _ ≤ ∑ n : Fin N, (8 * h_b (D n).1 + 8 * ε) := Finset.sum_le_sum fun n _ ↦
            emp_pt_tv_le_hellinger pStar (prefPairPMF Φ hΦ r)
              (((isCondBracketingCover_iff _ _ _).mp hcov').1 b hbF') hbp (D n).1
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]; ring
    have h2 := log_two_exp_mul_eq (htoNat ▸ hF'ne.card_pos.trans_le hF'card) hδ
    have hsum_tv : ∑ n : Fin N, (∑ y : Bool, |(prefPairPMF Φ hΦ r (D n).1 y).toReal -
        (pStar (D n).1 y).toReal|) ^ 2 ≤ 8 * ∑ n : Fin N, Real.log
          ((pStar (D n).1 (D n).2).toReal / (prefPairPMF Φ hΦ r (D n).1 (D n).2).toReal) +
        16 * ζ := by rw [hlog_ex] at hsum_log; dsimp only [ζ]; linarith
    simp only [pStar, prefPairPMF_apply] at hsum_tv
    have hdiv := div_le_div_of_nonneg_right hsum_tv hNp.le
    rw [div_eq_mul_inv, mul_comm _ ((N : ℝ)⁻¹), ← one_div] at hdiv; exact hdiv.trans_eq (by ring)
  else by
    obtain ⟨hPr, hPE⟩ := one_sub_compl_le hN₀_meas.compl (half_pos hδ)
      (by rw [compl_compl, hN₀_zero]; positivity)
    refine ⟨N₀ᶜ, hN₀_meas.compl, hPr, hPE, fun D hD ↦ ⟨by simpa [N₀] using hD, fun r hr _ ↦ ?_⟩⟩
    obtain ⟨b, hb, _⟩ := ((isCondBracketingCover_iff _ _ _).mp hcov').2 (prefPairPMF Φ hΦ r)
      ((mem_prefClass_iff Φ hΦ 𝒢r _).mpr ⟨r, hr, rfl⟩); exact absurd ⟨b, hb⟩ hF'ne

end MLEAndTVLemmas

/-! ### 3. Mean-Value Theorem Inversion and `thm:main` -/

section MainTheoremSection

private lemma sq_diff_reward_le_of_tv_pt {S : Type u} {A : Type v} {H : ℕ} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) {rStar r : Traj S A H → ℝ} {rMax cMin : ℝ}
    (hcMin : 0 < cMin) (hrStar : ∀ τ, rStar τ ∈ Set.Icc (0 : ℝ) rMax)
    (hr : ∀ τ, r τ ∈ Set.Icc (0 : ℝ) rMax) (hdiff : Differentiable ℝ Φ)
    (hderiv : ∀ x ∈ Set.Icc (-rMax) rMax, cMin ≤ deriv Φ x) (τ₀ τ₁ : Traj S A H) :
    let κ := 1 / cMin
    (rStar τ₀ - rStar τ₁ - r τ₀ + r τ₁) ^ 2 ≤ (κ ^ 2 / 4) * (∑ b : Bool,
      |(prefPMF Φ hΦ r τ₀ τ₁ b).toReal - (prefPMF Φ hΦ rStar τ₀ τ₁ b).toReal|) ^ 2 := by
  intro κ; let x := r τ₁ - r τ₀; let y := rStar τ₁ - rStar τ₀
  have hx : x ∈ Set.Icc (-rMax) rMax :=
    ⟨by linarith [(hr τ₁).1, (hr τ₀).2], by linarith [(hr τ₁).2, (hr τ₀).1]⟩
  have hy : y ∈ Set.Icc (-rMax) rMax :=
    ⟨by linarith [(hrStar τ₁).1, (hrStar τ₀).2], by linarith [(hrStar τ₁).2, (hrStar τ₀).1]⟩
  have hsum_tv : ∑ b : Bool, |(prefPMF Φ hΦ r τ₀ τ₁ b).toReal -
      (prefPMF Φ hΦ rStar τ₀ τ₁ b).toReal| = 2 * |Φ x - Φ y| := by
    rw [Fintype.sum_bool, prefPMF_true_toReal, prefPMF_true_toReal, prefPMF_false_toReal,
      prefPMF_false_toReal, show (1 - Φ x) - (1 - Φ y) = -(Φ x - Φ y) by ring, abs_neg]; ring
  have hmvt : ∀ a b, a ∈ Set.Icc (-rMax) rMax → b ∈ Set.Icc (-rMax) rMax → a ≤ b →
      b - a ≤ κ * |Φ b - Φ a| := fun a b ha hb hab ↦ if heq : a = b then by simp [heq] else by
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
  rw [show rStar τ₀ - rStar τ₁ - r τ₀ + r τ₁ = x - y by dsimp [x, y]; ring, hsum_tv]
  exact ((sq_abs (x - y)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hlin 2).trans_eq (by ring)

/-- **Mean-value theorem inversion (`sketch.tex`, Eq. `eq:known-2`)**:
under `0 < cMin ≤ deriv Φ` on `[-rMax, rMax]` and rewards in `[0, rMax]`, the expected squared
reward-difference error under `μ₀ ⊗ μ₁` is bounded by `(κ^2 / 4)` times the expected squared TV
distance between `P_r` and `P_{r*}`, where `κ = 1 / cMin`. -/
theorem sq_diff_reward_le_of_tv {S : Type u} {A : Type v} {H : ℕ} [Fintype S] [Fintype A]
    (μ₀ μ₁ : PMF (Traj S A H)) (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    {rStar r : Traj S A H → ℝ} {rMax cMin : ℝ} (hcMin : 0 < cMin)
    (hrStar : ∀ τ, rStar τ ∈ Set.Icc (0 : ℝ) rMax) (hr : ∀ τ, r τ ∈ Set.Icc (0 : ℝ) rMax)
    (hdiff : Differentiable ℝ Φ) (hderiv : ∀ x ∈ Set.Icc (-rMax) rMax, cMin ≤ deriv Φ x) :
    let κ := 1 / cMin
    ∑ τ₀ : Traj S A H, ∑ τ₁ : Traj S A H, (μ₀ τ₀).toReal * (μ₁ τ₁).toReal *
        (rStar τ₀ - rStar τ₁ - r τ₀ + r τ₁) ^ 2 ≤
      (κ ^ 2 / 4) * ∑ τ₀ : Traj S A H, ∑ τ₁ : Traj S A H, (μ₀ τ₀).toReal * (μ₁ τ₁).toReal *
        (∑ b : Bool, |(prefPMF Φ hΦ r τ₀ τ₁ b).toReal -
          (prefPMF Φ hΦ rStar τ₀ τ₁ b).toReal|) ^ 2 := by
  intro κ; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun τ₀ _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun τ₁ _ ↦ (mul_le_mul_of_nonneg_left (sq_diff_reward_le_of_tv_pt
    Φ hΦ hcMin hrStar hr hdiff hderiv τ₀ τ₁) (by positivity)).trans_eq (by ring)

private lemma bddBelow_freehandObj {S : Type u} {A : Type v} {H : ℕ} [Fintype S] [Fintype A]
    {R : Set (Traj S A H → ℝ)} {rMax : ℝ} (hbound : ∀ r ∈ R, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) rMax)
    (PStar : FhTransition S A) (μRef : PMF (Traj S A H)) (π : FhHistoryPolicy S A) :
    BddBelow (Set.range fun r : R ↦ fhTrajValue H r.1 PStar π - expReward μRef r.1) := by
  refine ⟨-rMax, ?_⟩; rintro _ ⟨r, rfl⟩
  have h1 := fhTrajValue_nonneg H (fun τ ↦ (hbound r.1 r.2 τ).1) PStar π
  have h2 : expReward μRef r.1 ≤ rMax := (expReward_def μRef r.1 ▸ Finset.sum_le_sum fun τ _ ↦
    mul_le_mul_of_nonneg_left (hbound r.1 r.2 τ).2 ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])
  linarith

private lemma freehand_subopt_le_of_bound {S : Type u} {A : Type v} {H : ℕ} [Fintype S]
    [Fintype A] {R : Set (Traj S A H → ℝ)} {rStar : Traj S A H → ℝ} {rMax : ℝ}
    (hrStar : rStar ∈ R) (hbound : ∀ r ∈ R, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) rMax)
    (PStar : FhTransition S A) (πTar hpi : FhHistoryPolicy S A) (μRef : PMF (Traj S A H))
    (hfh : IsFreehandPolicy PStar μRef R hpi) {B : ℝ}
    (hB : ∀ r ∈ R, (fhTrajValue H rStar PStar πTar - expReward μRef rStar) -
      (fhTrajValue H r PStar πTar - expReward μRef r) ≤ B) :
    fhTrajValue H rStar PStar πTar - fhTrajValue H rStar PStar hpi ≤ B := by
  let obj : FhHistoryPolicy S A → R → ℝ :=
    fun π r ↦ fhTrajValue H r.1 PStar π - expReward μRef r.1
  have : Nonempty R := ⟨⟨rStar, hrStar⟩⟩
  have h_le := ciInf_le (bddBelow_freehandObj hbound PStar μRef hpi) ⟨rStar, hrStar⟩
  have h_fh := (isFreehandPolicy_iff PStar μRef R hpi).mp hfh πTar
  have h_inf := le_ciInf fun r : R ↦ show obj πTar ⟨rStar, hrStar⟩ - B ≤ obj πTar r from by
    dsimp [obj]; linarith [hB r.1 r.2]
  dsimp only [obj] at h_le h_fh h_inf; linarith

private lemma traj_diff_eq_double_sum {S : Type u} {A : Type v} {H : ℕ} [Fintype S] [Fintype A]
    (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A) (μRef : PMF (Traj S A H))
    (rStar r : Traj S A H → ℝ) :
    (fhTrajValue H rStar PStar πTar - expReward μRef rStar) -
        (fhTrajValue H r PStar πTar - expReward μRef r) =
      ∑ τ₀ : Traj S A H, ∑ τ₁ : Traj S A H, ((fhTrajPMF H PStar πTar τ₀).toReal *
        (μRef τ₁).toReal) * (rStar τ₀ - rStar τ₁ - r τ₀ + r τ₁) := by
  have h1 : fhTrajValue H rStar PStar πTar - fhTrajValue H r PStar πTar =
      ∑ τ₀, (fhTrajPMF H PStar πTar τ₀).toReal * (rStar τ₀ - r τ₀) := by
    rw [fhTrajValue_sub, fhTrajValue_def]
  have h2 : expReward μRef rStar - expReward μRef r =
      ∑ τ₁, (μRef τ₁).toReal * (rStar τ₁ - r τ₁) := by
    rw [expReward_def, expReward_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
  have hs : ∀ τ₀ τ₁, ((fhTrajPMF H PStar πTar τ₀).toReal * (μRef τ₁).toReal) *
      (rStar τ₀ - rStar τ₁ - r τ₀ + r τ₁) = ((fhTrajPMF H PStar πTar τ₀).toReal *
      (rStar τ₀ - r τ₀)) * (μRef τ₁).toReal - (fhTrajPMF H PStar πTar τ₀).toReal *
      ((μRef τ₁).toReal * (rStar τ₁ - r τ₁)) := fun _ _ ↦ by ring
  simp_rw [hs, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one, mul_one, one_mul, ← h1, ← h2]; ring

private lemma event_inter_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E₁ E₂ : Set Ω} {δ : ℝ} (hδ : 0 < δ)
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hP₁ : 1 - ENNReal.ofReal (δ / 2) ≤ P E₁) (hP₂ : 1 - ENNReal.ofReal (δ / 2) ≤ P E₂) :
    MeasurableSet (E₁ ∩ E₂) ∧ 1 - δ ≤ P.real (E₁ ∩ E₂) := by
  have hc : ∀ {s : Set Ω}, MeasurableSet s → 1 - ENNReal.ofReal (δ / 2) ≤ P s →
      P sᶜ ≤ ENNReal.ofReal (δ / 2) := fun {s} hs hPs ↦ by
    rw [measure_compl hs (measure_ne_top P s), measure_univ] at *
    exact tsub_le_iff_right.mpr (tsub_le_iff_left.mp hPs)
  refine ⟨hE₁.inter hE₂, (one_sub_compl_le (hE₁.inter hE₂) hδ (by
    rw [Set.compl_inter]; exact (measure_union_le _ _).trans ((add_le_add (hc hE₁ hP₁)
      (hc hE₂ hP₂)).trans_eq (by rw [← ENNReal.ofReal_add (half_pos hδ).le
        (half_pos hδ).le, add_halves])))).1⟩

private lemma sqrt_six_le_four {κ ζ n : ℝ} (hκ : 0 ≤ κ) (hζ : 0 ≤ ζ) (hn : 0 < n) :
    Real.sqrt (6 * κ ^ 2 * ζ / n) ≤ 4 * κ * Real.sqrt (ζ / n) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hζ hn.le)]
  have hle := mul_le_mul_of_nonneg_right (by norm_num : (6 : ℝ) ≤ 16)
    (mul_nonneg (sq_nonneg κ) (div_nonneg hζ hn.le))
  linarith [show 6 * κ ^ 2 * ζ / n = 6 * (κ ^ 2 * (ζ / n)) by ring,
    show (4 : ℝ) ^ 2 * κ ^ 2 * (ζ / n) = 16 * (κ ^ 2 * (ζ / n)) by ring]

private lemma twentyfour_div_n_le {n s ζ₀ ζ : ℝ} (hn : 0 < n) (hs : s ≤ ζ) (hζ : ζ₀ ≤ ζ) :
    (8 / n) * s + (16 / n) * ζ₀ ≤ (24 / n) * ζ := by
  have h1 := mul_le_mul_of_nonneg_left hs (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hn.le)
  have h2 := mul_le_mul_of_nonneg_left hζ (div_nonneg (by norm_num : (0 : ℝ) ≤ 16) hn.le)
  linarith [show (8 / n) * ζ + (16 / n) * ζ = (24 / n) * ζ by ring]

private lemma thm_main_core {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    (μRef : PMF (Traj S A H)) (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A)
    (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (𝒢r : Set (Traj S A H → ℝ))
    (rStar : Traj S A H → ℝ) {rMax ζ B : ℝ} (hrStar : rStar ∈ 𝒢r)
    (hbound : ∀ r ∈ 𝒢r, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) rMax) {D : TrajDataset S A H N}
    (denSq : (Traj S A H → ℝ) → ℝ) {C : ℝ≥0∞} (hC_ne : C ≠ ⊤)
    (hC_bd : ∀ r ∈ 𝒢r, ENNReal.ofReal (∑ τ₀ : Traj S A H, ∑ τ₁ : Traj S A H,
      ((fhTrajPMF H PStar πTar τ₀).toReal * (μRef τ₁).toReal) *
        (rStar τ₀ - rStar τ₁ - r τ₀ + r τ₁)) / ENNReal.ofReal (Real.sqrt (denSq r)) ≤ C)
    (hposStar : ∀ n : Fin N, 0 < (prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal)
    (hmle_bd : ∀ r ∈ 𝒢r, (∀ n : Fin N, 0 < (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) →
      ∑ n : Fin N, Real.log ((prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal /
        (prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal) ≤ ζ)
    (hden_bd : ∀ r ∈ 𝒢r, (∀ n : Fin N, 0 < (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) →
      ∑ n : Fin N, Real.log ((prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal /
        (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) ≤ ζ → denSq r ≤ B)
    {rHat : Traj S A H → ℝ} {hpi : FhHistoryPolicy S A} (hmle : IsRewardMLE Φ hΦ 𝒢r D rHat)
    (hfh : IsFreehandPolicy PStar μRef (rewardConfSet Φ hΦ 𝒢r D rHat ζ) hpi) :
    fhTrajValue H rStar PStar πTar - fhTrajValue H rStar PStar hpi ≤ C.toReal * Real.sqrt B := by
  refine freehand_subopt_le_of_bound (mem_rewardConfSet_of_mle_logLik hrStar hmle hposStar
    hmle_bd) (fun r hr τ ↦ hbound r (mem_rewardConfSet_iff.mp hr).1 τ) PStar πTar hpi μRef hfh
    fun r hr ↦ ?_
  have hr_𝒢 : r ∈ 𝒢r := (mem_rewardConfSet_iff.mp hr).1
  obtain ⟨hposr, hlik⟩ := pos_and_logLik_of_mem_rewardConfSet hr hrStar hmle hposStar
  refine (?_ : (fhTrajValue H rStar PStar πTar - expReward μRef rStar) -
      (fhTrajValue H r PStar πTar - expReward μRef r) ≤ C.toReal * Real.sqrt (denSq r)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hden_bd r hr_𝒢 hposr hlik))
      ENNReal.toReal_nonneg)
  rw [traj_diff_eq_double_sum]
  set num := ∑ τ₀, ∑ τ₁, ((fhTrajPMF H PStar πTar τ₀).toReal * (μRef τ₁).toReal) *
    (rStar τ₀ - rStar τ₁ - r τ₀ + r τ₁)
  exact if hnum : num ≤ 0 then hnum.trans (by positivity) else by
    have hnp : 0 < num := lt_of_not_ge hnum
    have hdp : 0 < Real.sqrt (denSq r) := by
      by_contra h0; have hd0 := le_antisymm (not_lt.mp h0) (Real.sqrt_nonneg _)
      have hbd := hC_bd r hr_𝒢
      rw [hd0, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hnp).ne'] at hbd
      exact hC_ne (top_le_iff.mp hbd)
    have hto := ENNReal.toReal_mono hC_ne (show ENNReal.ofReal (num / Real.sqrt (denSq r)) ≤ C by
      rw [ENNReal.ofReal_div_of_pos hdp]; exact hC_bd r hr_𝒢)
    rw [ENNReal.toReal_ofReal (div_pos hnp hdp).le] at hto; exact (div_le_iff₀ hdp).mp hto

private lemma thm_main_pop_of_zeta_ge {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ₀ μ₁ μRef : PMF (Traj S A H)) (PStar : FhTransition S A)
    (πTar : FhHistoryPolicy S A) (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ) {rMax cMin δ ζ : ℝ} (hrStar : rStar ∈ 𝒢r)
    (hbound : ∀ r ∈ 𝒢r, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) rMax) (hdiff : Differentiable ℝ Φ)
    (hcMin : 0 < cMin) (hderiv : ∀ x ∈ Set.Icc (-rMax) rMax, cMin ≤ deriv Φ x)
    (hCr : rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁ ≠ ⊤) (hN : 0 < N) (hδ : 0 < δ)
    (hfin : condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ)) ≠ ⊤)
    (hζ_ge : Real.log (2 * Real.exp 1 *
      ((condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ))).toNat : ℝ) / δ) ≤ ζ) :
    ∃ E : Set (TrajDataset S A H N), MeasurableSet E ∧
      1 - δ ≤ (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N).real E ∧
      ∀ D ∈ E, ∀ (rHat : Traj S A H → ℝ) (hpi : FhHistoryPolicy S A),
        IsRewardMLE Φ hΦ 𝒢r D rHat →
        IsFreehandPolicy PStar μRef (rewardConfSet Φ hΦ 𝒢r D rHat ζ) hpi →
        fhTrajValue H rStar PStar πTar - fhTrajValue H rStar PStar hpi ≤
          Real.sqrt (6 * (rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁).toReal ^ 2 *
            (1 / cMin) ^ 2 * ζ / (N : ℝ)) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨E₁, hE₁, _, hPE₁, hω₁⟩ := lem_mle_repaired μ₀ μ₁ Φ hΦ 𝒢r rStar hN hδ hfin
  obtain ⟨E₂, hE₂, _, hPE₂, hω₂⟩ := lem_tv_repaired μ₀ μ₁ Φ hΦ 𝒢r rStar hN hδ hfin
  obtain ⟨hE_meas, hE_prob⟩ := event_inter_prob hδ hE₁ hE₂ hPE₁ hPE₂
  refine ⟨E₁ ∩ E₂, hE_meas, hE_prob, fun D hD rHat hpi hmle hfh ↦ ?_⟩
  obtain ⟨hposStar, hlog, _⟩ := hω₁ D hD.1; obtain ⟨_, htv⟩ := hω₂ D hD.2
  have hcore := thm_main_core μRef PStar πTar Φ hΦ 𝒢r rStar (B := 6 * (1 / cMin) ^ 2 * ζ / (N : ℝ))
    hrStar hbound (fun r ↦ ∑ τ₀ : Traj S A H, ∑ τ₁ : Traj S A H, (μ₀ τ₀).toReal * (μ₁ τ₁).toReal *
      (rStar τ₀ - rStar τ₁ - r τ₀ + r τ₁) ^ 2) hCr
    (fun r hr ↦ rewardConc_def 𝒢r rStar PStar πTar μRef μ₀ μ₁ ▸ le_iSup_of_le ⟨r, hr⟩ le_rfl)
    hposStar (fun r hr hposr ↦ (hlog r hr hposr).trans hζ_ge)
    (fun r hr hposr hlik ↦
      ((sq_diff_reward_le_of_tv μ₀ μ₁ Φ hΦ hcMin (hbound rStar hrStar) (hbound r hr) hdiff
        hderiv).trans (mul_le_mul_of_nonneg_left ((htv r hr hposr).trans
        (twentyfour_div_n_le hNp hlik hζ_ge)) (by positivity))).trans_eq (by ring)) hmle hfh
  refine hcore.trans_eq ?_
  conv_lhs => rw [← Real.sqrt_sq ENNReal.toReal_nonneg, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1; ring

private lemma zeta_pos_of_le_one {S : Type u} {A : Type v} {H N : ℕ} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) {𝒢r : Set (Traj S A H → ℝ)} {rStar : Traj S A H → ℝ}
    (hrStar : rStar ∈ 𝒢r) (hfin : condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ)) ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < Real.log (2 * Real.exp 1 *
      ((condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ))).toNat : ℝ) / δ) := by
  have hNG : (1 : ℝ) ≤ ((condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ))).toNat : ℝ) :=
    Nat.one_le_cast.mpr (ng_pos_of_mem Φ hΦ hfin hrStar)
  have hexp : (1 : ℝ) < 2 * Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  refine Real.log_pos (lt_of_lt_of_le hexp ?_)
  calc 2 * Real.exp 1 = 2 * Real.exp 1 * 1 / 1 := by ring
    _ ≤ 2 * Real.exp 1 *
        ((condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ))).toNat : ℝ) / δ :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hNG (by positivity)) hδ hδ1

/-- **Theorem `thm:main` (`known.tex`, lines 103–110, repaired log offset)**:
with probability at least `1 - δ`, the `FREEHAND` policy `hpi` over confidence set
`rewardConfSet Φ hΦ 𝒢r D rHat (Real.log (2 * Real.exp 1 * N_G / δ))` satisfies
`fhTrajValue H rStar PStar πTar - fhTrajValue H rStar PStar hpi ≤ 4 * κ * C_r * √(ζ / N)`. -/
theorem thm_main_repaired {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ₀ μ₁ μRef : PMF (Traj S A H)) (PStar : FhTransition S A)
    (πTar : FhHistoryPolicy S A) (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ) {rMax cMin δ : ℝ} (hrStar : rStar ∈ 𝒢r)
    (hbound : ∀ r ∈ 𝒢r, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) rMax) (hdiff : Differentiable ℝ Φ)
    (hcMin : 0 < cMin) (hderiv : ∀ x ∈ Set.Icc (-rMax) rMax, cMin ≤ deriv Φ x)
    (hCr : rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁ ≠ ⊤)
    (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hfin : condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ)) ≠ ⊤) :
    let N_G := (condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ))).toNat
    let ζ := Real.log (2 * Real.exp 1 * (N_G : ℝ) / δ)
    let κ := 1 / cMin
    ∃ E : Set (TrajDataset S A H N), MeasurableSet E ∧
      1 - δ ≤ (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N).real E ∧
      ∀ D ∈ E, ∀ (rHat : Traj S A H → ℝ) (hpi : FhHistoryPolicy S A),
        IsRewardMLE Φ hΦ 𝒢r D rHat →
        IsFreehandPolicy PStar μRef (rewardConfSet Φ hΦ 𝒢r D rHat ζ) hpi →
        fhTrajValue H rStar PStar πTar - fhTrajValue H rStar PStar hpi ≤
          4 * κ * (rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁).toReal *
            Real.sqrt (ζ / (N : ℝ)) := by
  intro N_G ζ κ; obtain ⟨E, hE, hP, hω⟩ := thm_main_pop_of_zeta_ge μ₀ μ₁ μRef PStar πTar Φ hΦ 𝒢r
    rStar hrStar hbound hdiff hcMin hderiv hCr hN hδ hfin le_rfl
  have hζp := zeta_pos_of_le_one Φ hΦ hrStar hfin hδ hδ1
  have hκn : 0 ≤ (rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁).toReal * κ :=
    mul_nonneg ENNReal.toReal_nonneg (one_div_nonneg.mpr hcMin.le)
  exact ⟨E, hE, hP, fun D hD rHat hpi hmle hfh ↦ ((hω D hD rHat hpi hmle hfh).trans_eq
    (by dsimp [κ]; ring_nf)).trans ((sqrt_six_le_four hκn hζp.le (Nat.cast_pos.mpr hN)).trans_eq
      (by ring))⟩

/-- **`ℝ≥0∞` form of `thm:main` (`known.tex`, lines 103–110)** without assuming
`rewardConc ... ≠ ⊤`: with probability at least `1 - δ`, the suboptimality gap of `FREEHAND`
with slack `ζ = Real.log (2 * Real.exp 1 * N_G / δ)` is bounded by
`ENNReal.ofReal (4 * κ) * rewardConc * ENNReal.ofReal (Real.sqrt (ζ / N))`. -/
theorem thm_main_repaired_ennreal {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ₀ μ₁ μRef : PMF (Traj S A H)) (PStar : FhTransition S A)
    (πTar : FhHistoryPolicy S A) (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ) {rMax cMin δ : ℝ} (hrStar : rStar ∈ 𝒢r)
    (hbound : ∀ r ∈ 𝒢r, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) rMax) (hdiff : Differentiable ℝ Φ)
    (hcMin : 0 < cMin) (hderiv : ∀ x ∈ Set.Icc (-rMax) rMax, cMin ≤ deriv Φ x)
    (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hfin : condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ)) ≠ ⊤) :
    let N_G := (condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ))).toNat
    let ζ := Real.log (2 * Real.exp 1 * (N_G : ℝ) / δ)
    let κ := 1 / cMin
    ∃ E : Set (TrajDataset S A H N), MeasurableSet E ∧
      1 - δ ≤ (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N).real E ∧
      ∀ D ∈ E, ∀ rHat hpi, IsRewardMLE Φ hΦ 𝒢r D rHat →
        IsFreehandPolicy PStar μRef (rewardConfSet Φ hΦ 𝒢r D rHat ζ) hpi →
        ENNReal.ofReal (fhTrajValue H rStar PStar πTar - fhTrajValue H rStar PStar hpi) ≤
          ENNReal.ofReal (4 * κ) * rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁ *
            ENNReal.ofReal (Real.sqrt (ζ / (N : ℝ))) := by
  intro N_G ζ κ; have hζp := zeta_pos_of_le_one Φ hΦ hrStar hfin hδ hδ1
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hκp : 0 < κ := one_div_pos.mpr hcMin
  exact if hCr : rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁ = ⊤ then
    ⟨Set.univ, MeasurableSet.univ,
      (by rw [Measure.real, measure_univ, ENNReal.toReal_one]; linarith), fun _ _ _ _ _ _ ↦ by
      rw [hCr, mul_assoc, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr
        (div_pos hζp hNp))).ne', ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      exact le_top⟩
  else by
    obtain ⟨E, hE, hP, hω⟩ := thm_main_repaired μ₀ μ₁ μRef PStar πTar Φ hΦ 𝒢r rStar
      hrStar hbound hdiff hcMin hderiv hCr hN hδ hδ1 hfin
    refine ⟨E, hE, hP, fun D hD rHat hpi hmle hfh ↦ ?_⟩
    have henn := ENNReal.ofReal_le_ofReal (hω D hD rHat hpi hmle hfh)
    rwa [ENNReal.ofReal_mul (mul_nonneg (by positivity) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hCr] at henn

/-- **Verbatim `known.tex:103–110` specialization for `δ ∈ (0, 1 / 2]`**:
using `ζ = 5 * Real.log (N_G / δ)`, with probability at least `1 - δ`,
`fhTrajValue H rStar PStar πTar - fhTrajValue H rStar PStar hpi ≤
  Real.sqrt (30 * C_r^2 * κ^2 * Real.log (N_G / δ) / N)`. -/
theorem thm_main_of_le_half {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ₀ μ₁ μRef : PMF (Traj S A H)) (PStar : FhTransition S A)
    (πTar : FhHistoryPolicy S A) (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ) {rMax cMin δ : ℝ} (hrStar : rStar ∈ 𝒢r)
    (hbound : ∀ r ∈ 𝒢r, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) rMax) (hdiff : Differentiable ℝ Φ)
    (hcMin : 0 < cMin) (hderiv : ∀ x ∈ Set.Icc (-rMax) rMax, cMin ≤ deriv Φ x)
    (hCr : rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁ ≠ ⊤)
    (hN : 0 < N) (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hfin : condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ)) ≠ ⊤) :
    let N_G := (condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ))).toNat
    let ζ := 5 * Real.log ((N_G : ℝ) / δ)
    ∃ E : Set (TrajDataset S A H N), MeasurableSet E ∧
      1 - δ ≤ (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N).real E ∧
      ∀ D ∈ E, ∀ rHat hpi, IsRewardMLE Φ hΦ 𝒢r D rHat →
        IsFreehandPolicy PStar μRef (rewardConfSet Φ hΦ 𝒢r D rHat ζ) hpi →
        fhTrajValue H rStar PStar πTar - fhTrajValue H rStar PStar hpi ≤
          Real.sqrt (30 * (rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁).toReal ^ 2 *
            (1 / cMin) ^ 2 * Real.log ((N_G : ℝ) / δ) / (N : ℝ)) := by
  intro N_G ζ; have hζ_ge : Real.log (2 * Real.exp 1 * (N_G : ℝ) / δ) ≤ ζ := by
    have hNG : (1 : ℝ) ≤ N_G := Nat.one_le_cast.mpr (ng_pos_of_mem Φ hΦ hfin hrStar)
    have hl2 := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ N_G / δ by
      rw [le_div_iff₀ hδ]; nlinarith)
    have hexp : (1 : ℝ) < 3 * Real.log 2 := by
      have h2 := Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans
        (by norm_num : (2.7182818286 : ℝ) < (2 : ℝ) ^ (3 : ℕ)))
      rwa [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at h2
    have hsp : Real.log (2 * Real.exp 1 * (N_G : ℝ) / δ) =
        1 + Real.log 2 + Real.log ((N_G : ℝ) / δ) := by
      rw [show 2 * Real.exp 1 * (N_G : ℝ) / δ = (Real.exp 1 * 2) * ((N_G : ℝ) / δ) by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (Real.exp_pos 1).ne'
        two_ne_zero, Real.log_exp]
    dsimp [ζ]; linarith
  obtain ⟨E, hE, hP, hω⟩ := thm_main_pop_of_zeta_ge μ₀ μ₁ μRef PStar πTar Φ hΦ 𝒢r rStar hrStar
    hbound hdiff hcMin hderiv hCr hN hδ hfin hζ_ge
  exact ⟨E, hE, hP, fun D hD rHat hpi hmle hfh ↦
    (hω D hD rHat hpi hmle hfh).trans_eq (by dsimp [ζ]; ring_nf)⟩

end MainTheoremSection

/-! ### 4. Concentrability Properties, Empirical `C'_r`, and Linear Specialization -/

section ConcentrabilityAndLinear

/-- Setting `μRef` to `fhTrajPMF H PStar πTar` makes `rewardConc` vanish identically. -/
theorem rewardConc_self_eq_zero {S : Type u} {A : Type v} {H : ℕ} [Fintype S] [Fintype A]
    (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ) (PStar : FhTransition S A)
    (πTar : FhHistoryPolicy S A) (μ₀ μ₁ : PMF (Traj S A H)) :
    rewardConc 𝒢r rStar PStar πTar (fhTrajPMF H PStar πTar) μ₀ μ₁ = 0 := by
  rw [rewardConc_def]; refine le_antisymm (iSup_le fun r ↦ ?_) bot_le
  rw [← traj_diff_eq_double_sum, expReward_fhTrajPMF_eq, expReward_fhTrajPMF_eq, sub_self,
    sub_self, sub_zero, ENNReal.ofReal_zero, ENNReal.zero_div]

/-- Deterministic reference-dominance property (`known.tex:112–116`): whenever `rStar ∈ R` and
rewards in `R` are bounded, `FREEHAND` with `μRef = fhTrajPMF H PStar πTar` achieves value at
least `fhTrajValue H rStar PStar πTar`. -/
theorem freehand_reference_dominance_of_mem {S : Type u} {A : Type v} {H : ℕ}
    [Fintype S] [Fintype A] (PStar : FhTransition S A) (πTar hpi : FhHistoryPolicy S A)
    {R : Set (Traj S A H → ℝ)} {rStar : Traj S A H → ℝ} {rMax : ℝ} (hrStar : rStar ∈ R)
    (hbound : ∀ r ∈ R, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) rMax)
    (hfh : IsFreehandPolicy PStar (fhTrajPMF H PStar πTar) R hpi) :
    fhTrajValue H rStar PStar πTar ≤ fhTrajValue H rStar PStar hpi := by
  linarith [freehand_subopt_le_of_bound hrStar hbound PStar πTar hpi (fhTrajPMF H PStar πTar) hfh
    fun r _ ↦ by simp_rw [expReward_fhTrajPMF_eq, sub_self]; rfl]

/-- High-probability reference-dominance guarantee (`known.tex:112–116`) on `E₁`: with
probability at least `1 - δ / 2`, `rStar ∈ rewardConfSet` and `FREEHAND` dominates `πTar`. -/
theorem freehand_reference_dominance {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ₀ μ₁ : PMF (Traj S A H)) (PStar : FhTransition S A)
    (πTar : FhHistoryPolicy S A) (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ) {rMax δ : ℝ} (hrStar : rStar ∈ 𝒢r)
    (hbound : ∀ r ∈ 𝒢r, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) rMax) (hN : 0 < N) (hδ : 0 < δ)
    (hfin : condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ)) ≠ ⊤) :
    let N_G := (condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ))).toNat
    let ζ := Real.log (2 * Real.exp 1 * (N_G : ℝ) / δ)
    ∃ E₁ : Set (TrajDataset S A H N), MeasurableSet E₁ ∧
      1 - δ / 2 ≤ (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N).real E₁ ∧
      ∀ D ∈ E₁, ∀ (rHat : Traj S A H → ℝ) (hpi : FhHistoryPolicy S A),
        IsRewardMLE Φ hΦ 𝒢r D rHat →
        IsFreehandPolicy PStar (fhTrajPMF H PStar πTar)
          (rewardConfSet Φ hΦ 𝒢r D rHat ζ) hpi →
        rStar ∈ rewardConfSet Φ hΦ 𝒢r D rHat ζ ∧
          fhTrajValue H rStar PStar πTar ≤ fhTrajValue H rStar PStar hpi := by
  intro N_G ζ; obtain ⟨E₁, hE₁, hP₁, _, hω₁⟩ := lem_mle_repaired μ₀ μ₁ Φ hΦ 𝒢r rStar hN hδ hfin
  refine ⟨E₁, hE₁, hP₁, fun D hD rHat hpi hmle hfh ↦ ?_⟩
  have hm := mem_rewardConfSet_of_mle_logLik hrStar hmle (hω₁ D hD).1 (hω₁ D hD).2.1
  exact ⟨hm, freehand_reference_dominance_of_mem PStar πTar hpi hm
    (fun r hr τ ↦ hbound r (mem_rewardConfSet_iff.mp hr).1 τ) hfh⟩

/-- Squared `rewardConc` with `μRef = μ₁` is bounded by `trajConc H PStar πTar μ₀` in `ℝ≥0∞`. -/
theorem rewardConc_sq_le_trajConc {S : Type u} {A : Type v} {H : ℕ} [Fintype S] [Fintype A]
    (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ) (PStar : FhTransition S A)
    (πTar : FhHistoryPolicy S A) (μ₀ μ₁ : PMF (Traj S A H)) :
    (rewardConc 𝒢r rStar PStar πTar μ₁ μ₀ μ₁) ^ 2 ≤ trajConc H PStar πTar μ₀ := by
  exact if htr : trajConc H PStar πTar μ₀ = ⊤ then htr ▸ le_top else by
    let C := (trajConc H PStar πTar μ₀).toReal; have hC : 0 ≤ C := ENNReal.toReal_nonneg
    have hd_le : ∀ τ₀, (fhTrajPMF H PStar πTar τ₀).toReal ≤ C * (μ₀ τ₀).toReal := fun τ₀ ↦ by
      have hdiv := trajConc_def H PStar πTar μ₀ ▸
        le_iSup (fun τ ↦ fhTrajPMF H PStar πTar τ / μ₀ τ) τ₀
      simpa [C, ENNReal.toReal_mul] using ENNReal.toReal_mono
        (ENNReal.mul_ne_top htr (PMF.apply_ne_top _ _))
        (if h0 : μ₀ τ₀ = 0 then if hd0 : fhTrajPMF H PStar πTar τ₀ = 0 then by simp [hd0]
          else absurd (top_le_iff.mp (by rwa [h0, ENNReal.div_zero hd0] at hdiv)) htr
        else (ENNReal.div_le_iff h0 (PMF.apply_ne_top _ _)).mp hdiv)
    refine (pow_le_pow_left' (rewardConc_def 𝒢r rStar PStar πTar μ₁ μ₀ μ₁ ▸ iSup_le fun r ↦ by
      let d := fun τ₀ ↦ (fhTrajPMF H PStar πTar τ₀).toReal; let m₁ := fun τ₁ ↦ (μ₁ τ₁).toReal
      let Δ := fun τ₀ τ₁ ↦ rStar τ₀ - rStar τ₁ - r.1 τ₀ + r.1 τ₁
      let num := ∑ τ₀, ∑ τ₁, (d τ₀ * m₁ τ₁) * Δ τ₀ τ₁
      let denSq := ∑ τ₀, ∑ τ₁, ((μ₀ τ₀).toReal * m₁ τ₁) * (Δ τ₀ τ₁) ^ 2
      have hnn : ∀ τ₀ τ₁, 0 ≤ d τ₀ * m₁ τ₁ := fun _ _ ↦ by positivity
      have hcs : num ^ 2 ≤ C * denSq := by
        have h1 : ∑ p : Traj S A H × Traj S A H, (√(d p.1 * m₁ p.2)) ^ 2 = 1 := by
          simp_rw [fun p : Traj S A H × Traj S A H ↦ Real.sq_sqrt (hnn p.1 p.2),
            Fintype.sum_prod_type, ← Finset.mul_sum]; dsimp [d, m₁]; simp [PMF.sum_toReal_eq_one]
        have hcs1 : num ^ 2 ≤ ∑ p : Traj S A H × Traj S A H,
            (√(d p.1 * m₁ p.2) * Δ p.1 p.2) ^ 2 := by
          rw [show num = ∑ p : Traj S A H × Traj S A H, √(d p.1 * m₁ p.2) *
              (√(d p.1 * m₁ p.2) * Δ p.1 p.2) by
            rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun τ₀ _ ↦ Finset.sum_congr
              rfl fun τ₁ _ ↦ by rw [← mul_assoc, ← sq, Real.sq_sqrt (hnn τ₀ τ₁)]]
          exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq (by rw [h1, one_mul])
        refine hcs1.trans ?_; rw [Fintype.sum_prod_type]; dsimp [denSq]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun τ₀ _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun τ₁ _ ↦ ?_; rw [mul_pow, Real.sq_sqrt (hnn τ₀ τ₁)]
        exact (show d τ₀ * m₁ τ₁ * Δ τ₀ τ₁ ^ 2 = d τ₀ * (m₁ τ₁ * Δ τ₀ τ₁ ^ 2) by ring).trans_le
          ((mul_le_mul_of_nonneg_right (hd_le τ₀) (by positivity)).trans_eq (by ring))
      exact if hnum : num ≤ 0 then by
        rw [ENNReal.ofReal_eq_zero.mpr hnum, ENNReal.zero_div]; exact bot_le
      else by
        have hdenSq_pos : 0 < denSq := by
          by_contra h0; have hd0 : denSq = 0 := le_antisymm (not_lt.mp h0)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
          rw [hd0, mul_zero] at hcs; nlinarith [sq_pos_of_pos (lt_of_not_ge hnum)]
        have hdp := Real.sqrt_pos.mpr hdenSq_pos; rw [← ENNReal.ofReal_div_of_pos hdp]
        exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hdp).mpr
          (by rw [← Real.sqrt_mul hC]; exact Real.le_sqrt_of_sq_le hcs))) 2).trans_eq (by
      rw [sq, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt hC,
        ENNReal.ofReal_toReal htr])

/-- When `trajConc H PStar πTar μ₀ ≠ ⊤`, `rewardConc 𝒢r rStar PStar πTar μ₁ μ₀ μ₁` is bounded by
`ENNReal.ofReal (Real.sqrt (trajConc H PStar πTar μ₀).toReal)` (`known.tex:85`). -/
theorem rewardConc_le_sqrt_trajConc {S : Type u} {A : Type v} {H : ℕ} [Fintype S] [Fintype A]
    (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ) (PStar : FhTransition S A)
    (πTar : FhHistoryPolicy S A) (μ₀ μ₁ : PMF (Traj S A H)) (htr : trajConc H PStar πTar μ₀ ≠ ⊤) :
    rewardConc 𝒢r rStar PStar πTar μ₁ μ₀ μ₁ ≤
      ENNReal.ofReal (Real.sqrt (trajConc H PStar πTar μ₀).toReal) := by
  have hsq := rewardConc_sq_le_trajConc 𝒢r rStar PStar πTar μ₀ μ₁
  have hne : rewardConc 𝒢r rStar PStar πTar μ₁ μ₀ μ₁ ≠ ⊤ := fun htop ↦
    htr (top_le_iff.mp (by rwa [htop, sq, ENNReal.top_mul ENNReal.top_ne_zero] at hsq))
  have hreal := ENNReal.toReal_mono htr hsq; rw [ENNReal.toReal_pow] at hreal
  rw [← ENNReal.ofReal_toReal hne]; exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hreal)

private lemma quadForm_cauchy_schwarz {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    (v δ : Fin d → ℝ) : (v ⬝ᵥ δ) ^ 2 ≤ (v ⬝ᵥ M⁻¹ *ᵥ v) * (δ ⬝ᵥ M *ᵥ δ) :=
  if hv : v = 0 then by subst hv; simp else by
    have hap : 0 < v ⬝ᵥ M⁻¹ *ᵥ v := hM.inv.dotProduct_mulVec_pos hv
    have hmul : M *ᵥ (M⁻¹ *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
        Matrix.one_mulVec]
    let t := (v ⬝ᵥ δ) / (v ⬝ᵥ M⁻¹ *ᵥ v); let w := δ - t • (M⁻¹ *ᵥ v)
    have hnn := hM.posSemidef.dotProduct_mulVec_nonneg w
    have hcross : (M⁻¹ *ᵥ v) ⬝ᵥ (M *ᵥ δ) = v ⬝ᵥ δ := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        show Mᵀ = M by simpa using hM.isHermitian.eq, hmul]
    rw [show M *ᵥ w = M *ᵥ δ - t • v by
        dsimp [w]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hmul],
      star_trivial, show w ⬝ᵥ (M *ᵥ δ - t • v) = δ ⬝ᵥ M *ᵥ δ - (v ⬝ᵥ δ) ^ 2 / (v ⬝ᵥ M⁻¹ *ᵥ v) by
        dsimp [w]; rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
          smul_dotProduct, dotProduct_smul, dotProduct_smul, hcross, dotProduct_comm δ v,
          dotProduct_comm (M⁻¹ *ᵥ v) v]; dsimp [t]; field_simp [hap.ne']; ring,
      sub_nonneg, div_le_iff₀ hap] at hnn; linarith

/-- **Linear specialization (`known.tex`, lines 125–154)**:
for linear rewards `r τ = ∑ i, φ τ i * θ i` with positive-definite empirical feature-difference
covariance `(empFeatureCov φ D).PosDef`, `empRewardConc ≤ ENNReal.ofReal (linearConc ...)`. -/
theorem empRewardConc_le_linearConc {S : Type u} {A : Type v} {H N d : ℕ} [Fintype S] [Fintype A]
    (φ : Traj S A H → Fin d → ℝ) (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ)
    (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A) (μRef : PMF (Traj S A H))
    (D : TrajDataset S A H N)
    (hrStar : ∃ θStar : Fin d → ℝ, ∀ τ, rStar τ = ∑ i : Fin d, φ τ i * θStar i)
    (h𝒢r : ∀ r ∈ 𝒢r, ∃ θ : Fin d → ℝ, ∀ τ, r τ = ∑ i : Fin d, φ τ i * θ i)
    (hpos : (empFeatureCov φ D).PosDef) :
    empRewardConc 𝒢r rStar PStar πTar μRef D ≤
      ENNReal.ofReal (linearConc φ PStar πTar μRef D) := by
  rw [empRewardConc_def, linearConc_def]; refine iSup_le fun r ↦ ?_
  obtain ⟨θStar, hθStar⟩ := hrStar; obtain ⟨θ, hθ⟩ := h𝒢r r.1 r.2
  let δv := θStar - θ; let v := featureDiffMean φ PStar πTar μRef
  have hdl : ∀ τ₀ τ₁, rStar τ₀ - rStar τ₁ - r.1 τ₀ + r.1 τ₁ = ∑ i, (φ τ₀ i - φ τ₁ i) * δv i :=
    fun _ _ ↦ by
      simp_rw [hθStar, hθ, δv, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  have hnum_eq : ∑ τ₀, ∑ τ₁, ((fhTrajPMF H PStar πTar τ₀).toReal * (μRef τ₁).toReal) *
      (rStar τ₀ - rStar τ₁ - r.1 τ₀ + r.1 τ₁) = v ⬝ᵥ δv := by
    simp_rw [hdl, Finset.mul_sum]; conv_lhs => arg 2; ext τ₀; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [v]; rw [featureDiffMean_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hden_eq : (1 / (N : ℝ)) * ∑ n : Fin N, (rStar (D n).1.1 - rStar (D n).1.2 -
      r.1 (D n).1.1 + r.1 (D n).1.2) ^ 2 = δv ⬝ᵥ (empFeatureCov φ D *ᵥ δv) := by
    simp only [hdl, sq, dotProduct, Matrix.mulVec, empFeatureCov_apply, Finset.sum_mul,
      Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hnum_eq, hden_eq]; exact if hδv : δv = 0 then by rw [hδv]; simp else by
    have hsp := Real.sqrt_pos.mpr (by simpa using hpos.dotProduct_mulVec_pos hδv)
    rw [← ENNReal.ofReal_div_of_pos hsp]; refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hsp).mpr
      (by rw [← Real.sqrt_mul (by simpa using hpos.inv.posSemidef.dotProduct_mulVec_nonneg v)]
          exact Real.le_sqrt_of_sq_le (quadForm_cauchy_schwarz hpos v δv)))

/-- Deterministic empirical-concentrability suboptimality bound (`known.tex:125–154`):
on any dataset `D` satisfying the MLE log-likelihood ratio bound and the empirical TV bound
(with `empRewardConc ... ≠ ⊤`), `FREEHAND` satisfies the `4 * κ * C'_r * √(ζ / N)` guarantee. -/
theorem thm_main_emp_confSet_of_bounds {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    (μRef : PMF (Traj S A H)) (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A)
    (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (𝒢r : Set (Traj S A H → ℝ))
    (rStar : Traj S A H → ℝ) {rMax cMin ζ : ℝ} (hrStar : rStar ∈ 𝒢r)
    (hbound : ∀ r ∈ 𝒢r, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) rMax) (hdiff : Differentiable ℝ Φ)
    (hcMin : 0 < cMin) (hderiv : ∀ x ∈ Set.Icc (-rMax) rMax, cMin ≤ deriv Φ x) (hN : 0 < N)
    {D : TrajDataset S A H N} (hCr' : empRewardConc 𝒢r rStar PStar πTar μRef D ≠ ⊤)
    (hposStar : ∀ n : Fin N, 0 < (prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal)
    (hmle_bd : ∀ r ∈ 𝒢r, (∀ n : Fin N, 0 < (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) →
      ∑ n : Fin N, Real.log ((prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal /
        (prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal) ≤ ζ)
    (hemp_bd : ∀ r ∈ 𝒢r, (∀ n : Fin N, 0 < (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) →
      (1 / (N : ℝ)) * ∑ n : Fin N, (∑ b : Bool, |(prefPMF Φ hΦ r (D n).1.1 (D n).1.2 b).toReal -
        (prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 b).toReal|) ^ 2 ≤
      (8 / (N : ℝ)) * ∑ n : Fin N, Real.log
          ((prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 (D n).2).toReal /
            (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) + (16 / (N : ℝ)) * ζ)
    {rHat : Traj S A H → ℝ} {hpi : FhHistoryPolicy S A} (hmle : IsRewardMLE Φ hΦ 𝒢r D rHat)
    (hfh : IsFreehandPolicy PStar μRef (rewardConfSet Φ hΦ 𝒢r D rHat ζ) hpi) :
    let κ := 1 / cMin
    fhTrajValue H rStar PStar πTar - fhTrajValue H rStar PStar hpi ≤
      4 * κ * (empRewardConc 𝒢r rStar PStar πTar μRef D).toReal * Real.sqrt (ζ / (N : ℝ)) := by
  intro κ; have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hκp := one_div_pos.mpr hcMin
  have hζ_nn : 0 ≤ ζ := by
    have h0 := hemp_bd rStar hrStar hposStar
    simp only [sub_self, abs_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, div_self (hposStar _).ne', Real.log_one,
      zero_add] at h0
    exact nonneg_of_mul_nonneg_right h0 (div_pos (by norm_num : (0 : ℝ) < 16) hNp)
  refine (thm_main_core μRef PStar πTar Φ hΦ 𝒢r rStar hrStar hbound
    (fun r ↦ (1 / (N : ℝ)) * ∑ n : Fin N, (rStar (D n).1.1 - rStar (D n).1.2 -
      r (D n).1.1 + r (D n).1.2) ^ 2) hCr'
    (fun r hr ↦ empRewardConc_def 𝒢r rStar PStar πTar μRef D ▸ le_iSup_of_le ⟨r, hr⟩ le_rfl)
    hposStar hmle_bd (fun r hr hposr hlik ↦ calc
      _ ≤ (κ ^ 2 / 4) * ((1 / (N : ℝ)) * ∑ n : Fin N, (∑ b : Bool, |(prefPMF Φ hΦ r (D n).1.1
            (D n).1.2 b).toReal - (prefPMF Φ hΦ rStar (D n).1.1 (D n).1.2 b).toReal|) ^ 2) := by
          rw [mul_left_comm (κ ^ 2 / 4) (1 / (N : ℝ))]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n _ ↦ sq_diff_reward_le_of_tv_pt
            Φ hΦ hcMin (hbound rStar hrStar) (hbound r hr) hdiff hderiv (D n).1.1 (D n).1.2
      _ ≤ _ := (mul_le_mul_of_nonneg_left ((hemp_bd r hr hposr).trans
          (twentyfour_div_n_le hNp hlik le_rfl)) (by positivity)).trans_eq (by ring))
    hmle hfh).trans ((mul_le_mul_of_nonneg_left (sqrt_six_le_four hκp.le hζ_nn hNp)
      ENNReal.toReal_nonneg).trans_eq (by ring))

/-- High-probability empirical-concentrability (`C'_r`) variant of `thm:main`
(`known.tex:125–154`): with probability at least `1 - δ`, for any `D ∈ E` with
`empRewardConc ... ≠ ⊤`, `FREEHAND` achieves suboptimality at most
`4 * κ * (empRewardConc ...).toReal * √(ζ / N)`. -/
theorem thm_main_emp_confSet {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ₀ μ₁ μRef : PMF (Traj S A H)) (PStar : FhTransition S A)
    (πTar : FhHistoryPolicy S A) (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ) {rMax cMin δ : ℝ} (hrStar : rStar ∈ 𝒢r)
    (hbound : ∀ r ∈ 𝒢r, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) rMax) (hdiff : Differentiable ℝ Φ)
    (hcMin : 0 < cMin) (hderiv : ∀ x ∈ Set.Icc (-rMax) rMax, cMin ≤ deriv Φ x)
    (hN : 0 < N) (hδ : 0 < δ)
    (hfin : condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ)) ≠ ⊤) :
    let N_G := (condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ))).toNat
    let ζ := Real.log (2 * Real.exp 1 * (N_G : ℝ) / δ)
    ∃ E : Set (TrajDataset S A H N), MeasurableSet E ∧
      1 - δ ≤ (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N).real E ∧
      ∀ D ∈ E, empRewardConc 𝒢r rStar PStar πTar μRef D ≠ ⊤ →
        ∀ (rHat : Traj S A H → ℝ) (hpi : FhHistoryPolicy S A),
          IsRewardMLE Φ hΦ 𝒢r D rHat →
          IsFreehandPolicy PStar μRef (rewardConfSet Φ hΦ 𝒢r D rHat ζ) hpi →
          fhTrajValue H rStar PStar πTar - fhTrajValue H rStar PStar hpi ≤
            4 * (1 / cMin) * (empRewardConc 𝒢r rStar PStar πTar μRef D).toReal *
              Real.sqrt (ζ / (N : ℝ)) := by
  dsimp only; obtain ⟨E₁, hE₁, _, hPE₁, hω₁⟩ := lem_mle_repaired μ₀ μ₁ Φ hΦ 𝒢r rStar hN hδ hfin
  obtain ⟨E₂', hE₂', _, hPE₂', hω₂'⟩ := lem_emp_tv_repaired μ₀ μ₁ Φ hΦ 𝒢r rStar hN hδ hfin
  obtain ⟨hE_meas, hE_prob⟩ := event_inter_prob hδ hE₁ hE₂' hPE₁ hPE₂'
  exact ⟨E₁ ∩ E₂', hE_meas, hE_prob, fun D hD hCr' rHat hpi hmle hfh ↦
    thm_main_emp_confSet_of_bounds μRef PStar πTar Φ hΦ 𝒢r rStar hrStar hbound hdiff hcMin hderiv
      hN hCr' (hω₁ D hD.1).1 (hω₁ D hD.1).2.1 (hω₂' D hD.2).2 hmle hfh⟩

end ConcentrabilityAndLinear

/-! ### 5. Joint Non-Vacuity Witness -/

section NonVacuityWitness

private lemma sum_pure_mul {α β : Type*} [Fintype α] [Fintype β] (a : α) (b : β)
    (f : α → β → ℝ) :
    ∑ x : α, ∑ y : β, ((PMF.pure a x).toReal * (PMF.pure b y).toReal) * f x y = f a b := by
  rw [Finset.sum_eq_single a (fun _ _ h ↦ by simp [h]) (by simp),
    Finset.sum_eq_single b (fun _ _ h ↦ by simp [h]) (by simp)]; simp

/-- Joint non-vacuity witness showing that all standing hypotheses of `thm_main_repaired` hold
simultaneously on a nontrivial finite MDP (`S = Bool, A = Bool, H = 1, N = 1, δ = 1/2`) with
strictly positive `rewardConc` and `IsRewardMLE` / `IsFreehandPolicy` attainment. -/
theorem exists_freehand_known_nonvacuous_witness :
    ∃ (μ₀ μ₁ μRef : PMF (Traj Bool Bool 1)) (PStar : FhTransition Bool Bool)
      (πTar hpi : FhHistoryPolicy Bool Bool) (𝒢r : Set (Traj Bool Bool 1 → ℝ))
      (rStar rHat : Traj Bool Bool 1 → ℝ) (D : TrajDataset Bool Bool 1 1)
      (E : Set (TrajDataset Bool Bool 1 1)),
      let hΦ : ∀ x : ℝ, Real.sigmoid x ∈ Set.Icc (0 : ℝ) 1 :=
        fun x ↦ ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩
      let N_G := (condBracketingNumber (prefClass Real.sigmoid hΦ 𝒢r) (1 / (1 : ℝ))).toNat
      let ζ := Real.log (2 * Real.exp 1 * (N_G : ℝ) / (1 / 2))
      rStar ∈ 𝒢r ∧ (∀ r ∈ 𝒢r, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) (1 / 4)) ∧
      condBracketingNumber (prefClass Real.sigmoid hΦ 𝒢r) (1 / (1 : ℝ)) ≠ ⊤ ∧
      rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁ ≠ ⊤ ∧
      0 < (rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁).toReal ∧ MeasurableSet E ∧
      (1 - (1 / 2 : ℝ)) ≤ (trajDatasetMeasure μ₀ μ₁ Real.sigmoid hΦ rStar 1).real E ∧
      D ∈ E ∧ IsRewardMLE Real.sigmoid hΦ 𝒢r D rHat ∧
      IsFreehandPolicy PStar μRef (rewardConfSet Real.sigmoid hΦ 𝒢r D rHat ζ) hpi ∧
      fhTrajValue 1 rStar PStar πTar - fhTrajValue 1 rStar PStar hpi ≤
        4 * (1 / (1 / 16 : ℝ)) * (rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁).toReal *
          Real.sqrt (ζ / 1) := by
  classical
  let PStar : FhTransition Bool Bool := ⟨PMF.pure false, fun _ _ _ ↦ PMF.pure false⟩
  let πTar : FhHistoryPolicy Bool Bool := fun _ _ ↦ PMF.pure true
  let τStar : Traj Bool Bool 1 := fun _ ↦ (false, true)
  let rStar : Traj Bool Bool 1 → ℝ := fun τ ↦ if (τ 0).1 then 0 else (1 / 4 : ℝ)
  let 𝒢r : Set (Traj Bool Bool 1 → ℝ) := {ceRStar, ceR1, rStar}
  have hbound : ∀ r ∈ 𝒢r, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    rintro r (rfl | rfl | rfl) τ <;> [exact ce_class_bounded ceRStar (Or.inl rfl) τ;
      exact ce_class_bounded ceR1 (Or.inr (Or.inl rfl)) τ;
      (dsimp [rStar]; split_ifs <;> norm_num)]
  have hfin : condBracketingNumber (prefClass Real.sigmoid ceHPhi 𝒢r) (1 / ((1 : ℕ) : ℝ)) ≠
      ⊤ := by
    rw [Nat.cast_one, ce_bracketing_one_of_bounded ⟨rStar, Or.inr (Or.inr rfl)⟩ hbound]; simp
  have htraj_tar : fhTrajPMF 1 PStar πTar = PMF.pure τStar := by
    rw [fhTrajPMF_succ, fhPrefixPMF_zero, PMF.bind_map]
    simp only [PStar, πTar, PMF.pure_bind, PMF.pure_map, Function.comp_apply]
    exact congrArg PMF.pure (funext fun i ↦ by
      rw [show i = Fin.last 0 from Fin.ext (by omega), Fin.snoc_last])
  have hCr_eq : rewardConc 𝒢r rStar PStar πTar ceMu1 ceMu0 ceMu1 = 1 := by
    rw [rewardConc_def]
    refine le_antisymm (iSup_le fun r ↦ ?_) (le_iSup_of_le ⟨ceRStar, Or.inl rfl⟩ ?_)
    · rw [htraj_tar, ceMu1, sum_pure_mul, ceMu0, sum_pure_mul, Real.sqrt_sq_eq_abs,
        show r.1 τStar = r.1 ceTau0 by rcases r.2 with h | h | h <;>
          [simp [h, ceRStar]; simp [h, ceR1, τStar, ceTau0];
            (rw [Set.mem_singleton_iff.mp h]; simp [rStar, τStar, ceTau0])],
        show rStar τStar = rStar ceTau0 by simp [rStar, τStar, ceTau0]]
      set Δ := rStar ceTau0 - rStar ceTau1 - r.1 ceTau0 + r.1 ceTau1
      exact if h : Δ ≤ 0 then by simp [ENNReal.ofReal_eq_zero.mpr h] else by
        have hp := lt_of_not_ge h; rw [abs_of_pos hp,
          ENNReal.div_self (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
    · rw [htraj_tar, ceMu1, sum_pure_mul, ceMu0, sum_pure_mul, Real.sqrt_sq_eq_abs,
        show rStar τStar - rStar ceTau1 - ceRStar τStar + ceRStar ceTau1 = 1 / 4 by
          simp [rStar, ceRStar, τStar, ceTau1],
        show |rStar ceTau0 - rStar ceTau1 - ceRStar ceTau0 + ceRStar ceTau1| = 1 / 4 by
          simp [rStar, ceRStar, ceTau0, ceTau1],
        ENNReal.div_self (by norm_num) ENNReal.ofReal_ne_top]
  have hCr_ne : rewardConc 𝒢r rStar PStar πTar ceMu1 ceMu0 ceMu1 ≠ ⊤ := by rw [hCr_eq]; simp
  obtain ⟨E, hE_meas, hE_prob, hω⟩ := thm_main_repaired ceMu0 ceMu1 ceMu1 PStar πTar Real.sigmoid
    ceHPhi 𝒢r rStar (Or.inr (Or.inr rfl)) hbound
    (fun x ↦ (Real.hasDerivAt_sigmoid x).differentiableAt) (by norm_num : (0 : ℝ) < 1 / 16)
    ce_deriv_sigmoid_ge hCr_ne (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hfin
  obtain ⟨D, hDE⟩ : E.Nonempty := by
    by_contra he; rw [Set.not_nonempty_iff_eq_empty.mp he, measureReal_empty] at hE_prob; linarith
  obtain ⟨rHat, hrHat, hmax⟩ := ({ceRStar, ceR1, rStar} : Finset (Traj Bool Bool 1 → ℝ))
    |>.exists_max_image (fun r ↦ rewardLogLik Real.sigmoid ceHPhi r D) ⟨ceRStar, by simp⟩
  have hmle : IsRewardMLE Real.sigmoid ceHPhi 𝒢r D rHat := (isRewardMLE_iff _ _ _ _ _).mpr
    ⟨by simpa [𝒢r] using hrHat, fun r hr ↦ hmax r (by simpa [𝒢r] using hr)⟩
  have hval_const : ∀ (π : FhHistoryPolicy Bool Bool) (r : Traj Bool Bool 1 → ℝ), r ∈ 𝒢r →
      fhTrajValue 1 r PStar π = r τStar := fun π r hr ↦ by
    let f : Bool → Traj Bool Bool 1 := fun a ↦ Fin.snoc Fin.elim0 (false, a)
    have hpmf : fhTrajPMF 1 PStar π = (π 0 (Fin.elim0, false)).map f := by
      rw [fhTrajPMF_succ, fhPrefixPMF_zero, PMF.bind_map]; simp [PStar, f]
    rw [fhTrajValue_def, hpmf]; simp_rw [show ∀ τ, ((π 0 (Fin.elim0, false)).map f τ).toReal =
        ∑ a : Bool, if τ = f a then (π 0 (Fin.elim0, false) a).toReal else 0 from fun τ ↦ by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp, Finset.sum_mul]
    rw [Finset.sum_comm]; trans ∑ a : Bool, ((π 0 (Fin.elim0, false)) a).toReal * r τStar
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single (f a) (fun _ _ h ↦ by simp [h]) (by simp)]; simp only [↓reduceIte]
      congr 1; have hf0 : (f a 0).1 = false := by
        dsimp [f]; rw [show (0 : Fin 1) = Fin.last 0 from Fin.ext rfl, Fin.snoc_last]
      rcases hr with rfl | rfl | rfl <;> simp [ceRStar, ceR1, rStar, τStar, hf0]
    · rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  let ζ : ℝ := Real.log (2 * Real.exp 1 * ((condBracketingNumber
    (prefClass Real.sigmoid ceHPhi 𝒢r) (1 / (1 : ℝ))).toNat : ℝ) / (1 / 2))
  have hfh : IsFreehandPolicy PStar ceMu1 (rewardConfSet Real.sigmoid ceHPhi 𝒢r D rHat ζ) πTar :=
    (isFreehandPolicy_iff _ _ _ _).mpr fun π ↦ ciInf_mono (bddBelow_freehandObj (fun r hr τ ↦
      hbound r (mem_rewardConfSet_iff.mp hr).1 τ) PStar ceMu1 π) fun r ↦ by
        rw [hval_const π r.1 (mem_rewardConfSet_iff.mp r.2).1,
          hval_const πTar r.1 (mem_rewardConfSet_iff.mp r.2).1]
  have hω_D := hω D hDE rHat πTar hmle (by simpa [ζ] using hfh)
  simp only [Nat.cast_one] at hfin hE_prob hω_D
  exact ⟨ceMu0, ceMu1, ceMu1, PStar, πTar, πTar, 𝒢r, rStar, rHat, D, E, Or.inr (Or.inr rfl),
    hbound, hfin, hCr_ne, by simp [hCr_eq], hE_meas, hE_prob, hDE, hmle, hfh, hω_D⟩

end NonVacuityWitness

end Papers.arxiv_2305_14816

end
end
