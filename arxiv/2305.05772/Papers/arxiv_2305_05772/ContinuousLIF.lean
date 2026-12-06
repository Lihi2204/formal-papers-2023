module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard A. Moser, Michael Lunglmayr,
   "Spiking Neural Networks in the Alexiewicz Topology: A New Perspective on Analysis and Error
   Bounds", arXiv:2305.05772 (v1), https://arxiv.org/abs/2305.05772v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.AlexiewiczNorm.Basic
public import PaperLib.Analysis.LocallyConvex.AlexiewiczNorm.Continuum
public import PaperLib.MeasureTheory.Integral.PiecewiseLeibniz

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Order.Interval.Finite

/-!
# Genuine Continuous-Time Leaky Integrate-and-Fire Quantization

Formalizes the continuous-time leaky integrate-and-fire (LIF) operator `continuousLif` defined via
recursive first-hitting times and proves Theorem 1
(Eq. (13), `AlexSNN.tex:476-506`) for compactly supported piecewise continuous
functions. Companion sharpness counterexamples, multi-spike witnesses, and mean-value grid
discretizations live in `Papers/arxiv_2305_05772/MeanValueGrid.lean`.

## Main declarations

* `Papers.arxiv_2305_05772.dampedIntegralFrom`: causal exponentially damped integral primitive
  from a base time `t₀` to `t`, with semigroup step identity, continuity, tail decay, and Lipschitz
  estimate on `[0, T]`.
* `Papers.arxiv_2305_05772.nextSpikeTime`, `Papers.arxiv_2305_05772.continuousLifTime`,
  `Papers.arxiv_2305_05772.continuousLifSpike`, `Papers.arxiv_2305_05772.continuousLif`:
  genuine continuous-time first-hitting-time LIF operator on `[0, T]`.
* `Papers.arxiv_2305_05772.continuousLifTime_terminates`,
  `Papers.arxiv_2305_05772.continuousLif_eq_sum_spikes`,
  `Papers.arxiv_2305_05772.continuousLif_support_subset_Ioc`,
  `Papers.arxiv_2305_05772.continuousLif_amplitudes_eq_pm`,
  `Papers.arxiv_2305_05772.continuousLif_pointwise_lt`,
  `Papers.arxiv_2305_05772.continuousLif_quantization`: termination, spike-sum expansion,
  support in `(0, T]`, `±ϑ` amplitudes, pointwise `< ϑ` discrepancy bound on `[0, ∞)`, and global
  Alexiewicz discrepancy bound `≤ ϑ`.
-/

public section

open Finset Function Set Filter Topology MeasureTheory PaperLib PaperLib.MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_05772

private lemma finsupp_finset_sum_apply {ι β M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → (β →₀ M)) (a : β) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

/-! ### Damped Integral Primitive from `t₀` to `t` -/

/-- Causal exponentially damped integral primitive `∫ s in t₀..t, dampedKernel α (t - s) * f s`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dampedIntegralFrom (α : ℝ≥0∞) (f : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  ∫ s in t₀..t, dampedKernel α (t - s) * f s

/-- Definitional unfolding of `dampedIntegralFrom`. -/
theorem dampedIntegralFrom_def (α : ℝ≥0∞) (f : ℝ → ℝ) (t₀ t : ℝ) :
    dampedIntegralFrom α f t₀ t = ∫ s in t₀..t, dampedKernel α (t - s) * f s := rfl

@[simp]
theorem dampedIntegralFrom_self (α : ℝ≥0∞) (f : ℝ → ℝ) (t₀ : ℝ) :
    dampedIntegralFrom α f t₀ t₀ = 0 := by
  rw [dampedIntegralFrom_def, intervalIntegral.integral_same]

@[simp]
theorem dampedIntegralFrom_zero_left (α : ℝ≥0∞) (f : ℝ → ℝ) (t : ℝ) :
    dampedIntegralFrom α f 0 t = dampedIntegral α f t := by
  rw [dampedIntegralFrom_def, dampedIntegral_def]

@[simp]
theorem dampedIntegralFrom_top_param (f : ℝ → ℝ) (t₀ t : ℝ) :
    dampedIntegralFrom ⊤ f t₀ t = 0 := by
  rw [dampedIntegralFrom_def]
  refine intervalIntegral.integral_zero_ae ?_
  have hne : ∀ᵐ s ∂volume, s ≠ t := by rw [ae_iff]; simp
  filter_upwards [hne] with s hst _
  rw [dampedKernel_top, ite_eq_right (sub_ne_zero.mpr hst.symm), zero_mul]

/-- Semigroup decomposition `dampedIntegral α f t = K_α(t - t₀) * dampedIntegral α f t₀ +
dampedIntegralFrom α f t₀ t` for `0 ≤ t₀ ≤ t`. -/
theorem dampedIntegral_eq_add_dampedIntegralFrom (α : ℝ≥0∞) {f : ℝ → ℝ} {t₀ t : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀t : t₀ ≤ t) (hf : IntervalIntegrable f volume 0 t) :
    dampedIntegral α f t =
      dampedKernel α (t - t₀) * dampedIntegral α f t₀ + dampedIntegralFrom α f t₀ t := by
  rw [dampedIntegralFrom_def]
  exact dampedIntegral_step α ht₀ ht₀t hf

private lemma dampedIntegralFrom_eq_mul_exp {α : ℝ≥0∞} (hα : α ≠ ⊤) (f : ℝ → ℝ) (t₀ t : ℝ) :
    dampedIntegralFrom α f t₀ t =
      Real.exp (-(α.toReal * t)) * ∫ s in t₀..t, Real.exp (α.toReal * s) * f s := by
  rw [dampedIntegralFrom_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [dampedKernel_of_ne_top hα, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Continuity of `t ↦ dampedIntegralFrom α f t₀ t` on `[t₀, T]` for `α ≠ ⊤` and piecewise
continuous `f` on `[0, T]`. -/
theorem continuousOn_dampedIntegralFrom {α : ℝ≥0∞} (hα : α ≠ ⊤) {f : ℝ → ℝ} {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hf : IsPiecewiseContDiffOn 0 f 0 T) :
    ContinuousOn (dampedIntegralFrom α f t₀) (Set.Icc t₀ T) := by
  have hexp_c : Continuous (fun s : ℝ ↦ Real.exp (α.toReal * s)) := by fun_prop
  have hexp_pw : IsPiecewiseContDiffOn 0 (fun s ↦ Real.exp (α.toReal * s) * f s) 0 T :=
    ((contDiff_zero.mpr hexp_c).isPiecewiseContDiffOn 0 T).mul hf
  have hprim := (hexp_pw.continuousOn_primitive ⟨ht₀, ht₀T⟩).mono (Set.Icc_subset_Icc ht₀ le_rfl)
  have hexp_cont : ContinuousOn (fun t ↦ Real.exp (-(α.toReal * t))) (Set.Icc t₀ T) := by fun_prop
  exact (hexp_cont.mul hprim).congr fun t _ ↦ dampedIntegralFrom_eq_mul_exp hα f t₀ t

private lemma intervalIntegrable_Icc_vanish {f : ℝ → ℝ} {t₀ T t : ℝ} (ht₀ : 0 ≤ t₀)
    (ht₀T : t₀ ≤ T) (ht : T ≤ t) (hf : IsPiecewiseContDiffOn 0 f 0 T)
    (hvan : ∀ s ∉ Set.Icc 0 T, f s = 0) :
    IntervalIntegrable f volume t₀ t := by
  have h1 : IntervalIntegrable f volume t₀ T :=
    hf.intervalIntegrable ⟨ht₀, ht₀T⟩ ⟨ht₀.trans ht₀T, le_rfl⟩
  have h2 : IntervalIntegrable f volume T t := by
    refine (IntervalIntegrable.zero (μ := volume) (a := T) (b := t)).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le ht]
    exact Eventually.of_forall fun s hs ↦ (hvan s fun hmem ↦ not_le_of_gt hs.1 hmem.2).symm
  exact h1.trans h2

/-- Exponential tail decay of `dampedIntegralFrom α f t₀ t` for `t ≥ T` when `f` vanishes outside
`[0, T]`. -/
theorem dampedIntegralFrom_eq_mul_of_vanish (α : ℝ≥0∞) {f : ℝ → ℝ} {t₀ T t : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (ht : T ≤ t) (hf : IsPiecewiseContDiffOn 0 f 0 T)
    (hvan : ∀ s ∉ Set.Icc 0 T, f s = 0) :
    dampedIntegralFrom α f t₀ t = dampedKernel α (t - T) * dampedIntegralFrom α f t₀ T := by
  have hii := intervalIntegrable_Icc_vanish ht₀ ht₀T ht hf hvan
  have hf0T := hii.mono_set (Set.uIcc_subset_uIcc_left
    (by rw [Set.uIcc_of_le (ht₀T.trans ht)]; exact ⟨ht₀T, ht⟩))
  have hfTt := hii.mono_set (Set.uIcc_subset_uIcc_right
    (by rw [Set.uIcc_of_le (ht₀T.trans ht)]; exact ⟨ht₀T, ht⟩))
  rw [dampedIntegralFrom_def, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_dampedKernel_mul α t hf0T) (intervalIntegrable_dampedKernel_mul α t hfTt)]
  have htail : ∫ u in T..t, dampedKernel α (t - u) * f u = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    rw [Set.uIoc_of_le ht]
    exact Eventually.of_forall fun u hu ↦ by
      rw [hvan u (fun hmem ↦ not_le_of_gt hu.1 hmem.2), mul_zero]
  rw [htail, add_zero, dampedIntegralFrom_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le ht₀T] at hu
  rw [show t - u = (t - T) + (T - u) by ring,
    dampedKernel_add α (sub_nonneg.mpr ht) (sub_nonneg.mpr hu.2), mul_assoc]

private lemma exists_ae_bound_of_isPiecewiseContDiffOn {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : IsPiecewiseContDiffOn 0 f 0 T) :
    ∃ M : ℝ, 0 < M ∧ ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), |f s| ≤ M := by
  obtain ⟨S, hS⟩ := hf
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := S) (s := Set.Icc 0 T)
    (Q := fun c d ↦ ∃ M : ℝ, 0 < M ∧ ∀ᵐ s ∂volume.restrict (Set.Ioo c d), |f s| ≤ M)
    ?_ ?_ hT Subset.rfl
  · intro c d hcd hsub hdisj
    rcases hcd.eq_or_lt with rfl | hlt
    · exact ⟨1, zero_lt_one, by simp⟩
    · obtain ⟨g, hg, hfg⟩ := hS (hsub ⟨le_rfl, hlt.le⟩).1 hlt (hsub ⟨hlt.le, le_rfl⟩).2 hdisj
      obtain ⟨x₀, _, hx₀⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨c, left_mem_Icc.mpr hlt.le⟩ hg.continuousOn.abs
      refine ⟨max 1 |g x₀|, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun s hs ↦ by
        rw [hfg hs]; exact (hx₀ (Set.Ioo_subset_Icc_self hs)).trans (le_max_right _ _)
  · intro c m d _ _ _ ⟨M₁, hM₁, h₁⟩ ⟨M₂, hM₂, h₂⟩
    refine ⟨max M₁ M₂, lt_of_lt_of_le hM₁ (le_max_left _ _), ?_⟩
    rw [ae_restrict_iff' measurableSet_Ioo] at h₁ h₂ ⊢
    have hne : ∀ᵐ s ∂volume, s ≠ m := by rw [ae_iff]; simp
    filter_upwards [h₁, h₂, hne] with s hs₁ hs₂ hsm hscd
    rcases lt_or_gt_of_ne hsm with hlt | hgt
    · exact (hs₁ ⟨hscd.1, hlt⟩).trans (le_max_left _ _)
    · exact (hs₂ ⟨hgt, hscd.2⟩).trans (le_max_right _ _)

/-- Uniform Lipschitz bound `|dampedIntegralFrom α f a b| ≤ M * (b - a)` for `0 ≤ a ≤ b ≤ T`. -/
theorem exists_lipschitz_bound_dampedIntegralFrom (α : ℝ≥0∞) {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hf : IsPiecewiseContDiffOn 0 f 0 T) :
    ∃ M : ℝ, 0 < M ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      |dampedIntegralFrom α f a b| ≤ M * (b - a) := by
  obtain ⟨M, hM, hae⟩ := exists_ae_bound_of_isPiecewiseContDiffOn hT hf
  rw [ae_restrict_iff' measurableSet_Ioo] at hae
  refine ⟨M, hM, fun a b ha hab hb ↦ ?_⟩
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · rw [dampedIntegralFrom_def]
    have hne : ∀ᵐ s ∂volume, s ≠ T := by rw [ae_iff]; simp
    have hbound : ∀ᵐ s ∂volume, s ∈ Set.uIoc a b → ‖dampedKernel α (b - s) * f s‖ ≤ M := by
      filter_upwards [hae, hne] with s hs_ae hsT hs_uIoc
      rw [Set.uIoc_of_le hlt.le] at hs_uIoc
      have hs_Ioo : s ∈ Set.Ioo 0 T :=
        ⟨ha.trans_lt hs_uIoc.1, lt_of_le_of_ne (hs_uIoc.2.trans hb) hsT⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dampedKernel_nonneg α (b - s))]
      calc
        dampedKernel α (b - s) * |f s| ≤ 1 * M :=
          mul_le_mul (dampedKernel_le_one (sub_nonneg.mpr hs_uIoc.2)) (hs_ae hs_Ioo)
            (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    simpa [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt)] using
      intervalIntegral.norm_integral_le_of_norm_le_const_ae hbound

/-! ### Genuine Continuous-Time First-Hitting-Time LIF Operator -/

/-- Next firing time `inf {t ∈ [t₀, T] : |dampedIntegralFrom α f t₀ t| ≥ ϑ}`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nextSpikeTime (ϑ : ℝ) (α : ℝ≥0∞) (f : ℝ → ℝ) (T t₀ : ℝ) : Option ℝ :=
  let _ := Classical.propDecidable
    ({t ∈ Set.Icc t₀ T | ϑ ≤ |dampedIntegralFrom α f t₀ t|}).Nonempty
  if ({t ∈ Set.Icc t₀ T | ϑ ≤ |dampedIntegralFrom α f t₀ t|}).Nonempty then
    some (sInf {t ∈ Set.Icc t₀ T | ϑ ≤ |dampedIntegralFrom α f t₀ t|})
  else none

/-- Definitional unfolding of `nextSpikeTime`. -/
theorem nextSpikeTime_def (ϑ : ℝ) (α : ℝ≥0∞) (f : ℝ → ℝ) (T t₀ : ℝ) :
    nextSpikeTime ϑ α f T t₀ =
      @ite (Option ℝ)
        ({t ∈ Set.Icc t₀ T | ϑ ≤ |dampedIntegralFrom α f t₀ t|}).Nonempty
        (Classical.propDecidable _)
        (some (sInf {t ∈ Set.Icc t₀ T | ϑ ≤ |dampedIntegralFrom α f t₀ t|}))
        none := rfl

/-- Recursive sequence of continuous-time LIF firing timestamps. -/
@[expose, nolint defsWithUnderscore]
noncomputable def continuousLifTime (ϑ : ℝ) (α : ℝ≥0∞) (f : ℝ → ℝ) (T : ℝ) :
    ℕ → Option ℝ
  | 0 => some 0
  | k + 1 =>
    match continuousLifTime ϑ α f T k with
    | none => none
    | some t₀ => nextSpikeTime ϑ α f T t₀

@[simp]
theorem continuousLifTime_zero (ϑ : ℝ) (α : ℝ≥0∞) (f : ℝ → ℝ) (T : ℝ) :
    continuousLifTime ϑ α f T 0 = some 0 := rfl

theorem continuousLifTime_succ (ϑ : ℝ) (α : ℝ≥0∞) (f : ℝ → ℝ) (T : ℝ) (k : ℕ) :
    continuousLifTime ϑ α f T (k + 1) =
      match continuousLifTime ϑ α f T k with
      | none => none
      | some t₀ => nextSpikeTime ϑ α f T t₀ := rfl

/-- Single output spike emitted at the `(k + 1)`-th continuous-time LIF firing event. -/
@[expose, nolint defsWithUnderscore]
noncomputable def continuousLifSpike (ϑ : ℝ) (α : ℝ≥0∞) (f : ℝ → ℝ) (T : ℝ) (k : ℕ) :
    ℝ →₀ ℝ :=
  match continuousLifTime ϑ α f T k, continuousLifTime ϑ α f T (k + 1) with
  | some t₀, some t₁ => Finsupp.single t₁ (dampedIntegralFrom α f t₀ t₁)
  | _, _ => 0

/-- Definitional unfolding of `continuousLifSpike`. -/
theorem continuousLifSpike_def (ϑ : ℝ) (α : ℝ≥0∞) (f : ℝ → ℝ) (T : ℝ) (k : ℕ) :
    continuousLifSpike ϑ α f T k =
      match continuousLifTime ϑ α f T k, continuousLifTime ϑ α f T (k + 1) with
      | some t₀, some t₁ => Finsupp.single t₁ (dampedIntegralFrom α f t₀ t₁)
      | _, _ => 0 := rfl

/-- Genuine continuous-time LIF output spike train. -/
@[expose, nolint defsWithUnderscore]
noncomputable def continuousLif (ϑ : ℝ) (α : ℝ≥0∞) (f : ℝ → ℝ) (T : ℝ) : ℝ →₀ ℝ :=
  let _ := Classical.propDecidable (∃ N : ℕ, continuousLifTime ϑ α f T N = none)
  if h : ∃ N : ℕ, continuousLifTime ϑ α f T N = none then
    ∑ k ∈ Finset.range (Nat.find h), continuousLifSpike ϑ α f T k
  else 0

/-- Definitional unfolding of `continuousLif`. -/
theorem continuousLif_def (ϑ : ℝ) (α : ℝ≥0∞) (f : ℝ → ℝ) (T : ℝ) :
    continuousLif ϑ α f T =
      @dite (ℝ →₀ ℝ) (∃ N : ℕ, continuousLifTime ϑ α f T N = none)
        (Classical.propDecidable _)
        (fun h ↦ ∑ k ∈ Finset.range (Nat.find h), continuousLifSpike ϑ α f T k)
        (fun _ ↦ 0) := rfl

/-! ### Core Properties & Main Quantization Theorems -/

private lemma nextSpikeTime_some_spec {ϑ : ℝ} (hϑ : 0 < ϑ) {α : ℝ≥0∞} {f : ℝ → ℝ} {T t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hf : IsPiecewiseContDiffOn 0 f 0 T)
    (hnext : nextSpikeTime ϑ α f T t₀ = some t₁) :
    t₀ < t₁ ∧ t₁ ≤ T ∧ |dampedIntegralFrom α f t₀ t₁| = ϑ ∧
      ∀ t ∈ Set.Ico t₀ t₁, |dampedIntegralFrom α f t₀ t| < ϑ := by
  by_cases hα : α = ⊤
  · subst hα
    have hemp : ¬({t ∈ Set.Icc t₀ T | ϑ ≤ |dampedIntegralFrom ⊤ f t₀ t|}).Nonempty := by
      rintro ⟨t, _, ht⟩; simp only [dampedIntegralFrom_top_param, abs_zero] at ht; linarith
    rw [nextSpikeTime_def, ite_eq_right hemp] at hnext; nomatch hnext
  · let E : Set ℝ := {t ∈ Set.Icc t₀ T | ϑ ≤ |dampedIntegralFrom α f t₀ t|}
    have hne : E.Nonempty := by
      by_contra hemp; rw [nextSpikeTime_def, ite_eq_right hemp] at hnext; nomatch hnext
    have ht₁_eq : sInf E = t₁ := by
      rw [nextSpikeTime_def, ite_eq_left hne] at hnext; exact Option.some.inj hnext
    have hbdd : BddBelow E := ⟨t₀, fun _ ht ↦ ht.1.1⟩
    have ht₀_le : t₀ ≤ t₁ := ht₁_eq ▸ le_csInf hne fun _ ht ↦ ht.1.1
    have ht₁_le : t₁ ≤ T := by
      obtain ⟨t, ht⟩ := hne; exact (ht₁_eq ▸ csInf_le hbdd ht).trans ht.1.2
    have hcont : ContinuousOn (fun t ↦ |dampedIntegralFrom α f t₀ t|) (Set.Icc t₀ T) :=
      (continuousOn_dampedIntegralFrom hα ht₀ ht₀T hf).abs
    have hclosed : IsClosed E := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have ht₁_mem : t₁ ∈ E := ht₁_eq ▸ hclosed.csInf_mem hne hbdd
    have ht₀_lt : t₀ < t₁ := by
      refine lt_of_le_of_ne ht₀_le fun h ↦ ?_
      have h0 := h ▸ ht₁_mem.2
      simp only [dampedIntegralFrom_self, abs_zero] at h0; linarith
    have hsub : ∀ t ∈ Set.Ico t₀ t₁, |dampedIntegralFrom α f t₀ t| < ϑ := by
      intro t ht; by_contra hle; push Not at hle
      have hle' : t₁ ≤ t := ht₁_eq ▸ csInf_le hbdd ⟨⟨ht.1, ht.2.le.trans ht₁_le⟩, hle⟩
      linarith [ht.2]
    have heq : |dampedIntegralFrom α f t₀ t₁| = ϑ := by
      refine le_antisymm ?_ ht₁_mem.2
      by_contra hgt; push Not at hgt
      have h0 : |dampedIntegralFrom α f t₀ t₀| < ϑ := by simp [hϑ]
      obtain ⟨c, hc_Ioo, hc_eq⟩ := intermediate_value_Ioo ht₀_lt.le
        (hcont.mono (Set.Icc_subset_Icc_right ht₁_le)) ⟨h0, hgt⟩
      have hle' : t₁ ≤ c :=
        ht₁_eq ▸ csInf_le hbdd ⟨⟨hc_Ioo.1.le, hc_Ioo.2.le.trans ht₁_le⟩, hc_eq.ge⟩
      linarith [hc_Ioo.2]
    exact ⟨ht₀_lt, ht₁_le, heq, hsub⟩

private lemma nextSpikeTime_none_spec {ϑ : ℝ} (α : ℝ≥0∞)
    {f : ℝ → ℝ} {T t₀ : ℝ} (hnone : nextSpikeTime ϑ α f T t₀ = none) :
    ∀ t ∈ Set.Icc t₀ T, |dampedIntegralFrom α f t₀ t| < ϑ := by
  intro t ht; by_contra hle; push Not at hle
  have hne : ({s ∈ Set.Icc t₀ T | ϑ ≤ |dampedIntegralFrom α f t₀ s|}).Nonempty := ⟨t, ht, hle⟩
  rw [nextSpikeTime_def, ite_eq_left hne] at hnone; nomatch hnone

private lemma continuousLifTime_strictMono {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞)
    {f : ℝ → ℝ} {T : ℝ} (hf : IsPiecewiseContDiffOn 0 f 0 T) :
    ∀ {j k : ℕ} {s t : ℝ}, j < k →
      continuousLifTime ϑ α f T j = some s → continuousLifTime ϑ α f T k = some t →
      0 ≤ s ∧ s < t ∧ t ≤ T := by
  intro j k
  induction k generalizing j with
  | zero => intro _ _ hjk; exact absurd hjk (Nat.not_lt_zero j)
  | succ k ih =>
    intro s t hjk hj hk
    rw [continuousLifTime_succ] at hk
    cases hprev : continuousLifTime ϑ α f T k with
    | none => rw [hprev] at hk; nomatch hk
    | some m =>
      rw [hprev] at hk; dsimp only at hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
      · obtain ⟨hs0, hsm, hmT⟩ := ih hlt hj hprev
        obtain ⟨hmt, htT, _, _⟩ := nextSpikeTime_some_spec hϑ (hs0.trans hsm.le) hmT hf hk
        exact ⟨hs0, hsm.trans hmt, htT⟩
      · rcases Option.some.inj (hj.symm.trans hprev) with rfl
        have hs0 : 0 ≤ s := by
          cases j with
          | zero => rw [continuousLifTime_zero] at hj; exact (Option.some.inj hj).le
          | succ j' =>
            exact (ih (Nat.succ_pos j') (continuousLifTime_zero ϑ α f T) hj).2.1.le
        have hsT : s ≤ T := by
          by_contra hnot; push Not at hnot
          have hemp : ¬({u ∈ Set.Icc s T | ϑ ≤ |dampedIntegralFrom α f s u|}).Nonempty := by
            rintro ⟨u, hu, _⟩; linarith [hu.1, hu.2]
          rw [nextSpikeTime_def, ite_eq_right hemp] at hk; nomatch hk
        obtain ⟨hst, htT, _, _⟩ := nextSpikeTime_some_spec hϑ hs0 hsT hf hk
        exact ⟨hs0, hst, htT⟩

/-- Finite termination of recursive continuous-time LIF firing times on `[0, T]`. -/
theorem continuousLifTime_terminates {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hf : IsPiecewiseContDiffOn 0 f 0 T) :
    ∃ N : ℕ, continuousLifTime ϑ α f T N = none := by
  obtain ⟨M, hM, hbound⟩ := exists_lipschitz_bound_dampedIntegralFrom α hT hf
  have hstep_lb : ∀ (k : ℕ) (t : ℝ), continuousLifTime ϑ α f T k = some t →
      (k : ℝ) * ϑ ≤ M * t ∧ t ≤ T := by
    intro k
    induction k with
    | zero =>
      intro t ht; rw [continuousLifTime_zero] at ht
      rcases Option.some.inj ht with rfl; simp [hT]
    | succ k ih =>
      intro t₁ ht₁; rw [continuousLifTime_succ] at ht₁
      cases ht₀ : continuousLifTime ϑ α f T k with
      | none => rw [ht₀] at ht₁; nomatch ht₁
      | some t₀ =>
        rw [ht₀] at ht₁; dsimp only at ht₁
        obtain ⟨hk_le, ht₀T⟩ := ih t₀ ht₀
        have ht₀_nonneg : 0 ≤ t₀ := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
        obtain ⟨ht₀t₁, ht₁T, heq, _⟩ := nextSpikeTime_some_spec hϑ ht₀_nonneg ht₀T hf ht₁
        have hlip := hbound t₀ t₁ ht₀_nonneg ht₀t₁.le ht₁T
        rw [heq] at hlip
        exact ⟨by rw [Nat.cast_succ]; nlinarith, ht₁T⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (M * T / ϑ)
  have hN' : M * T < (N : ℝ) * ϑ := (div_lt_iff₀ hϑ).mp hN
  refine ⟨N, ?_⟩
  by_contra hne
  cases hval : continuousLifTime ϑ α f T N with
  | none => exact hne hval
  | some tN =>
    obtain ⟨hN_le, htNT⟩ := hstep_lb N tN hval
    have hMT : M * tN ≤ M * T := mul_le_mul_of_nonneg_left htNT hM.le
    linarith

/-- Expansion of `continuousLif ϑ α f T` as a finite sum of firing spikes up to termination. -/
theorem continuousLif_eq_sum_spikes {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hf : IsPiecewiseContDiffOn 0 f 0 T) :
    continuousLif ϑ α f T =
      ∑ k ∈ Finset.range (Nat.find (continuousLifTime_terminates hϑ α hT hf)),
        continuousLifSpike ϑ α f T k := by
  rw [continuousLif_def, dite_eq_left (continuousLifTime_terminates hϑ α hT hf)]

private lemma continuousLifSpike_spec {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) {f : ℝ → ℝ} {T : ℝ}
    (hf : IsPiecewiseContDiffOn 0 f 0 T) (k : ℕ) :
    continuousLifSpike ϑ α f T k = 0 ∨
      ∃ t₁ ∈ Set.Ioc 0 T, ∃ b₁ : ℝ, (b₁ = ϑ ∨ b₁ = -ϑ) ∧
        continuousLifTime ϑ α f T (k + 1) = some t₁ ∧
        continuousLifSpike ϑ α f T k = Finsupp.single t₁ b₁ := by
  rw [continuousLifSpike_def]
  cases h₀ : continuousLifTime ϑ α f T k with
  | none => exact Or.inl rfl
  | some t₀ =>
    cases h₁ : continuousLifTime ϑ α f T (k + 1) with
    | none => exact Or.inl rfl
    | some t₁ =>
      refine Or.inr ?_
      have ht₀_nonneg : 0 ≤ t₀ := by
        cases k with
        | zero => rw [continuousLifTime_zero] at h₀; exact (Option.some.inj h₀).le
        | succ k' =>
          exact (continuousLifTime_strictMono hϑ α hf (Nat.succ_pos k')
            (continuousLifTime_zero ϑ α f T) h₀).2.1.le
      have hnext : nextSpikeTime ϑ α f T t₀ = some t₁ := by
        have h₁' := h₁; rw [continuousLifTime_succ, h₀] at h₁'; exact h₁'
      have ht₀T : t₀ ≤ T := by
        by_contra hnot; push Not at hnot
        have hemp : ¬({u ∈ Set.Icc t₀ T | ϑ ≤ |dampedIntegralFrom α f t₀ u|}).Nonempty := by
          rintro ⟨u, hu, _⟩; linarith [hu.1, hu.2]
        rw [nextSpikeTime_def, ite_eq_right hemp] at hnext; nomatch hnext
      obtain ⟨ht₀t₁, ht₁T, heq, _⟩ := nextSpikeTime_some_spec hϑ ht₀_nonneg ht₀T hf hnext
      exact ⟨t₁, ⟨ht₀_nonneg.trans_lt ht₀t₁, ht₁T⟩, dampedIntegralFrom α f t₀ t₁,
        (abs_eq hϑ.le).mp heq, rfl, rfl⟩

/-- Every firing timestamp in `(continuousLif ϑ α f T).support` lies in `(0, T]`. -/
theorem continuousLif_support_subset_Ioc {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hf : IsPiecewiseContDiffOn 0 f 0 T) :
    ∀ t ∈ (continuousLif ϑ α f T).support, t ∈ Set.Ioc 0 T := by
  intro t ht
  rw [continuousLif_eq_sum_spikes hϑ α hT hf, Finsupp.mem_support_iff, finsupp_finset_sum_apply]
    at ht
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  rcases continuousLifSpike_spec hϑ α hf k with h0 | ⟨t₁, ht₁, _, _, _, hsp⟩
  · rw [h0, Finsupp.coe_zero, Pi.zero_apply] at hk; exact False.elim (hk rfl)
  · rw [hsp, Finsupp.single_apply] at hk
    split_ifs at hk with hteq
    · exact hteq ▸ ht₁
    · exact False.elim (hk rfl)

/-- Every spike emitted by `continuousLif ϑ α f T` (`ϑ > 0`) has amplitude `+ϑ` or `-ϑ`. -/
theorem continuousLif_amplitudes_eq_pm {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hf : IsPiecewiseContDiffOn 0 f 0 T) :
    ∀ t ∈ (continuousLif ϑ α f T).support,
      continuousLif ϑ α f T t = ϑ ∨ continuousLif ϑ α f T t = -ϑ := by
  intro t ht
  have hdef := continuousLif_eq_sum_spikes hϑ α hT hf
  have ht' : t ∈ (∑ k ∈ Finset.range (Nat.find (continuousLifTime_terminates hϑ α hT hf)),
      continuousLifSpike ϑ α f T k).support := hdef ▸ ht
  rw [Finsupp.mem_support_iff, finsupp_finset_sum_apply] at ht'
  obtain ⟨k, hk_mem, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht'
  rcases continuousLifSpike_spec hϑ α hf k with h0 | ⟨t₁, _, b₁, hb₁, hk1, hsp⟩
  · rw [h0, Finsupp.coe_zero, Pi.zero_apply] at hk; exact False.elim (hk rfl)
  · have hteq : t₁ = t := by
      rw [hsp, Finsupp.single_apply] at hk
      by_contra hne; rw [ite_eq_right hne] at hk; exact hk rfl
    subst hteq
    have hsum_single :
        (∑ j ∈ Finset.range (Nat.find (continuousLifTime_terminates hϑ α hT hf)),
          continuousLifSpike ϑ α f T j t₁) = continuousLifSpike ϑ α f T k t₁ := by
      refine Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (fun h ↦ False.elim (h hk_mem))
      rcases continuousLifSpike_spec hϑ α hf j with hj0 | ⟨s₁, _, _, _, hj1, hjsp⟩
      · rw [hj0, Finsupp.coe_zero, Pi.zero_apply]
      · have hsne : s₁ ≠ t₁ := by
          intro hst; subst hst
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · exact (continuousLifTime_strictMono hϑ α hf (Nat.succ_lt_succ hlt) hj1 hk1).2.1.ne rfl
          · exact (continuousLifTime_strictMono hϑ α hf (Nat.succ_lt_succ hgt) hk1 hj1).2.1.ne rfl
        rw [hjsp, Finsupp.single_apply, ite_eq_right hsne]
    rw [hdef, finsupp_finset_sum_apply, hsum_single, hsp, Finsupp.single_apply, ite_eq_left rfl]
    exact hb₁

private lemma continuousLif_prefix_invariant {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) {f : ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hf : IsPiecewiseContDiffOn 0 f 0 T) :
    ∀ (k : ℕ) (tk : ℝ), continuousLifTime ϑ α f T k = some tk →
      let pref := ∑ j ∈ Finset.range k, continuousLifSpike ϑ α f T j
      0 ≤ tk ∧ tk ≤ T ∧ (∀ u ∈ pref.support, u ≤ tk) ∧
        dampedPartialSum α pref tk = dampedIntegral α f tk ∧
        ∀ t ∈ Set.Icc 0 tk, |dampedPartialSum α pref t - dampedIntegral α f t| < ϑ := by
  intro k
  induction k with
  | zero =>
    intro t₀ ht₀; rw [continuousLifTime_zero] at ht₀; rcases Option.some.inj ht₀ with rfl
    refine ⟨le_rfl, hT, fun u hu ↦ by simp at hu, ?_, fun t ht ↦ ?_⟩
    · rw [Finset.range_zero, Finset.sum_empty, dampedPartialSum_zero, dampedIntegral_def,
        intervalIntegral.integral_same]
    · rcases le_antisymm ht.2 ht.1 with rfl
      rw [Finset.range_zero, Finset.sum_empty, dampedPartialSum_zero, dampedIntegral_def,
        intervalIntegral.integral_same, sub_self, abs_zero]
      exact hϑ
  | succ k ih =>
    intro t₁ ht₁; rw [continuousLifTime_succ] at ht₁
    cases ht₀ : continuousLifTime ϑ α f T k with
    | none => rw [ht₀] at ht₁; nomatch ht₁
    | some t₀ =>
      rw [ht₀] at ht₁; dsimp only at ht₁
      obtain ⟨ht₀_nonneg, ht₀T, hsupp₀, hmatch₀, hlt₀⟩ := ih t₀ ht₀
      obtain ⟨ht₀t₁, ht₁T, _, hsub_lt⟩ := nextSpikeTime_some_spec hϑ ht₀_nonneg ht₀T hf ht₁
      have hsp_eq : continuousLifSpike ϑ α f T k =
          Finsupp.single t₁ (dampedIntegralFrom α f t₀ t₁) := by
        rw [continuousLifSpike_def, ht₀, continuousLifTime_succ, ht₀]; dsimp only; rw [ht₁]
      let pref₀ := ∑ j ∈ Finset.range k, continuousLifSpike ϑ α f T j
      have hpref_eq : (∑ j ∈ Finset.range (k + 1), continuousLifSpike ϑ α f T j) =
          pref₀ + Finsupp.single t₁ (dampedIntegralFrom α f t₀ t₁) := by
        rw [Finset.sum_range_succ, hsp_eq]
      have hsupp₁ : ∀ u ∈ (pref₀ + Finsupp.single t₁ (dampedIntegralFrom α f t₀ t₁)).support,
          u ≤ t₁ := by
        intro u hu
        rcases Finset.mem_union.mp (Finsupp.support_add hu) with hu₀ | hu₁
        · exact (hsupp₀ u hu₀).trans ht₀t₁.le
        · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu₁)]
      have hdisj₀ : ∀ u ∈ pref₀.support, u ≤ t₀ ∨ t₁ < u := fun u hu ↦ Or.inl (hsupp₀ u hu)
      have hii₁ : IntervalIntegrable f volume 0 t₁ :=
        hf.intervalIntegrable ⟨le_rfl, hT⟩ ⟨ht₀_nonneg.trans ht₀t₁.le, ht₁T⟩
      have hmatch₁ :
          dampedPartialSum α (pref₀ + Finsupp.single t₁ (dampedIntegralFrom α f t₀ t₁)) t₁ =
            dampedIntegral α f t₁ := by
        rw [dampedPartialSum_add, dampedPartialSum_eq_mul_of_disjoint α pref₀ ht₀t₁.le hdisj₀,
          dampedPartialSum_single, ite_eq_left le_rfl, sub_self, dampedKernel_zero, mul_one,
          hmatch₀, ← dampedIntegral_eq_add_dampedIntegralFrom α ht₀_nonneg ht₀t₁.le hii₁]
      refine ⟨ht₀_nonneg.trans ht₀t₁.le, ht₁T, fun u hu ↦ hsupp₁ u (hpref_eq ▸ hu),
        hpref_eq ▸ hmatch₁, fun t ht ↦ ?_⟩
      rw [hpref_eq]
      rcases le_or_gt t t₀ with htt₀ | ht₀t
      · have hnot : ¬(t₁ ≤ t) := not_le.mpr (htt₀.trans_lt ht₀t₁)
        rw [dampedPartialSum_add, dampedPartialSum_single, ite_eq_right hnot, add_zero]
        exact hlt₀ t ⟨ht.1, htt₀⟩
      · rcases eq_or_lt_of_le ht.2 with rfl | htt₁
        · rw [hmatch₁, sub_self, abs_zero]; exact hϑ
        · have hnot : ¬(t₁ ≤ t) := not_le.mpr htt₁
          have hdisj_t : ∀ u ∈ pref₀.support, u ≤ t₀ ∨ t < u := fun u hu ↦ Or.inl (hsupp₀ u hu)
          have hiit : IntervalIntegrable f volume 0 t :=
            hf.intervalIntegrable ⟨le_rfl, hT⟩ ⟨ht.1, ht.2.trans ht₁T⟩
          rw [dampedPartialSum_add, dampedPartialSum_single, ite_eq_right hnot, add_zero,
            dampedPartialSum_eq_mul_of_disjoint α pref₀ ht₀t.le hdisj_t, hmatch₀,
            dampedIntegral_eq_add_dampedIntegralFrom α ht₀_nonneg ht₀t.le hiit]
          ring_nf; rw [abs_neg]; exact hsub_lt t ⟨ht₀t.le, htt₁⟩

/-- Pointwise strict quantization bound `|dampedPartialSum α (continuousLif ϑ α f T) t -
dampedIntegral α f t| < ϑ` for every `t ≥ 0`. -/
theorem continuousLif_pointwise_lt {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hf : IsPiecewiseContDiffOn 0 f 0 T)
    (hvan : ∀ s ∉ Set.Icc 0 T, f s = 0) :
    ∀ t : ℝ, 0 ≤ t →
      |dampedPartialSum α (continuousLif ϑ α f T) t - dampedIntegral α f t| < ϑ := by
  let hterm := continuousLifTime_terminates hϑ α hT hf
  let N := Nat.find hterm
  have hN_spec : continuousLifTime ϑ α f T N = none := Nat.find_spec hterm
  have hN_pos : 0 < N := by
    by_contra h0
    have h0' : continuousLifTime ϑ α f T 0 = none := (show N = 0 by omega) ▸ hN_spec
    rw [continuousLifTime_zero] at h0'; nomatch h0'
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
  have hm_ne : continuousLifTime ϑ α f T m ≠ none := Nat.find_min hterm (by omega)
  cases htm : continuousLifTime ϑ α f T m with
  | none => exact False.elim (hm_ne htm)
  | some tm =>
    obtain ⟨htm_nonneg, htmT, hsupp_m, hmatch_m, hlt_m⟩ :=
      continuousLif_prefix_invariant hϑ α hT hf m tm htm
    have hN' : continuousLifTime ϑ α f T (m + 1) = none := by simpa [hm] using hN_spec
    have hsp_m : continuousLifSpike ϑ α f T m = 0 := by rw [continuousLifSpike_def, htm, hN']
    have hcl_eq : continuousLif ϑ α f T =
        ∑ j ∈ Finset.range m, continuousLifSpike ϑ α f T j := by
      rw [continuousLif_eq_sum_spikes hϑ α hT hf]
      change (∑ j ∈ Finset.range N, continuousLifSpike ϑ α f T j) = _
      rw [hm, Finset.sum_range_succ, hsp_m, add_zero]
    rw [hcl_eq]
    let η := ∑ j ∈ Finset.range m, continuousLifSpike ϑ α f T j
    have hnone_m : nextSpikeTime ϑ α f T tm = none := by
      rw [continuousLifTime_succ, htm] at hN'; exact hN'
    have htail_lt : ∀ t ∈ Set.Icc tm T, |dampedPartialSum α η t - dampedIntegral α f t| < ϑ := by
      intro t ht
      have hdisj : ∀ u ∈ η.support, u ≤ tm ∨ t < u := fun u hu ↦ Or.inl (hsupp_m u hu)
      have hii : IntervalIntegrable f volume 0 t :=
        hf.intervalIntegrable ⟨le_rfl, hT⟩ ⟨htm_nonneg.trans ht.1, ht.2⟩
      rw [dampedPartialSum_eq_mul_of_disjoint α η ht.1 hdisj, hmatch_m,
        dampedIntegral_eq_add_dampedIntegralFrom α htm_nonneg ht.1 hii]
      ring_nf; rw [abs_neg]; exact nextSpikeTime_none_spec α hnone_m t ht
    intro t ht0
    rcases le_or_gt t tm with httm | htmt
    · exact hlt_m t ⟨ht0, httm⟩
    · rcases le_or_gt t T with htT | hTt
      · exact htail_lt t ⟨htmt.le, htT⟩
      · have hT_lt : |dampedPartialSum α η T - dampedIntegral α f T| < ϑ :=
          htail_lt T ⟨htmT, le_rfl⟩
        have hdisjT : ∀ u ∈ η.support, u ≤ T ∨ t < u :=
          fun u hu ↦ Or.inl ((hsupp_m u hu).trans htmT)
        rw [dampedPartialSum_eq_mul_of_disjoint α η hTt.le hdisjT,
          dampedIntegral_eq_mul_of_vanish α hT hTt.le hf hvan, ← mul_sub, abs_mul,
          abs_of_nonneg (dampedKernel_nonneg α (t - T))]
        calc
          dampedKernel α (t - T) * |dampedPartialSum α η T - dampedIntegral α f T|
            ≤ 1 * |dampedPartialSum α η T - dampedIntegral α f T| :=
              mul_le_mul_of_nonneg_right (dampedKernel_le_one (sub_nonneg.mpr hTt.le))
                (abs_nonneg _)
          _ = |dampedPartialSum α η T - dampedIntegral α f T| := one_mul _
          _ < ϑ := hT_lt

/-- Repaired Theorem 1 (Eq. (13), `AlexSNN.tex:476-480`): for any `ϑ > 0`, `α ∈ [0, ∞]`, and
compactly supported piecewise continuous `f` on `[0, T]`, the continuous-time LIF output satisfies
`integralAlexiewiczDiscrepancy α (continuousLif ϑ α f T) f ≤ ϑ`. -/
theorem continuousLif_quantization {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hf : IsPiecewiseContDiffOn 0 f 0 T)
    (hvan : ∀ s ∉ Set.Icc 0 T, f s = 0) :
    integralAlexiewiczDiscrepancy α (continuousLif ϑ α f T) f ≤ ϑ := by
  rw [integralAlexiewiczDiscrepancy_le_iff
    (bddAbove_integralAlexiewiczDiscrepancy α (continuousLif ϑ α f T) hT hf hvan) hϑ.le]
  exact fun t ht ↦ (continuousLif_pointwise_lt hϑ α hT hf hvan t ht).le

/-- Horizon invariance: if `f` vanishes outside `[0, T]` (`0 ≤ T ≤ T'`), then `continuousLif` on
`[0, T']` coincides with `continuousLif` on `[0, T]`. -/
theorem continuousLif_eq_of_vanish_le {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) {f : ℝ → ℝ}
    {T T' : ℝ} (hT : 0 ≤ T) (hTT' : T ≤ T') (hf : IsPiecewiseContDiffOn 0 f 0 T')
    (hvan : ∀ s ∉ Set.Icc 0 T, f s = 0) :
    continuousLif ϑ α f T' = continuousLif ϑ α f T := by
  have hT' : 0 ≤ T' := hT.trans hTT'
  have hfT : IsPiecewiseContDiffOn 0 f 0 T := hf.mono le_rfl hTT'
  have htime : ∀ k : ℕ, continuousLifTime ϑ α f T' k = continuousLifTime ϑ α f T k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [continuousLifTime_succ, continuousLifTime_succ, ih]
      cases hk : continuousLifTime ϑ α f T k with
      | none => rfl
      | some t₀ =>
        dsimp only
        have ht₀_bounds : 0 ≤ t₀ ∧ t₀ ≤ T := by
          cases k with
          | zero =>
            rw [continuousLifTime_zero] at hk
            rcases Option.some.inj hk with rfl
            exact ⟨le_rfl, hT⟩
          | succ k' =>
            have hm := continuousLifTime_strictMono hϑ α hfT (Nat.succ_pos k')
              (continuousLifTime_zero ϑ α f T) hk
            exact ⟨hm.2.1.le, hm.2.2⟩
        cases hnext : nextSpikeTime ϑ α f T t₀ with
        | none =>
          have hlt := nextSpikeTime_none_spec α hnext
          have hemp : ¬({t ∈ Set.Icc t₀ T' | ϑ ≤ |dampedIntegralFrom α f t₀ t|}).Nonempty := by
            rintro ⟨t, ⟨ht₀t, htT'⟩, hle⟩
            rcases le_or_gt t T with htT | hTt
            · exact absurd (hlt t ⟨ht₀t, htT⟩) (not_lt_of_ge hle)
            · have hT_lt : |dampedIntegralFrom α f t₀ T| < ϑ := hlt T ⟨ht₀_bounds.2, le_rfl⟩
              rw [dampedIntegralFrom_eq_mul_of_vanish α ht₀_bounds.1 ht₀_bounds.2 hTt.le hfT hvan,
                abs_mul, abs_of_nonneg (dampedKernel_nonneg α (t - T))] at hle
              have hle' : dampedKernel α (t - T) * |dampedIntegralFrom α f t₀ T| ≤
                  1 * |dampedIntegralFrom α f t₀ T| :=
                mul_le_mul_of_nonneg_right (dampedKernel_le_one (sub_nonneg.mpr hTt.le))
                  (abs_nonneg _)
              linarith
          rw [nextSpikeTime_def, ite_eq_right hemp]
        | some t₁ =>
          obtain ⟨ht₀t₁, ht₁T, heq, hsub_lt⟩ :=
            nextSpikeTime_some_spec hϑ ht₀_bounds.1 ht₀_bounds.2 hfT hnext
          let E' : Set ℝ := {t ∈ Set.Icc t₀ T' | ϑ ≤ |dampedIntegralFrom α f t₀ t|}
          have ht₁_mem : t₁ ∈ E' := ⟨⟨ht₀t₁.le, ht₁T.trans hTT'⟩, heq.ge⟩
          have hne : E'.Nonempty := ⟨t₁, ht₁_mem⟩
          have hbdd : BddBelow E' := ⟨t₀, fun _ ht ↦ ht.1.1⟩
          have hsInf : sInf E' = t₁ := by
            refine le_antisymm (csInf_le hbdd ht₁_mem) (le_csInf hne fun t ht ↦ ?_)
            by_contra hlt
            push Not at hlt
            exact absurd (hsub_lt t ⟨ht.1.1, hlt⟩) (not_lt_of_ge ht.2)
          rw [nextSpikeTime_def, ite_eq_left hne, hsInf]
  have hfind : Nat.find (continuousLifTime_terminates hϑ α hT' hf) =
      Nat.find (continuousLifTime_terminates hϑ α hT hfT) := by
    refine le_antisymm ?_ ?_
    · refine Nat.find_min' _ ?_
      rw [htime]
      exact Nat.find_spec (continuousLifTime_terminates hϑ α hT hfT)
    · refine Nat.find_min' _ ?_
      rw [← htime]
      exact Nat.find_spec (continuousLifTime_terminates hϑ α hT' hf)
  rw [continuousLif_eq_sum_spikes hϑ α hT' hf, continuousLif_eq_sum_spikes hϑ α hT hfT, hfind]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [continuousLifSpike_def, continuousLifSpike_def, htime k, htime (k + 1)]

/-- Compact-support formulation of Theorem 1 (Eq. (13), `AlexSNN.tex:476-480`): any piecewise
continuous function on `[0, ∞)` with compact support admits a cutoff `T ≥ 0` beyond which `f`
vanishes and `continuousLif ϑ α f T'` stabilizes for all `T' ≥ T` with discrepancy `≤ ϑ`. -/
theorem continuousLif_compactSupport_quantization {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞)
    {f : ℝ → ℝ} (hsupp : HasCompactSupport f) (hf0 : ∀ s < 0, f s = 0)
    (hf : ∀ T : ℝ, 0 ≤ T → IsPiecewiseContDiffOn 0 f 0 T) :
    ∃ T : ℝ, 0 ≤ T ∧ (∀ s ∉ Set.Icc 0 T, f s = 0) ∧
      (∀ T' : ℝ, T ≤ T' → continuousLif ϑ α f T' = continuousLif ϑ α f T) ∧
      integralAlexiewiczDiscrepancy α (continuousLif ϑ α f T) f ≤ ϑ := by
  obtain ⟨b, hb⟩ := hsupp.isCompact.bddAbove
  let T : ℝ := max 0 b
  have hT : 0 ≤ T := le_max_left 0 b
  have hvan : ∀ s ∉ Set.Icc 0 T, f s = 0 := by
    intro s hs
    by_cases hs0 : s < 0
    · exact hf0 s hs0
    · have hs_gt : T < s := lt_of_not_ge fun hsT ↦ hs ⟨le_of_not_gt hs0, hsT⟩
      by_contra hfs
      have hmem : s ∈ tsupport f := subset_tsupport f hfs
      exact absurd (hb hmem) (not_le_of_gt (lt_of_le_of_lt (le_max_right 0 b) hs_gt))
  refine ⟨T, hT, hvan, fun T' hTT' ↦
    continuousLif_eq_of_vanish_le hϑ α hT hTT' (hf T' (hT.trans hTT')) hvan,
    continuousLif_quantization hϑ α hT (hf T hT) hvan⟩

end Papers.arxiv_2305_05772
