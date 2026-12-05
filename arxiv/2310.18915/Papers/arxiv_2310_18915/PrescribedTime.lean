module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuaiyu Zhou, Yiheng Wei, Jinde Cao, Yang
   Liu, "Multi/Single-stage structured zero-gradient-sum approach for prescribed-time
   optimization", arXiv:2310.18915, https://arxiv.org/abs/2310.18915. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Prescribed-Time Scaling and Stability for `arxiv-2310.18915`

This module formalizes Subsection II-A (`\label{def1}`, `\eqref{mu1}`, `\eqref{mu2}`, `\eqref{PTC}`)
of Zhou, Wei, Cao, and Liu, "Multi/Single-stage structured zero-gradient-sum approach for
prescribed-time optimization" (`arXiv:2310.18915v1`), under standard Lean axioms.

## Main declarations

- `prescribedTimeScale`, `stageOneScale`, `stageTwoScale`, `prescribedTimeLogRate` with positivity,
  blow-up, decay, and two-sided/right-hand derivative APIs.
- `IsPrescribedTimeStable`, `IsPrescribedTimeStableAlong`.
- `lemma1_post_deadline_formula_counterexample`: counterexample exhibiting a genuine ODE
  solution `W` satisfying all Lemma 1 assumptions for which the source formula
  disagrees with `W` on `[t₀ + T, ∞)` and fails `IsPrescribedTimeStable`.
- `prescribedTimeStable_of_deriv_eq`, `prescribedTimeStable_of_deriv_le_scale`,
  `prescribedTimeStable_of_deriv_le_scale'`: repaired Lemma 1 and differential-inequality
  comparison lemmas.

## Source correspondence

- `\label{def1}`, `\eqref{mu1}`, `\eqref{mu2}`: `prescribedTimeScale`, `stageOneScale`,
  `stageTwoScale`, `prescribedTimeLogRate`.
- `\label{def2}`, `\eqref{PTC}`: `IsPrescribedTimeStable`, `IsPrescribedTimeStableAlong`.
- `\label{lem7}`: `lemma1_post_deadline_formula_counterexample`,
  `prescribedTimeStable_of_deriv_eq`, `prescribedTimeStable_of_deriv_le_scale`.

## Formalization Notes

- **Lemma 1 (`arXiv:2310.18915v1`, Section II-A, line 115)**: The source states
  that if `V'(x, t) = -(κ + 2 (ϱ'(t; t₀, T) / ϱ(t; t₀, T))) V(x, t)` for `t ∈ [t₀, ∞)`, then
  `V(x, t) = ϱ(t; t₀, T) ^ (-2) * exp (-κ * (t - t₀)) * V(x(t₀), t₀)` holds on `[t₀, +∞)` and
  satisfies `\eqref{PTC}` (`V(x, t) ≡ 0` on `[t₀ + T, ∞)`). However, Definition 1 defines
  `ϱ(t; t₀, T) = 1` for `t ≥ t₀ + T`, so the right-hand side evaluates to
  `exp (-κ * (t - t₀)) * V(x(t₀), t₀) > 0` on `[t₀ + T, ∞)` whenever `V(x(t₀), t₀) > 0`.
  `lemma1_post_deadline_formula_counterexample` constructs an explicit continuous ODE solution `W`
  satisfying all standing hypotheses of Lemma 1 for which the formula fails on `[t₀ + T, ∞)`, and
  `prescribedTimeStable_of_deriv_eq` provides the repaired statement holding on `[t₀, t₀ + T)`
  and vanishing identically on `[t₀ + T, ∞)` by continuity on `[t₀, ∞)`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2310_18915

section PrescribedTimeStability

/-- Prescribed-time scaling function `\varrho(t; t₀, T)` taking the value
`T ^ h / (T + t₀ - t) ^ h` on `[t₀, t₀ + T)` and `1` otherwise. -/
noncomputable def prescribedTimeScale (t₀ T h t : ℝ) : ℝ :=
  if t ∈ Ico t₀ (t₀ + T) then T ^ h / (T + t₀ - t) ^ h else 1

/-- Definitional unfolding of `prescribedTimeScale`. -/
lemma prescribedTimeScale_def (t₀ T h t : ℝ) :
    prescribedTimeScale t₀ T h t =
      if t ∈ Ico t₀ (t₀ + T) then T ^ h / (T + t₀ - t) ^ h else 1 := rfl

/-- Stage-one time-varying scaling function `\varrho_1(t; t₀, T_1)`. -/
noncomputable def stageOneScale (t₀ T₁ h₁ t : ℝ) : ℝ :=
  prescribedTimeScale t₀ T₁ h₁ t

/-- Definitional unfolding of `stageOneScale`. -/
lemma stageOneScale_def (t₀ T₁ h₁ t : ℝ) :
    stageOneScale t₀ T₁ h₁ t = prescribedTimeScale t₀ T₁ h₁ t := rfl

/-- Evaluation lemma for `stageOneScale`. -/
@[simp, grind =]
lemma stageOneScale_apply (t₀ T₁ h₁ t : ℝ) :
    stageOneScale t₀ T₁ h₁ t = prescribedTimeScale t₀ T₁ h₁ t := rfl

/-- Stage-two time-varying scaling function `\varrho_2(t; t₀ + T_1, T_2)`. -/
noncomputable def stageTwoScale (t₀ T₁ T₂ h₂ t : ℝ) : ℝ :=
  prescribedTimeScale (t₀ + T₁) T₂ h₂ t

/-- Definitional unfolding of `stageTwoScale`. -/
lemma stageTwoScale_def (t₀ T₁ T₂ h₂ t : ℝ) :
    stageTwoScale t₀ T₁ T₂ h₂ t = prescribedTimeScale (t₀ + T₁) T₂ h₂ t := rfl

/-- Evaluation lemma for `stageTwoScale`. -/
@[simp, grind =]
lemma stageTwoScale_apply (t₀ T₁ T₂ h₂ t : ℝ) :
    stageTwoScale t₀ T₁ T₂ h₂ t = prescribedTimeScale (t₀ + T₁) T₂ h₂ t := rfl

/-- Evaluation of `prescribedTimeScale` inside `[t₀, t₀ + T)`. -/
lemma prescribedTimeScale_apply_mem {t₀ T h t : ℝ} (ht : t ∈ Ico t₀ (t₀ + T)) :
    prescribedTimeScale t₀ T h t = T ^ h / (T + t₀ - t) ^ h := by
  simp [prescribedTimeScale, ht]

/-- Evaluation of `prescribedTimeScale` outside `[t₀, t₀ + T)`. -/
lemma prescribedTimeScale_apply_of_notMem {t₀ T h t : ℝ} (ht : t ∉ Ico t₀ (t₀ + T)) :
    prescribedTimeScale t₀ T h t = 1 := by
  simp [prescribedTimeScale, ht]

/-- Combined-ratio representation `(T / (T + t₀ - t)) ^ h` on `[t₀, t₀ + T)`. -/
lemma prescribedTimeScale_eq_div_rpow {t₀ T h t : ℝ} (ht : t ∈ Ico t₀ (t₀ + T)) :
    prescribedTimeScale t₀ T h t = (T / (T + t₀ - t)) ^ h := by
  have hT : 0 ≤ T := by linarith [ht.1, ht.2]
  have hden : 0 ≤ T + t₀ - t := by linarith [ht.2]
  rw [prescribedTimeScale_apply_mem ht, Real.div_rpow hT hden]

/-- At the initial instant `t₀` (when `0 < T`), `prescribedTimeScale t₀ T h t₀ = 1`. -/
@[simp, grind =]
lemma prescribedTimeScale_self {t₀ T h : ℝ} (hT : 0 < T) :
    prescribedTimeScale t₀ T h t₀ = 1 := by
  have ht : t₀ ∈ Ico t₀ (t₀ + T) := ⟨le_rfl, by linarith⟩
  rw [prescribedTimeScale_apply_mem ht]
  have hden : T + t₀ - t₀ = T := by ring
  rw [hden, div_self (Real.rpow_pos_of_pos hT h).ne']

/-- At the deadline `t₀ + T`, `prescribedTimeScale t₀ T h (t₀ + T) = 1`. -/
@[simp, grind =]
lemma prescribedTimeScale_deadline (t₀ T h : ℝ) :
    prescribedTimeScale t₀ T h (t₀ + T) = 1 :=
  prescribedTimeScale_apply_of_notMem fun ht ↦ (lt_irrefl (t₀ + T)) ht.2

/-- For `t < t₀`, `prescribedTimeScale t₀ T h t = 1`. -/
lemma prescribedTimeScale_of_lt {t₀ T h t : ℝ} (ht : t < t₀) :
    prescribedTimeScale t₀ T h t = 1 :=
  prescribedTimeScale_apply_of_notMem fun hmem ↦ (not_le_of_gt ht) hmem.1

/-- For `t₀ + T ≤ t`, `prescribedTimeScale t₀ T h t = 1`. -/
lemma prescribedTimeScale_of_le {t₀ T h t : ℝ} (ht : t₀ + T ≤ t) :
    prescribedTimeScale t₀ T h t = 1 :=
  prescribedTimeScale_apply_of_notMem fun hmem ↦ (not_lt_of_ge ht) hmem.2

/-- `prescribedTimeScale` is strictly positive everywhere. -/
theorem prescribedTimeScale_pos (t₀ T h t : ℝ) : 0 < prescribedTimeScale t₀ T h t := by
  by_cases ht : t ∈ Ico t₀ (t₀ + T)
  · rw [prescribedTimeScale_apply_mem ht]
    have hT : 0 < T := by linarith [ht.1, ht.2]
    have hden : 0 < T + t₀ - t := by linarith [ht.2]
    exact div_pos (Real.rpow_pos_of_pos hT h) (Real.rpow_pos_of_pos hden h)
  · rw [prescribedTimeScale_apply_of_notMem ht]; exact zero_lt_one

/-- For `0 ≤ h`, `1 ≤ prescribedTimeScale t₀ T h t` everywhere. -/
theorem one_le_prescribedTimeScale {t₀ T h t : ℝ} (hh : 0 ≤ h) :
    1 ≤ prescribedTimeScale t₀ T h t := by
  by_cases ht : t ∈ Ico t₀ (t₀ + T)
  · rw [prescribedTimeScale_eq_div_rpow ht]
    have hden : 0 < T + t₀ - t := by linarith [ht.2]
    have hratio : 1 ≤ T / (T + t₀ - t) := (one_le_div hden).mpr (by linarith [ht.1])
    exact Real.one_le_rpow hratio hh
  · rw [prescribedTimeScale_apply_of_notMem ht]

/-- Continuity of `prescribedTimeScale t₀ T h` on `[t₀, t₀ + T)`. -/
theorem continuousOn_prescribedTimeScale (t₀ T h : ℝ) :
    ContinuousOn (prescribedTimeScale t₀ T h) (Ico t₀ (t₀ + T)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ T ^ h / (T + t₀ - t) ^ h) (Ico t₀ (t₀ + T)) := by
    refine continuousOn_const.div ?_ fun t ht ↦ ?_
    · exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun s hs ↦
        Or.inl (sub_ne_zero.mpr (by linarith [hs.2]))
    · exact (Real.rpow_pos_of_pos (by linarith [ht.2]) h).ne'
  exact hcont.congr fun t ht ↦ prescribedTimeScale_apply_mem ht

/-- Blow-up of `prescribedTimeScale t₀ T h` as `t → (t₀ + T)⁻` for `0 < T` and `0 < h`. -/
theorem tendsto_prescribedTimeScale_atTop {t₀ T h : ℝ} (hT : 0 < T) (hh : 0 < h) :
    Tendsto (prescribedTimeScale t₀ T h) (𝓝[<] (t₀ + T)) atTop := by
  have hIco : Ico t₀ (t₀ + T) ∈ 𝓝[<] (t₀ + T) := Ico_mem_nhdsLT (by linarith)
  have hden : Tendsto (fun t : ℝ ↦ T + t₀ - t) (𝓝[<] (t₀ + T)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ ?_⟩
    · have hc : Continuous (fun t : ℝ ↦ T + t₀ - t) := by fun_prop
      have htend := (hc.tendsto (t₀ + T)).mono_left (nhdsWithin_le_nhds (s := Iio (t₀ + T)))
      simpa [show T + t₀ - (t₀ + T) = 0 by ring] using htend
    · simp only [mem_Iio] at ht
      simp only [mem_Ioi]
      linarith
  have hratio : Tendsto (fun t : ℝ ↦ T / (T + t₀ - t)) (𝓝[<] (t₀ + T)) atTop := by
    simp_rw [div_eq_mul_inv]
    exact Tendsto.const_mul_atTop hT (tendsto_inv_nhdsGT_zero.comp hden)
  have hrpow : Tendsto (fun t : ℝ ↦ (T / (T + t₀ - t)) ^ h) (𝓝[<] (t₀ + T)) atTop :=
    (tendsto_rpow_atTop hh).comp hratio
  refine hrpow.congr' ?_
  filter_upwards [hIco] with t ht
  exact (prescribedTimeScale_eq_div_rpow ht).symm

/-- Decay of `(prescribedTimeScale t₀ T h t) ^ (-α)` to `0` as `t → (t₀ + T)⁻` for `0 < T`,
`0 < h`, and `0 < α`. -/
theorem tendsto_prescribedTimeScale_rpow_neg {t₀ T h α : ℝ} (hT : 0 < T) (hh : 0 < h)
    (hα : 0 < α) :
    Tendsto (fun t ↦ (prescribedTimeScale t₀ T h t) ^ (-α)) (𝓝[<] (t₀ + T)) (𝓝 0) := by
  have hpow : Tendsto (fun t ↦ ((prescribedTimeScale t₀ T h t) ^ α)⁻¹) (𝓝[<] (t₀ + T)) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hα).comp
      (tendsto_prescribedTimeScale_atTop hT hh))
  refine hpow.congr fun t ↦ ?_
  exact (Real.rpow_neg (prescribedTimeScale_pos t₀ T h t).le α).symm

/-- Logarithmic derivative rate `prescribedTimeLogRate` corresponding to `\dot{\varrho} / \varrho`:
`h / (T + t₀ - t)` on `[t₀, t₀ + T)` and `0` otherwise. -/
noncomputable def prescribedTimeLogRate (t₀ T h t : ℝ) : ℝ :=
  if t ∈ Ico t₀ (t₀ + T) then h / (T + t₀ - t) else 0

/-- Definitional unfolding of `prescribedTimeLogRate`. -/
lemma prescribedTimeLogRate_def (t₀ T h t : ℝ) :
    prescribedTimeLogRate t₀ T h t = if t ∈ Ico t₀ (t₀ + T) then h / (T + t₀ - t) else 0 := rfl

/-- Evaluation of `prescribedTimeLogRate` on `[t₀, t₀ + T)`. -/
lemma prescribedTimeLogRate_apply_mem {t₀ T h t : ℝ} (ht : t ∈ Ico t₀ (t₀ + T)) :
    prescribedTimeLogRate t₀ T h t = h / (T + t₀ - t) := by
  simp [prescribedTimeLogRate, ht]

/-- Evaluation of `prescribedTimeLogRate` outside `[t₀, t₀ + T)`. -/
lemma prescribedTimeLogRate_apply_of_notMem {t₀ T h t : ℝ} (ht : t ∉ Ico t₀ (t₀ + T)) :
    prescribedTimeLogRate t₀ T h t = 0 := by
  simp [prescribedTimeLogRate, ht]

/-- Nonnegativity of `prescribedTimeLogRate` for `0 ≤ h`. -/
lemma prescribedTimeLogRate_nonneg {t₀ T h : ℝ} (hh : 0 ≤ h) (t : ℝ) :
    0 ≤ prescribedTimeLogRate t₀ T h t := by
  by_cases ht : t ∈ Ico t₀ (t₀ + T)
  · rw [prescribedTimeLogRate_apply_mem ht]
    exact div_nonneg hh (by linarith [ht.2])
  · rw [prescribedTimeLogRate_apply_of_notMem ht]

/-- Strict positivity of `prescribedTimeLogRate` on `[t₀, t₀ + T)` for `0 < h`. -/
lemma prescribedTimeLogRate_pos {t₀ T h t : ℝ} (hh : 0 < h) (ht : t ∈ Ico t₀ (t₀ + T)) :
    0 < prescribedTimeLogRate t₀ T h t := by
  rw [prescribedTimeLogRate_apply_mem ht]
  exact div_pos hh (by linarith [ht.2])

/-- Continuity of `prescribedTimeLogRate t₀ T h` on `[t₀, t₀ + T)`. -/
theorem continuousOn_prescribedTimeLogRate (t₀ T h : ℝ) :
    ContinuousOn (prescribedTimeLogRate t₀ T h) (Ico t₀ (t₀ + T)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ h / (T + t₀ - t)) (Ico t₀ (t₀ + T)) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht ↦
      sub_ne_zero.mpr (by linarith [ht.2])
  exact hcont.congr fun t ht ↦ prescribedTimeLogRate_apply_mem ht

private lemma hasDerivAt_scale_formula {t₀ T h t : ℝ} (hT : 0 < T) (ht : t < t₀ + T) :
    HasDerivAt (fun s : ℝ ↦ T ^ h / (T + t₀ - s) ^ h)
      ((T ^ h / (T + t₀ - t) ^ h) * (h / (T + t₀ - t))) t := by
  have hu_pos : 0 < T + t₀ - t := by linarith
  have hu : HasDerivAt (fun s : ℝ ↦ T + t₀ - s) (-1) t :=
    ((hasDerivAt_const t (T + t₀)).sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hrpow : HasDerivAt (fun s : ℝ ↦ (T + t₀ - s) ^ (-h))
      ((-h) * (T + t₀ - t) ^ (-h - 1) * (-1)) t :=
    (hu.rpow_const (p := -h) (Or.inl hu_pos.ne')).congr_deriv (by ring)
  have hmul : HasDerivAt (fun s : ℝ ↦ T ^ h * (T + t₀ - s) ^ (-h))
      (T ^ h * ((-h) * (T + t₀ - t) ^ (-h - 1) * (-1))) t :=
    hrpow.const_mul (T ^ h)
  have hfun : (fun s : ℝ ↦ T ^ h / (T + t₀ - s) ^ h) =ᶠ[𝓝 t]
      fun s : ℝ ↦ T ^ h * (T + t₀ - s) ^ (-h) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    have hs_pos : 0 < T + t₀ - s := by linarith [mem_Iio.mp hs]
    rw [div_eq_mul_inv, Real.rpow_neg hs_pos.le]
  refine (hmul.congr_of_eventuallyEq hfun).congr_deriv ?_
  rw [Real.rpow_sub_one hu_pos.ne', Real.rpow_neg hu_pos.le]
  have hne : (T + t₀ - t) ^ h ≠ 0 := (Real.rpow_pos_of_pos hu_pos h).ne'
  have hu_ne : T + t₀ - t ≠ 0 := hu_pos.ne'
  field_simp [hne, hu_ne]

/-- Two-sided derivative of `prescribedTimeScale` on `(t₀, t₀ + T)`. -/
theorem hasDerivAt_prescribedTimeScale_Ioo {t₀ T h t : ℝ} (ht : t ∈ Ioo t₀ (t₀ + T)) :
    HasDerivAt (prescribedTimeScale t₀ T h)
      (prescribedTimeScale t₀ T h t * (h / (T + t₀ - t))) t := by
  have hT : 0 < T := by linarith [ht.1, ht.2]
  have hf := hasDerivAt_scale_formula hT ht.2 (h := h)
  rw [← prescribedTimeScale_apply_mem (Ioo_subset_Ico_self ht)] at hf
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact prescribedTimeScale_apply_mem (Ioo_subset_Ico_self hs)

/-- Two-sided derivative of `prescribedTimeScale` on `(-∞, t₀)` is `0`. -/
theorem hasDerivAt_prescribedTimeScale_Iio {t₀ T h t : ℝ} (ht : t < t₀) :
    HasDerivAt (prescribedTimeScale t₀ T h) 0 t := by
  refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds ht] with s hs
  exact prescribedTimeScale_of_lt hs

/-- Two-sided derivative of `prescribedTimeScale` on `(t₀ + T, ∞)` is `0`. -/
theorem hasDerivAt_prescribedTimeScale_Ioi {t₀ T h t : ℝ} (ht : t₀ + T < t) :
    HasDerivAt (prescribedTimeScale t₀ T h) 0 t := by
  refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact prescribedTimeScale_of_le (mem_Ioi.mp hs).le

/-- Unconditional right-hand derivative of `prescribedTimeScale` at every `t : ℝ`. -/
theorem hasDerivWithinAt_prescribedTimeScale (t₀ T h t : ℝ) :
    HasDerivWithinAt (prescribedTimeScale t₀ T h)
      (prescribedTimeScale t₀ T h t * prescribedTimeLogRate t₀ T h t) (Ici t) t := by
  by_cases ht1 : t < t₀
  · rw [prescribedTimeLogRate_apply_of_notMem fun hmem ↦ (not_le_of_gt ht1) hmem.1, mul_zero]
    exact (hasDerivAt_prescribedTimeScale_Iio ht1).hasDerivWithinAt
  · push Not at ht1
    by_cases ht2 : t < t₀ + T
    · have ht : t ∈ Ico t₀ (t₀ + T) := ⟨ht1, ht2⟩
      have hT : 0 < T := by linarith
      have hf := (hasDerivAt_scale_formula hT ht2 (h := h)).hasDerivWithinAt (s := Ici t)
      rw [← prescribedTimeScale_apply_mem ht, ← prescribedTimeLogRate_apply_mem ht] at hf
      have hmem : Ico t (t₀ + T) ∈ 𝓝[Ici t] t := by
        rw [← Ici_inter_Iio]
        exact inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht2)
      exact hf.congr_of_eventuallyEq
        (Eventually.mono hmem fun s hs ↦ prescribedTimeScale_apply_mem ⟨ht1.trans hs.1, hs.2⟩)
        (prescribedTimeScale_apply_mem ht)
    · push Not at ht2
      rw [prescribedTimeLogRate_apply_of_notMem fun hmem ↦ (not_lt_of_ge ht2) hmem.2, mul_zero]
      refine (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt.congr ?_
        (prescribedTimeScale_of_le ht2)
      intro s hs
      exact prescribedTimeScale_of_le (ht2.trans hs)

/-- Evaluation of `deriv ϱ / ϱ` on `(t₀, t₀ + T)`. -/
theorem deriv_div_prescribedTimeScale_Ioo {t₀ T h t : ℝ} (ht : t ∈ Ioo t₀ (t₀ + T)) :
    deriv (prescribedTimeScale t₀ T h) t / prescribedTimeScale t₀ T h t =
      prescribedTimeLogRate t₀ T h t := by
  rw [(hasDerivAt_prescribedTimeScale_Ioo ht).deriv,
    mul_div_cancel_left₀ _ (prescribedTimeScale_pos t₀ T h t).ne',
    prescribedTimeLogRate_apply_mem (Ioo_subset_Ico_self ht)]

/-- Evaluation of `deriv ϱ / ϱ` on `(-∞, t₀)`. -/
theorem deriv_div_prescribedTimeScale_Iio {t₀ T h t : ℝ} (ht : t < t₀) :
    deriv (prescribedTimeScale t₀ T h) t / prescribedTimeScale t₀ T h t =
      prescribedTimeLogRate t₀ T h t := by
  rw [(hasDerivAt_prescribedTimeScale_Iio ht).deriv, zero_div,
    prescribedTimeLogRate_apply_of_notMem fun hmem ↦ (not_le_of_gt ht) hmem.1]

/-- Evaluation of `deriv ϱ / ϱ` on `(t₀ + T, ∞)`. -/
theorem deriv_div_prescribedTimeScale_Ioi {t₀ T h t : ℝ} (ht : t₀ + T < t) :
    deriv (prescribedTimeScale t₀ T h) t / prescribedTimeScale t₀ T h t =
      prescribedTimeLogRate t₀ T h t := by
  rw [(hasDerivAt_prescribedTimeScale_Ioi ht).deriv, zero_div,
    prescribedTimeLogRate_apply_of_notMem fun hmem ↦ (not_lt_of_ge ht.le) hmem.2]

/-- Evaluation of `(derivWithin ϱ (Ici t) t) / ϱ t` for every `t : ℝ` (including `t = t₀` and
`t = t₀ + T`). -/
theorem derivWithin_div_prescribedTimeScale (t₀ T h t : ℝ) :
    derivWithin (prescribedTimeScale t₀ T h) (Ici t) t / prescribedTimeScale t₀ T h t =
      prescribedTimeLogRate t₀ T h t := by
  rw [(hasDerivWithinAt_prescribedTimeScale t₀ T h t).derivWithin (uniqueDiffWithinAt_Ici t),
    mul_div_cancel_left₀ _ (prescribedTimeScale_pos t₀ T h t).ne']

/-- Right-hand derivative of `s ↦ (prescribedTimeScale t₀ T h s) ^ α` for any `α : ℝ`. -/
theorem hasDerivWithinAt_prescribedTimeScale_rpow (t₀ T h α t : ℝ) :
    HasDerivWithinAt (fun s ↦ (prescribedTimeScale t₀ T h s) ^ α)
      (α * (prescribedTimeScale t₀ T h t) ^ α * prescribedTimeLogRate t₀ T h t) (Ici t) t := by
  have hpos := prescribedTimeScale_pos t₀ T h t
  have hrpow := (hasDerivWithinAt_prescribedTimeScale t₀ T h t).rpow_const (p := α)
    (Or.inl hpos.ne')
  refine hrpow.congr_deriv ?_
  rw [Real.rpow_sub_one hpos.ne']
  have hne : prescribedTimeScale t₀ T h t ≠ 0 := hpos.ne'
  field_simp [hne]

/-- Prescribed-time stability of a scalar Lyapunov function `W : ℝ → ℝ` from `t₀` over horizon
`T`: left-hand limit `0` at `t₀ + T` and `W t = 0` for all `t ≥ t₀ + T`. -/
def IsPrescribedTimeStable (t₀ T : ℝ) (W : ℝ → ℝ) : Prop :=
  Tendsto W (𝓝[<] (t₀ + T)) (𝓝 0) ∧ ∀ t ∈ Ici (t₀ + T), W t = 0

/-- Definitional unfolding of `IsPrescribedTimeStable`. -/
lemma isPrescribedTimeStable_def (t₀ T : ℝ) (W : ℝ → ℝ) :
    IsPrescribedTimeStable t₀ T W =
      (Tendsto W (𝓝[<] (t₀ + T)) (𝓝 0) ∧ ∀ t ∈ Ici (t₀ + T), W t = 0) := rfl

/-- Characterization of `IsPrescribedTimeStable`. -/
@[simp, grind =]
lemma isPrescribedTimeStable_iff {t₀ T : ℝ} {W : ℝ → ℝ} :
    IsPrescribedTimeStable t₀ T W ↔
      Tendsto W (𝓝[<] (t₀ + T)) (𝓝 0) ∧ ∀ t ∈ Ici (t₀ + T), W t = 0 := Iff.rfl

/-- State-dependent prescribed-time stability of `V : X → ℝ → ℝ` along a trajectory `x : ℝ → X`.
-/
def IsPrescribedTimeStableAlong {X : Type*} (t₀ T : ℝ) (V : X → ℝ → ℝ) (x : ℝ → X) : Prop :=
  IsPrescribedTimeStable t₀ T fun t ↦ V (x t) t

/-- Definitional unfolding of `IsPrescribedTimeStableAlong`. -/
lemma isPrescribedTimeStableAlong_def {X : Type*} (t₀ T : ℝ) (V : X → ℝ → ℝ) (x : ℝ → X) :
    IsPrescribedTimeStableAlong t₀ T V x =
      IsPrescribedTimeStable t₀ T fun t ↦ V (x t) t := rfl

/-- Characterization of `IsPrescribedTimeStableAlong`. -/
@[simp, grind =]
lemma isPrescribedTimeStableAlong_iff {X : Type*} {t₀ T : ℝ} {V : X → ℝ → ℝ} {x : ℝ → X} :
    IsPrescribedTimeStableAlong t₀ T V x ↔
      Tendsto (fun t ↦ V (x t) t) (𝓝[<] (t₀ + T)) (𝓝 0) ∧
        ∀ t ∈ Ici (t₀ + T), V (x t) t = 0 := Iff.rfl

/-- Scalar prescribed-time ODE decay: if `0 < T`, `0 < h`, and `W : ℝ → ℝ` is continuous on
`[t₀, ∞)` with `W'(t) = -(κ + 2 (ϱ'(t)/ϱ(t))) W(t)` on `[t₀, t₀ + T)` and on `[t₀ + T, ∞)`,
then `W t = ϱ(t)^(-2) exp(-κ(t - t₀)) W t₀` on `[t₀, t₀ + T)`, `W t = 0` on `[t₀ + T, ∞)`, and
`W` is prescribed-time stable. -/
theorem prescribedTimeStable_of_deriv_eq {t₀ T h κ : ℝ} (hT : 0 < T) (hh : 0 < h)
    {W : ℝ → ℝ} (hcont : ContinuousOn W (Ici t₀))
    (hderiv_ico : ∀ t ∈ Ico t₀ (t₀ + T),
      HasDerivWithinAt W (-(κ + 2 * prescribedTimeLogRate t₀ T h t) * W t) (Ici t) t)
    (hderiv_ici : ∀ t ∈ Ici (t₀ + T), HasDerivWithinAt W (-κ * W t) (Ici t) t) :
    (∀ t ∈ Ico t₀ (t₀ + T),
      W t = (prescribedTimeScale t₀ T h t) ^ (-2 : ℝ) * Real.exp (-κ * (t - t₀)) * W t₀) ∧
      (∀ t ∈ Ici (t₀ + T), W t = 0) ∧
      IsPrescribedTimeStable t₀ T W := by
  let g : ℝ → ℝ := fun t ↦ (prescribedTimeScale t₀ T h t) ^ (2 : ℝ) * Real.exp (κ * (t - t₀)) * W t
  have hg_cont : ContinuousOn g (Ico t₀ (t₀ + T)) := by
    refine (((ContinuousOn.rpow_const (continuousOn_prescribedTimeScale t₀ T h)
      fun t _ ↦ Or.inl (prescribedTimeScale_pos t₀ T h t).ne').mul
      (Continuous.continuousOn (by fun_prop))).mul (hcont.mono Ico_subset_Ici_self))
  have hg_deriv : ∀ t ∈ Ico t₀ (t₀ + T), HasDerivWithinAt g 0 (Ici t) t := fun t ht ↦ by
    have hr := hasDerivWithinAt_prescribedTimeScale_rpow t₀ T h 2 t
    have he : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (κ * (s - t₀)))
        (κ * Real.exp (κ * (t - t₀))) (Ici t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ κ * (s - t₀)) κ t := by
        simpa using ((hasDerivAt_id t).sub_const t₀).const_mul κ
      simpa [mul_comm] using hlin.exp.hasDerivWithinAt
    refine ((hr.mul he).mul (hderiv_ico t ht)).congr_deriv ?_
    change ((2 * prescribedTimeScale t₀ T h t ^ (2 : ℝ) * prescribedTimeLogRate t₀ T h t) *
        Real.exp (κ * (t - t₀)) +
        prescribedTimeScale t₀ T h t ^ (2 : ℝ) * (κ * Real.exp (κ * (t - t₀)))) * W t +
      (prescribedTimeScale t₀ T h t ^ (2 : ℝ) * Real.exp (κ * (t - t₀))) *
        (-(κ + 2 * prescribedTimeLogRate t₀ T h t) * W t) = 0
    ring
  have hg_eq : ∀ t ∈ Ico t₀ (t₀ + T), g t = W t₀ := fun t ht ↦ by
    have hsub : Icc t₀ t ⊆ Ico t₀ (t₀ + T) := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hup := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (hg_cont.mono hsub) (fun s hs ↦ hg_deriv s (hsub (Ico_subset_Icc_self hs)))
      (fun _ _ ↦ by simp) ⟨ht.1, le_rfl⟩
    have hlo := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (hg_cont.mono hsub).neg (fun s hs ↦ (hg_deriv s (hsub (Ico_subset_Icc_self hs))).neg)
      (fun _ _ ↦ by simp) ⟨ht.1, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, Pi.neg_apply] at hup hlo
    have hgt₀ : g t₀ = W t₀ := by simp [g, prescribedTimeScale_self hT]
    linarith
  have hformula : ∀ t ∈ Ico t₀ (t₀ + T),
      W t = (prescribedTimeScale t₀ T h t) ^ (-2 : ℝ) * Real.exp (-κ * (t - t₀)) * W t₀ := by
    intro t ht
    have hpos := prescribedTimeScale_pos t₀ T h t
    have hpow_inv : (prescribedTimeScale t₀ T h t) ^ (-2 : ℝ) *
        (prescribedTimeScale t₀ T h t) ^ (2 : ℝ) = 1 := by
      rw [← Real.rpow_add hpos]; norm_num
    have hexp_inv : Real.exp (-κ * (t - t₀)) * Real.exp (κ * (t - t₀)) = 1 := by
      rw [← Real.exp_add]; simp
    calc W t = 1 * 1 * W t := by ring
      _ = ((prescribedTimeScale t₀ T h t) ^ (-2 : ℝ) *
            (prescribedTimeScale t₀ T h t) ^ (2 : ℝ)) *
          (Real.exp (-κ * (t - t₀)) * Real.exp (κ * (t - t₀))) * W t := by
            rw [hpow_inv, hexp_inv]
      _ = (prescribedTimeScale t₀ T h t) ^ (-2 : ℝ) * Real.exp (-κ * (t - t₀)) * g t := by
            dsimp [g]; ring
      _ = (prescribedTimeScale t₀ T h t) ^ (-2 : ℝ) * Real.exp (-κ * (t - t₀)) * W t₀ := by
            rw [hg_eq t ht]
  have hlim : Tendsto W (𝓝[<] (t₀ + T)) (𝓝 0) := by
    have hIco : Ico t₀ (t₀ + T) ∈ 𝓝[<] (t₀ + T) := Ico_mem_nhdsLT (by linarith)
    have hprod : Tendsto (fun t ↦ (prescribedTimeScale t₀ T h t) ^ (-2 : ℝ) *
        (Real.exp (-κ * (t - t₀)) * W t₀)) (𝓝[<] (t₀ + T))
        (𝓝 (0 * (Real.exp (-κ * T) * W t₀))) := by
      refine (tendsto_prescribedTimeScale_rpow_neg hT hh (by norm_num)).mul ?_
      have hc : Continuous fun t : ℝ ↦ Real.exp (-κ * (t - t₀)) * W t₀ := by fun_prop
      simpa [add_sub_cancel_left] using (hc.tendsto (t₀ + T)).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hIco] with t ht
    rw [hformula t ht, mul_assoc]
  have hdeadline : W (t₀ + T) = 0 := by
    have hne : (𝓝[Ico t₀ (t₀ + T)] (t₀ + T)).NeBot :=
      right_nhdsWithin_Ico_neBot (by linarith : t₀ < t₀ + T)
    have hcont_at : ContinuousWithinAt W (Ico t₀ (t₀ + T)) (t₀ + T) :=
      (hcont (t₀ + T) (by change t₀ ≤ t₀ + T; linarith)).mono Ico_subset_Ici_self
    have hnhds : 𝓝[Ico t₀ (t₀ + T)] (t₀ + T) = 𝓝[<] (t₀ + T) :=
      nhdsWithin_Ico_eq_nhdsLT (by linarith)
    have hlim' : Tendsto W (𝓝[Ico t₀ (t₀ + T)] (t₀ + T)) (𝓝 0) := by rwa [hnhds]
    exact tendsto_nhds_unique hcont_at.tendsto hlim'
  have hici : ∀ t ∈ Ici (t₀ + T), W t = 0 := fun t ht ↦ by
    have hsub : Ici (t₀ + T) ⊆ Ici t₀ := Ici_subset_Ici.mpr (by linarith)
    have hup := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (hcont.mono hsub)
      hderiv_ici (fun _ _ ↦ le_rfl) ht
    have hlo := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := κ) (hcont.mono hsub).neg
      (fun s hs ↦ (hderiv_ici s hs).neg) (fun s _ ↦ by
        simp only [Pi.neg_apply, mul_neg, le_rfl]) ht
    rw [hdeadline, zero_mul] at hup
    change -W t ≤ (-W (t₀ + T)) * Real.exp (-κ * (t - (t₀ + T))) at hlo
    rw [hdeadline, neg_zero, zero_mul] at hlo
    linarith
  exact ⟨hformula, hici, hlim, hici⟩

/-- Counterexample exhibiting an explicit continuous Lyapunov function `W` satisfying all scalar
prescribed-time ODE hypotheses (`0 ≤ t₀`, `0 < T`, `0 < h`, `0 < κ`, `0 < W t₀`, continuity on
`[t₀, ∞)`, and `W'(t) = -(κ + 2 ϱ'(t)/ϱ(t)) W(t)` on `[t₀, t₀ + T)` and on `[t₀ + T, ∞)`), for
which the post-deadline formula `ϱ(t)^(-2) exp(-κ(t - t₀)) W(t₀)` disagrees with `W(t)` for every
`t ≥ t₀ + T` and fails `IsPrescribedTimeStable t₀ T`. -/
theorem lemma1_post_deadline_formula_counterexample :
    ∃ (t₀ T h κ : ℝ) (W : ℝ → ℝ),
      0 ≤ t₀ ∧ 0 < T ∧ 0 < h ∧ 0 < κ ∧ 0 < W t₀ ∧
      ContinuousOn W (Ici t₀) ∧
      (∀ t ∈ Ico t₀ (t₀ + T),
        HasDerivWithinAt W (-(κ + 2 * prescribedTimeLogRate t₀ T h t) * W t) (Ici t) t) ∧
      (∀ t ∈ Ici (t₀ + T), HasDerivWithinAt W (-κ * W t) (Ici t) t) ∧
      (∀ t ≥ t₀ + T,
        W t ≠ (prescribedTimeScale t₀ T h t) ^ (-2 : ℝ) * Real.exp (-κ * (t - t₀)) * W t₀) ∧
      ¬ IsPrescribedTimeStable t₀ T
        fun s ↦ (prescribedTimeScale t₀ T h s) ^ (-2 : ℝ) * Real.exp (-κ * (s - t₀)) * W t₀ := by
  let W : ℝ → ℝ := fun t ↦ if t < 1 then (1 - t) ^ 2 * Real.exp (-t) else 0
  have hW0 : W 0 = 1 := by simp [W]
  have hW_cont : ContinuousOn W (Ici 0) := by
    let g : ℝ → ℝ := fun t ↦ (1 - t) ^ 2 * Real.exp (-t)
    have hg_cont : Continuous g := by fun_prop
    have hg1 : g 1 = 0 := by simp [g]
    intro t _
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · have hmem : Iio (1 : ℝ) ∈ 𝓝[Ici 0] t := nhdsWithin_le_nhds (Iio_mem_nhds hlt)
      exact hg_cont.continuousWithinAt.congr_of_eventuallyEq
        (Eventually.mono hmem fun s hs ↦ by simp [W, g, hs]) (by simp [W, g, hlt])
    · have hleft : Tendsto W (𝓝[<] 1) (𝓝 (W 1)) := by
        have hW1 : W 1 = 0 := by simp [W]
        rw [hW1, ← hg1]
        exact ((hg_cont.tendsto 1).mono_left nhdsWithin_le_nhds).congr'
          (Eventually.mono self_mem_nhdsWithin fun s hs ↦ by simp [W, g, hs])
      have hright : Tendsto W (𝓝[>] 1) (𝓝 (W 1)) := by
        have hW1 : W 1 = 0 := by simp [W]
        rw [hW1]
        exact tendsto_const_nhds.congr'
          (Eventually.mono self_mem_nhdsWithin fun s hs ↦ by simp [W, not_lt.mpr hs.le])
      exact (continuousAt_iff_continuous_left'_right'.mpr ⟨hleft, hright⟩).continuousWithinAt
    · have hmem : Ioi (1 : ℝ) ∈ 𝓝[Ici 0] t := nhdsWithin_le_nhds (Ioi_mem_nhds hgt)
      exact (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
        (Eventually.mono hmem fun s hs ↦ by simp [W, not_lt.mpr hs.le])
        (by simp [W, not_lt.mpr hgt.le])
  have hico : ∀ t ∈ Ico (0 : ℝ) (0 + 1),
      HasDerivWithinAt W (-(1 + 2 * prescribedTimeLogRate 0 1 1 t) * W t) (Ici t) t := by
    intro t ht
    rw [zero_add] at ht
    have hmem : Iio (1 : ℝ) ∈ 𝓝[Ici t] t := nhdsWithin_le_nhds (Iio_mem_nhds ht.2)
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * (1 - t)) t := by
      have hu : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
      have hp := hu.pow 2
      refine hp.congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg).exp
    have hprod : HasDerivWithinAt (fun s : ℝ ↦ (1 - s) ^ 2 * Real.exp (-s))
        ((-2 * (1 - t)) * Real.exp (-t) + (1 - t) ^ 2 * (-Real.exp (-t))) (Ici t) t :=
      (hd1.mul hd2).hasDerivWithinAt
    have hcongr : HasDerivWithinAt W
        ((-2 * (1 - t)) * Real.exp (-t) + (1 - t) ^ 2 * (-Real.exp (-t))) (Ici t) t :=
      hprod.congr_of_eventuallyEq
        (Eventually.mono hmem fun s hs ↦ by simp [W, show s < 1 from hs])
        (by simp [W, ht.2])
    refine hcongr.congr_deriv ?_
    have hrate : prescribedTimeLogRate 0 1 1 t = 1 / (1 - t) := by
      rw [prescribedTimeLogRate_apply_mem (by simpa [zero_add] using ht)]; ring_nf
    have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
    simp only [W, ht.2, ↓reduceIte, hrate]
    field_simp [hne]
    ring
  have hici : ∀ t ∈ Ici ((0 : ℝ) + 1), HasDerivWithinAt W (-1 * W t) (Ici t) t := by
    intro t ht
    rw [zero_add] at ht
    have h0 : W t = 0 := by simp [W, not_lt.mpr ht]
    rw [h0, mul_zero]
    exact (hasDerivWithinAt_const t (Ici t) 0).congr_of_eventuallyEq
      (Eventually.mono self_mem_nhdsWithin fun s hs ↦ by simp [W, not_lt.mpr (ht.trans hs)]) h0
  refine ⟨0, 1, 1, 1, W, le_rfl, one_pos, one_pos, one_pos, by norm_num [hW0], hW_cont,
    hico, hici, ?_, ?_⟩
  · intro t ht
    rw [zero_add] at ht
    have hWt : W t = 0 := by simp [W, not_lt.mpr ht]
    rw [hWt, prescribedTimeScale_of_le (by simpa [zero_add] using ht), Real.one_rpow,
      one_mul, hW0, mul_one]
    exact (Real.exp_pos _).ne
  · intro hstab
    have hval := hstab.2 (0 + 1) le_rfl
    dsimp only at hval
    rw [prescribedTimeScale_deadline, Real.one_rpow, one_mul, hW0, mul_one] at hval
    exact (Real.exp_pos _).ne' hval

/-- Differential-inequality prescribed-time comparison lemma: if `W ≥ 0` is continuous on `[t₀, ∞)`,
`W'(t) ≤ -α * prescribedTimeLogRate t₀ T h t * W t` on `[t₀, t₀ + T)`, and `W'(t) ≤ 0` on
`[t₀ + T, ∞)`, then `W t ≤ W t₀ * ϱ(t; t₀, T) ^ (-α)` on `[t₀, t₀ + T)` and `W` is prescribed-time
stable. -/
theorem prescribedTimeStable_of_deriv_le_scale {t₀ T h α : ℝ} (hT : 0 < T) (hh : 0 < h)
    (hα : 0 < α) {W W' : ℝ → ℝ} (hcont : ContinuousOn W (Ici t₀))
    (hnn : ∀ t ∈ Ici t₀, 0 ≤ W t)
    (hico : ∀ t ∈ Ico t₀ (t₀ + T),
      HasDerivWithinAt W (W' t) (Ici t) t ∧
        W' t ≤ -α * prescribedTimeLogRate t₀ T h t * W t)
    (hici : ∀ t ∈ Ici (t₀ + T), HasDerivWithinAt W (W' t) (Ici t) t ∧ W' t ≤ 0) :
    (∀ t ∈ Ico t₀ (t₀ + T), W t ≤ W t₀ * (prescribedTimeScale t₀ T h t) ^ (-α)) ∧
      IsPrescribedTimeStable t₀ T W := by
  let Z : ℝ → ℝ := fun t ↦ (prescribedTimeScale t₀ T h t) ^ α * W t
  have hZ_cont : ContinuousOn Z (Ico t₀ (t₀ + T)) :=
    (ContinuousOn.rpow_const (continuousOn_prescribedTimeScale t₀ T h)
      fun t _ ↦ Or.inl (prescribedTimeScale_pos t₀ T h t).ne').mul (hcont.mono Ico_subset_Ici_self)
  have hZ_deriv : ∀ t ∈ Ico t₀ (t₀ + T),
      HasDerivWithinAt Z
        ((α * (prescribedTimeScale t₀ T h t) ^ α * prescribedTimeLogRate t₀ T h t) * W t +
          (prescribedTimeScale t₀ T h t) ^ α * W' t) (Ici t) t := fun t ht ↦
    (hasDerivWithinAt_prescribedTimeScale_rpow t₀ T h α t).mul (hico t ht).1
  have hZ_nonpos : ∀ t ∈ Ico t₀ (t₀ + T),
      (α * (prescribedTimeScale t₀ T h t) ^ α * prescribedTimeLogRate t₀ T h t) * W t +
        (prescribedTimeScale t₀ T h t) ^ α * W' t ≤ 0 := fun t ht ↦ by
    have hpow_pos : 0 < (prescribedTimeScale t₀ T h t) ^ α :=
      Real.rpow_pos_of_pos (prescribedTimeScale_pos t₀ T h t) α
    have hrate := (hico t ht).2
    have hmul : (prescribedTimeScale t₀ T h t) ^ α * W' t ≤
        (prescribedTimeScale t₀ T h t) ^ α * (-α * prescribedTimeLogRate t₀ T h t * W t) :=
      mul_le_mul_of_nonneg_left hrate hpow_pos.le
    linarith
  have hbound : ∀ t ∈ Ico t₀ (t₀ + T), W t ≤ W t₀ * (prescribedTimeScale t₀ T h t) ^ (-α) := by
    intro t ht
    have hsub : Icc t₀ t ⊆ Ico t₀ (t₀ + T) := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (hZ_cont.mono hsub) (fun s hs ↦ hZ_deriv s (hsub (Ico_subset_Icc_self hs)))
      (fun s hs ↦ by simpa using hZ_nonpos s (hsub (Ico_subset_Icc_self hs))) ⟨ht.1, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
    have hZt₀ : Z t₀ = W t₀ := by simp [Z, prescribedTimeScale_self hT]
    rw [hZt₀] at hle
    have hpos := prescribedTimeScale_pos t₀ T h t
    have hpow_inv : (prescribedTimeScale t₀ T h t) ^ (-α) *
        (prescribedTimeScale t₀ T h t) ^ α = 1 := by
      rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
    calc W t = (prescribedTimeScale t₀ T h t) ^ (-α) * Z t := by
            dsimp [Z]; rw [← mul_assoc, hpow_inv, one_mul]
      _ ≤ (prescribedTimeScale t₀ T h t) ^ (-α) * W t₀ :=
            mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hpos.le _)
      _ = W t₀ * (prescribedTimeScale t₀ T h t) ^ (-α) := mul_comm _ _
  have hlim : Tendsto W (𝓝[<] (t₀ + T)) (𝓝 0) := by
    have hIco : Ico t₀ (t₀ + T) ∈ 𝓝[<] (t₀ + T) := Ico_mem_nhdsLT (by linarith)
    have hup : Tendsto (fun t ↦ W t₀ * (prescribedTimeScale t₀ T h t) ^ (-α))
        (𝓝[<] (t₀ + T)) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_prescribedTimeScale_rpow_neg hT hh hα)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hIco] with t ht; exact hnn t ht.1
    · filter_upwards [hIco] with t ht; exact hbound t ht
  have hdeadline : W (t₀ + T) = 0 := by
    have hne : (𝓝[Ico t₀ (t₀ + T)] (t₀ + T)).NeBot :=
      right_nhdsWithin_Ico_neBot (by linarith : t₀ < t₀ + T)
    have hcont_at : ContinuousWithinAt W (Ico t₀ (t₀ + T)) (t₀ + T) :=
      (hcont (t₀ + T) (by change t₀ ≤ t₀ + T; linarith)).mono Ico_subset_Ici_self
    have hnhds : 𝓝[Ico t₀ (t₀ + T)] (t₀ + T) = 𝓝[<] (t₀ + T) :=
      nhdsWithin_Ico_eq_nhdsLT (by linarith)
    have hlim' : Tendsto W (𝓝[Ico t₀ (t₀ + T)] (t₀ + T)) (𝓝 0) := by rwa [hnhds]
    exact tendsto_nhds_unique hcont_at.tendsto hlim'
  have hzero_ici : ∀ t ∈ Ici (t₀ + T), W t = 0 := fun t ht ↦ by
    have hsub : Ici (t₀ + T) ⊆ Ici t₀ := Ici_subset_Ici.mpr (by linarith)
    have hup := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0) (hcont.mono hsub)
      (fun s hs ↦ (hici s hs).1) (fun s hs ↦ by simpa using (hici s hs).2) ht
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one, hdeadline] at hup
    exact le_antisymm hup (hnn t (hsub ht))
  exact ⟨hbound, hlim, hzero_ici⟩

/-- Unified differential-inequality prescribed-time comparison variant with a single derivative
inequality on `[t₀, ∞)`. -/
theorem prescribedTimeStable_of_deriv_le_scale' {t₀ T h α : ℝ} (hT : 0 < T) (hh : 0 < h)
    (hα : 0 < α) {W W' : ℝ → ℝ} (hcont : ContinuousOn W (Ici t₀))
    (hnn : ∀ t ∈ Ici t₀, 0 ≤ W t)
    (hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt W (W' t) (Ici t) t)
    (hle : ∀ t ∈ Ici t₀, W' t ≤ -α * prescribedTimeLogRate t₀ T h t * W t) :
    (∀ t ∈ Ico t₀ (t₀ + T), W t ≤ W t₀ * (prescribedTimeScale t₀ T h t) ^ (-α)) ∧
      IsPrescribedTimeStable t₀ T W := by
  refine prescribedTimeStable_of_deriv_le_scale hT hh hα hcont hnn
    (fun t ht ↦ ⟨hderiv t ht.1, hle t ht.1⟩)
    (fun t ht ↦ ?_)
  have ht' : t ∈ Ici t₀ := by change t₀ ≤ t; linarith [mem_Ici.mp ht]
  have hrate : prescribedTimeLogRate t₀ T h t = 0 :=
    prescribedTimeLogRate_apply_of_notMem fun hmem ↦ (not_lt_of_ge ht) hmem.2
  refine ⟨hderiv t ht', ?_⟩
  have h1 := hle t ht'
  rw [hrate, mul_zero, zero_mul] at h1
  exact h1

end PrescribedTimeStability

end Papers.arxiv_2310_18915
