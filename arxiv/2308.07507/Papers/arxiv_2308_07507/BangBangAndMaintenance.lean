module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collin Drent, Melvin Drent, Joachim Arts,
   "Condition-Based Production for Stochastically Deteriorating Systems: Optimal Policies and
   Learning", arXiv:2308.07507, https://arxiv.org/abs/2308.07507. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07507.StructuralProperties
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Hazard
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Bang-Bang Optimal Policies, Tactical Maintenance Intervals, and Static Benchmarks

Formalization of bang-bang optimality conditions, monotonic switching curves, tactical maintenance
interval unimodality, static fixed-rate benchmarks, and sequential age-based Erlang maintenance
optimization.

## Main declarations

- `Papers.arxiv_2308_07507.IsBangBangRate`, `Papers.arxiv_2308_07507.IsBangBangPolicy`.
- `Papers.arxiv_2308_07507.bangbang_attained_of_ratio_le`,
  `Papers.arxiv_2308_07507.bangbang_attained_of_div_le`,
  `Papers.arxiv_2308_07507.isBangBang_of_strict_ratio_lt`,
  `Papers.arxiv_2308_07507.bangbangSelector`,
  `Papers.arxiv_2308_07507.bangbangSelector_isMaxOn_of_attained`,
  `Papers.arxiv_2308_07507.bangbangFeedbackPolicy`,
  `Papers.arxiv_2308_07507.feedbackProfit_bangbangFeedbackPolicy`,
  `Papers.arxiv_2308_07507.feedbackProfit_bangbangFeedbackPolicy_of_attained`.
- `Papers.arxiv_2308_07507.bangbang_of_eq`, `Papers.arxiv_2308_07507.bangbang_of_rpow`,
  `Papers.arxiv_2308_07507.bangbang_of_convex_concave`.
- `Papers.arxiv_2308_07507.switchCurve`,
  `Papers.arxiv_2308_07507.switchCurve_monotone_t`,
  `Papers.arxiv_2308_07507.switchCurve_antitone_t`,
  `Papers.arxiv_2308_07507.switchCurve_eq_zero`,
  `Papers.arxiv_2308_07507.switchCurve_antitone_lam`.
- `Papers.arxiv_2308_07507.strictGlobalMax_div_id_of_concaveOn`,
  `Papers.arxiv_2308_07507.optAvgProfit_strictGlobalMax`.
- `Papers.arxiv_2308_07507.erlangCdf`, `Papers.arxiv_2308_07507.erlangTruncExp`,
  `Papers.arxiv_2308_07507.fixedRateObj`,
  `Papers.arxiv_2308_07507.exists_isMaxOn_fixedRateObj`,
  `Papers.arxiv_2308_07507.tendsto_erlangCdf_lam_zero`,
  `Papers.arxiv_2308_07507.tendsto_erlangCdf_xi_atTop`.
- `Papers.arxiv_2308_07507.seqMaintRate`, `Papers.arxiv_2308_07507.erlangHazard`,
  `Papers.arxiv_2308_07507.strictMonoOn_erlangHazard`,
  `Papers.arxiv_2308_07507.existsUnique_min_seqMaintRate`.

## Source correspondence

- `\label{defbangbang}`, `\label{optmaintlength}` in `settings.tex`
  (lines 403–491, 625–629, 1136–1215).

## Formalization Notes

- The ratio bang-bang criterion requires $r(0) = 0$ (in addition to $f(s) > 0$ on $(0, \bar{s}]$ or
  the cross-multiplied form $r(s) f(\bar{s}) \le r(\bar{s}) f(s)$). Under $r(0) < 0$ and $f > 0$ on
  $(0, \bar{s}]$, an interior rate can strictly beat both $0$ and $\bar{s}$ even when
  $r(s)/f(s) < r(\bar{s})/f(\bar{s})$ on $(0, \bar{s})$ (see `ErrataAndWitnesses.lean`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2308_07507

section BangBangTheory

/-- A production rate `s` is bang-bang if `s = 0` or `s = sBar`. -/
def IsBangBangRate (sBar s : ℝ) : Prop :=
  s = 0 ∨ s = sBar

/-- Definitional unfolding of `IsBangBangRate`. -/
theorem isBangBangRate_def (sBar s : ℝ) :
    IsBangBangRate sBar s ↔ s = 0 ∨ s = sBar := Iff.rfl

/-- A feedback policy is bang-bang if every control action `pol x t` lies in `{0, sBar}`. -/
def IsBangBangPolicy (P : SystemParams) (pol : FeedbackPolicy P.xi) : Prop :=
  ∀ (x : Fin (P.xi + 1)) (t : ℝ), IsBangBangRate P.sBar (pol x t)

/-- Definitional unfolding of `IsBangBangPolicy`. -/
theorem isBangBangPolicy_def (P : SystemParams) (pol : FeedbackPolicy P.xi) :
    IsBangBangPolicy P pol ↔ ∀ (x : Fin (P.xi + 1)) (t : ℝ), pol x t = 0 ∨ pol x t = P.sBar :=
  Iff.rfl

/-- Under `P.r 0 = 0`, `0 < P.f P.sBar`, and `P.r s * P.f P.sBar ≤ P.r P.sBar * P.f s` on
`(0, P.sBar)`, the stage objective `hjbStage P.r P.f lam d` attains its maximum on `[0, P.sBar]`
at either `0` or `P.sBar`. -/
theorem bangbang_attained_of_ratio_le {P : SystemParams} (hA : IsAssumptionOne P)
    (hr0 : P.r 0 = 0) (hf_pos : 0 < P.f P.sBar)
    (hratio : ∀ s ∈ Ioo 0 P.sBar, P.r s * P.f P.sBar ≤ P.r P.sBar * P.f s)
    (lam d : ℝ) :
    ∃ s ∈ ({(0 : ℝ), P.sBar} : Set ℝ), IsMaxOn (hjbStage P.r P.f lam d) (Icc 0 P.sBar) s := by
  have hmax : ∀ s ∈ Icc 0 P.sBar,
      hjbStage P.r P.f lam d s ≤
        max (hjbStage P.r P.f lam d 0) (hjbStage P.r P.f lam d P.sBar) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact le_max_left _ _
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · exact le_max_right _ _
    have hs_mem : s ∈ Ioo 0 P.sBar := ⟨hs_pos, hs_lt⟩
    have hθ0 : 0 ≤ P.f s / P.f P.sBar := div_nonneg (hA.f_nonneg hs) hf_pos.le
    have hθ1 : 0 ≤ 1 - P.f s / P.f P.sBar :=
      sub_nonneg.mpr ((div_le_one hf_pos).mpr (hA.f_le_sBar hs))
    have h0_eq : hjbStage P.r P.f lam d 0 = 0 := by
      simp only [hjbStage_def, hr0, hA.f_zero, mul_zero, zero_mul, sub_zero]
    have hcomb : hjbStage P.r P.f lam d s ≤
        (1 - P.f s / P.f P.sBar) * hjbStage P.r P.f lam d 0 +
          (P.f s / P.f P.sBar) * hjbStage P.r P.f lam d P.sBar := by
      rw [h0_eq, mul_zero, zero_add]
      have hrat := hratio s hs_mem
      have hdiv : P.r s ≤ (P.f s / P.f P.sBar) * P.r P.sBar := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hf_pos]
        linarith
      simp only [hjbStage_def]
      calc P.r s - lam * P.f s * d
        _ ≤ (P.f s / P.f P.sBar) * P.r P.sBar - lam * P.f s * d := by linarith
        _ = (P.f s / P.f P.sBar) * (P.r P.sBar - lam * P.f P.sBar * d) := by
            field_simp [hf_pos.ne']
    have hmax_le := le_trans hcomb (add_le_add
      (mul_le_mul_of_nonneg_left
        (le_max_left (hjbStage P.r P.f lam d 0) (hjbStage P.r P.f lam d P.sBar)) hθ1)
      (mul_le_mul_of_nonneg_left
        (le_max_right (hjbStage P.r P.f lam d 0) (hjbStage P.r P.f lam d P.sBar)) hθ0))
    simpa only [← add_mul, sub_add_cancel, one_mul] using hmax_le
  rcases le_total (hjbStage P.r P.f lam d 0) (hjbStage P.r P.f lam d P.sBar) with hle | hle
  · refine ⟨P.sBar, Or.inr rfl, fun s hs ↦ (hmax s hs).trans ?_⟩
    rw [max_eq_right hle]
  · refine ⟨0, Or.inl rfl, fun s hs ↦ (hmax s hs).trans ?_⟩
    rw [max_eq_left hle]

/-- Ratio form of the bang-bang optimality criterion when `0 < P.f s` on `(0, P.sBar]`. -/
theorem bangbang_attained_of_div_le {P : SystemParams} (hA : IsAssumptionOne P)
    (hr0 : P.r 0 = 0) (hf_pos : ∀ s ∈ Ioc 0 P.sBar, 0 < P.f s)
    (hdiv : ∀ s ∈ Ioo 0 P.sBar, P.r s / P.f s ≤ P.r P.sBar / P.f P.sBar) (lam d : ℝ) :
    ∃ s ∈ ({(0 : ℝ), P.sBar} : Set ℝ), IsMaxOn (hjbStage P.r P.f lam d) (Icc 0 P.sBar) s := by
  refine bangbang_attained_of_ratio_le hA hr0 (hf_pos P.sBar ⟨hA.sBar_pos, le_rfl⟩) ?_ lam d
  intro s hs
  have hfs := hf_pos s ⟨hs.1, hs.2.le⟩
  have hfbar := hf_pos P.sBar ⟨hA.sBar_pos, le_rfl⟩
  exact (div_le_div_iff₀ hfs hfbar).mp (hdiv s hs)

/-- Under the strict ratio inequality `P.r s * P.f P.sBar < P.r P.sBar * P.f s` on `(0, P.sBar)`,
every maximizer of `hjbStage P.r P.f lam d` on `[0, P.sBar]` is strictly bang-bang (`0` or
`P.sBar`). -/
theorem isBangBang_of_strict_ratio_lt {P : SystemParams} (hA : IsAssumptionOne P)
    (hr0 : P.r 0 = 0) (hf_pos : 0 < P.f P.sBar)
    (hstrict : ∀ s ∈ Ioo 0 P.sBar, P.r s * P.f P.sBar < P.r P.sBar * P.f s)
    {lam d s : ℝ} (hs : s ∈ Icc 0 P.sBar)
    (hmax : IsMaxOn (hjbStage P.r P.f lam d) (Icc 0 P.sBar) s) :
    IsBangBangRate P.sBar s := by
  by_contra hnot
  have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (fun h ↦ hnot (Or.inl h.symm))
  have hs_lt : s < P.sBar := lt_of_le_of_ne hs.2 (fun h ↦ hnot (Or.inr h))
  have hs_mem : s ∈ Ioo 0 P.sBar := ⟨hs_pos, hs_lt⟩
  have hle0 : hjbStage P.r P.f lam d 0 ≤ hjbStage P.r P.f lam d s := hmax ⟨le_rfl, hA.sBar_nonneg⟩
  have hleBar : hjbStage P.r P.f lam d P.sBar ≤ hjbStage P.r P.f lam d s :=
    hmax ⟨hA.sBar_nonneg, le_rfl⟩
  have hθ0 : 0 ≤ P.f s / P.f P.sBar := div_nonneg (hA.f_nonneg hs) hf_pos.le
  have hθ1 : 0 ≤ 1 - P.f s / P.f P.sBar :=
    sub_nonneg.mpr ((div_le_one hf_pos).mpr (hA.f_le_sBar hs))
  have h0_eq : hjbStage P.r P.f lam d 0 = 0 := by
    simp only [hjbStage_def, hr0, hA.f_zero, mul_zero, zero_mul, sub_zero]
  have hcomb_ge : hjbStage P.r P.f lam d s ≥
      (1 - P.f s / P.f P.sBar) * hjbStage P.r P.f lam d 0 +
        (P.f s / P.f P.sBar) * hjbStage P.r P.f lam d P.sBar := by
    have h1 := mul_le_mul_of_nonneg_left hle0 hθ1
    have h2 := mul_le_mul_of_nonneg_left hleBar hθ0
    linarith
  have hlt : P.r s < (P.f s / P.f P.sBar) * P.r P.sBar := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hf_pos]
    linarith [hstrict s hs_mem]
  have hstrict_comb : hjbStage P.r P.f lam d s <
      (1 - P.f s / P.f P.sBar) * hjbStage P.r P.f lam d 0 +
        (P.f s / P.f P.sBar) * hjbStage P.r P.f lam d P.sBar := by
    rw [h0_eq, mul_zero, zero_add]
    simp only [hjbStage_def]
    calc P.r s - lam * P.f s * d
      _ < (P.f s / P.f P.sBar) * P.r P.sBar - lam * P.f s * d := by linarith
      _ = (P.f s / P.f P.sBar) * (P.r P.sBar - lam * P.f P.sBar * d) := by
          field_simp [hf_pos.ne']
  linarith

/-- Under the strict ratio inequality, `optFeedbackMin` is a bang-bang policy. -/
theorem isBangBangPolicy_optFeedbackMin_of_strict_ratio_lt {P : SystemParams}
    (hA : IsAssumptionOne P) (hr0 : P.r 0 = 0) (hf_pos : 0 < P.f P.sBar)
    (hstrict : ∀ s ∈ Ioo 0 P.sBar, P.r s * P.f P.sBar < P.r P.sBar * P.f s) (lam : ℝ) :
    IsBangBangPolicy P (optFeedbackMin P hA lam) := by
  intro x t
  by_cases hx : x.val < P.xi
  · have hmax := isMaxOn_optRateMin P hA lam hx t
    exact isBangBang_of_strict_ratio_lt hA hr0 hf_pos hstrict
      (optRateMin_mem_Icc P hA lam x.val t) hmax
  · left; rw [optFeedbackMin_def, optRateMin_def, ite_eq_right hx]

/-- Under the strict ratio inequality, `optFeedbackMax` is a bang-bang policy. -/
theorem isBangBangPolicy_optFeedbackMax_of_strict_ratio_lt {P : SystemParams}
    (hA : IsAssumptionOne P) (hr0 : P.r 0 = 0) (hf_pos : 0 < P.f P.sBar)
    (hstrict : ∀ s ∈ Ioo 0 P.sBar, P.r s * P.f P.sBar < P.r P.sBar * P.f s) (lam : ℝ) :
    IsBangBangPolicy P (optFeedbackMax P hA lam) := by
  intro x t
  by_cases hx : x.val < P.xi
  · have hmax := isMaxOn_optRateMax P hA lam hx t
    exact isBangBang_of_strict_ratio_lt hA hr0 hf_pos hstrict
      (optRateMax_mem_Icc P hA lam x.val t) hmax
  · left; rw [optFeedbackMax_def, optRateMax_def, ite_eq_right hx]

/-- Explicit bang-bang selector in `{0, P.sBar}` choosing `P.sBar` whenever
`hjbStage P.r P.f lam d 0 ≤ hjbStage P.r P.f lam d P.sBar` (and `0` otherwise). -/
noncomputable def bangbangSelector (P : SystemParams) (lam d : ℝ) : ℝ :=
  if hjbStage P.r P.f lam d 0 ≤ hjbStage P.r P.f lam d P.sBar then P.sBar else 0

theorem bangbangSelector_def (P : SystemParams) (lam d : ℝ) :
    bangbangSelector P lam d =
      if hjbStage P.r P.f lam d 0 ≤ hjbStage P.r P.f lam d P.sBar then P.sBar else 0 := rfl

/-- `bangbangSelector` always evaluates to `0` or `P.sBar`. -/
theorem bangbangSelector_isBangBangRate (P : SystemParams) (lam d : ℝ) :
    IsBangBangRate P.sBar (bangbangSelector P lam d) := by
  rw [bangbangSelector_def, isBangBangRate_def]
  split_ifs <;> tauto

/-- `bangbangSelector` always lies in `[0, P.sBar]` under `IsAssumptionOne P`. -/
theorem bangbangSelector_mem_Icc {P : SystemParams} (hA : IsAssumptionOne P) (lam d : ℝ) :
    bangbangSelector P lam d ∈ Icc 0 P.sBar := by
  rw [bangbangSelector_def]
  split_ifs
  · exact ⟨hA.sBar_nonneg, le_rfl⟩
  · exact ⟨le_rfl, hA.sBar_nonneg⟩

/-- Whenever the HJB stage objective attains its maximum at `0` or `P.sBar`, `bangbangSelector`
attains that maximum. -/
theorem bangbangSelector_isMaxOn_of_attained (P : SystemParams) {lam d : ℝ}
    (hatt : ∃ s ∈ ({(0 : ℝ), P.sBar} : Set ℝ),
      IsMaxOn (hjbStage P.r P.f lam d) (Icc 0 P.sBar) s) :
    IsMaxOn (hjbStage P.r P.f lam d) (Icc 0 P.sBar) (bangbangSelector P lam d) := by
  obtain ⟨s₀, hs₀, hmax⟩ := hatt
  rw [bangbangSelector_def]
  split_ifs with hle
  · rcases hs₀ with rfl | rfl
    · intro s hs
      exact (hmax hs).trans hle
    · exact hmax
  · have hlt : hjbStage P.r P.f lam d P.sBar < hjbStage P.r P.f lam d 0 := not_le.mp hle
    rcases hs₀ with rfl | rfl
    · exact hmax
    · intro s hs
      exact (hmax hs).trans hlt.le

/-- `bangbangSelector` maximizes `hjbStage` under the cross-multiplied ratio condition. -/
theorem bangbangSelector_isMaxOn {P : SystemParams} (hA : IsAssumptionOne P) (hr0 : P.r 0 = 0)
    (hf_pos : 0 < P.f P.sBar)
    (hratio : ∀ s ∈ Ioo 0 P.sBar, P.r s * P.f P.sBar ≤ P.r P.sBar * P.f s)
    (lam d : ℝ) :
    IsMaxOn (hjbStage P.r P.f lam d) (Icc 0 P.sBar) (bangbangSelector P lam d) :=
  bangbangSelector_isMaxOn_of_attained P (bangbang_attained_of_ratio_le hA hr0 hf_pos hratio lam d)

/-- Canonical bang-bang Markov feedback policy induced by `bangbangSelector`. -/
noncomputable def bangbangFeedbackPolicy (P : SystemParams) (hA : IsAssumptionOne P)
    (lam : ℝ) : FeedbackPolicy P.xi :=
  fun x t ↦ if x.val < P.xi then bangbangSelector P lam (hjbDelta P hA lam x.val t) else 0

theorem bangbangFeedbackPolicy_def (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    (x : Fin (P.xi + 1)) (t : ℝ) :
    bangbangFeedbackPolicy P hA lam x t =
      if x.val < P.xi then bangbangSelector P lam (hjbDelta P hA lam x.val t) else 0 := rfl

/-- Every control action of `bangbangFeedbackPolicy` is bang-bang (`0` or `P.sBar`). -/
theorem isBangBangPolicy_bangbangFeedbackPolicy (P : SystemParams) (hA : IsAssumptionOne P)
    (lam : ℝ) :
    IsBangBangPolicy P (bangbangFeedbackPolicy P hA lam) := by
  intro x t
  rw [bangbangFeedbackPolicy_def]
  split_ifs
  · exact bangbangSelector_isBangBangRate P lam _
  · exact Or.inl rfl

/-- Measurability, box bounds, and shutdown admissibility of `bangbangFeedbackPolicy`. -/
theorem isAdmissibleFeedback_bangbangFeedbackPolicy {P : SystemParams} (hA : IsAssumptionOne P)
    (lam : ℝ) :
    IsAdmissibleFeedback P (bangbangFeedbackPolicy P hA lam) := by
  refine ⟨fun x ↦ ?_, fun x t ↦ ?_, fun t ↦ ?_⟩
  · rw [show bangbangFeedbackPolicy P hA lam x = fun t ↦
        if x.val < P.xi then
          if hjbStage P.r P.f lam (hjbDelta P hA lam x.val t) 0 ≤
              hjbStage P.r P.f lam (hjbDelta P hA lam x.val t) P.sBar then P.sBar else 0
        else 0 from
      funext fun t ↦ by rw [bangbangFeedbackPolicy_def, bangbangSelector_def]]
    by_cases hx : x.val < P.xi
    · simp_rw [ite_eq_left hx]
      have hmeas : Measurable (fun t ↦ hjbStage P.r P.f lam (hjbDelta P hA lam x.val t) 0) := by
        simp only [hjbStage_def]
        exact (measurable_const.sub ((measurable_const.mul
          (continuous_hjbDelta P hA lam x.val).measurable)))
      have hmeasBar : Measurable
          (fun t ↦ hjbStage P.r P.f lam (hjbDelta P hA lam x.val t) P.sBar) := by
        simp only [hjbStage_def]
        exact (measurable_const.sub ((measurable_const.mul
          (continuous_hjbDelta P hA lam x.val).measurable)))
      exact Measurable.ite (measurableSet_le hmeas hmeasBar) measurable_const measurable_const
    · simp_rw [ite_eq_right hx]
      exact measurable_const
  · rw [bangbangFeedbackPolicy_def]
    split_ifs
    · exact bangbangSelector_mem_Icc hA _ _
    · exact ⟨le_rfl, hA.sBar_nonneg⟩
  · simp [bangbangFeedbackPolicy_def]

/-- Whenever every HJB stage objective attains its maximum at `0` or `P.sBar` and `P.r 0 = 0`,
`bangbangFeedbackPolicy` achieves the exact HJB optimal value `hjbValue`. -/
theorem feedbackProfit_bangbangFeedbackPolicy_of_attained {P : SystemParams}
    (hA : IsAssumptionOne P) (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam)
    (hatt : ∀ d : ℝ, ∃ s ∈ ({(0 : ℝ), P.sBar} : Set ℝ),
      IsMaxOn (hjbStage P.r P.f lam d) (Icc 0 P.sBar) s)
    (x₀ : Fin (P.xi + 1)) {T : ℝ} (hT : 0 ≤ T) :
    feedbackProfit P lam (bangbangFeedbackPolicy P hA lam) x₀ T = hjbValue P hA lam x₀.val T := by
  refine feedbackProfit_eq_hjbValue_of_isMaxOn hA hr0 hlam
    (isAdmissibleFeedback_bangbangFeedbackPolicy hA lam) ?_ x₀ hT
  intro y hy t
  rw [bangbangFeedbackPolicy_def, ite_eq_left hy]
  have hmax := bangbangSelector_isMaxOn_of_attained P (hatt (hjbDelta P hA lam y.val t))
  obtain ⟨s₀, hs₀, _, heq⟩ := exists_isMaxOn_hjbStage hA.sBar_nonneg hA.continuousOn_r
    hA.continuousOn_f lam (hjbDelta P hA lam y.val t)
  rw [heq]
  exact le_antisymm (hjbStage_le_hjbHam hA.continuousOn_r hA.continuousOn_f _ _
    (bangbangSelector_mem_Icc hA _ _) |> fun h ↦ by rw [← heq]; exact h) (hmax hs₀)

/-- `bangbangFeedbackPolicy` achieves the exact HJB optimal value `hjbValue` whenever the
cross-multiplied ratio condition holds. -/
theorem feedbackProfit_bangbangFeedbackPolicy {P : SystemParams} (hA : IsAssumptionOne P)
    (hr0 : P.r 0 = 0) (hf_pos : 0 < P.f P.sBar)
    (hratio : ∀ s ∈ Ioo 0 P.sBar, P.r s * P.f P.sBar ≤ P.r P.sBar * P.f s)
    {lam : ℝ} (hlam : 0 ≤ lam) (x₀ : Fin (P.xi + 1)) {T : ℝ} (hT : 0 ≤ T) :
    feedbackProfit P lam (bangbangFeedbackPolicy P hA lam) x₀ T = hjbValue P hA lam x₀.val T :=
  feedbackProfit_bangbangFeedbackPolicy_of_attained hA hr0 hlam
    (bangbang_attained_of_ratio_le hA hr0 hf_pos hratio lam) x₀ hT

/-- Equality `r = f` on `[0, P.sBar]` implies bang-bang attainment at `{0, P.sBar}` under
`IsAssumptionOne P`. -/
theorem bangbang_of_eq {P : SystemParams} (hA : IsAssumptionOne P)
    (heq : ∀ s ∈ Icc 0 P.sBar, P.r s = P.f s) (lam d : ℝ) :
    ∃ s ∈ ({(0 : ℝ), P.sBar} : Set ℝ), IsMaxOn (hjbStage P.r P.f lam d) (Icc 0 P.sBar) s := by
  rcases (hA.f_nonneg ⟨hA.sBar_nonneg, le_rfl⟩).eq_or_lt with hf0 | hf_pos
  · refine ⟨0, Or.inl rfl, fun s hs ↦ ?_⟩
    have hfs : P.f s = 0 := le_antisymm (hf0 ▸ hA.f_le_sBar hs) (hA.f_nonneg hs)
    have hrs : P.r s = 0 := (heq s hs).trans hfs
    change hjbStage P.r P.f lam d s ≤ hjbStage P.r P.f lam d 0
    simp only [hjbStage_def, hrs, hfs, heq 0 ⟨le_rfl, hA.sBar_nonneg⟩, hA.f_zero, mul_zero,
      zero_mul, sub_zero, le_rfl]
  · have hr0 : P.r 0 = 0 := by rw [heq 0 ⟨le_rfl, hA.sBar_nonneg⟩, hA.f_zero]
    refine bangbang_attained_of_ratio_le hA hr0 hf_pos (fun s hs ↦ ?_) lam d
    rw [heq s ⟨hs.1.le, hs.2.le⟩, heq P.sBar ⟨hA.sBar_nonneg, le_rfl⟩, mul_comm]

/-- Power-law functions `r s = a * s ^ α` and `f s = b * s ^ β` with `α ≥ β` yield bang-bang
attainment at `{0, P.sBar}` under `IsAssumptionOne P`. -/
theorem bangbang_of_rpow {P : SystemParams} (hA : IsAssumptionOne P)
    {a b α β : ℝ} (hαβ : β ≤ α)
    (hr : ∀ s ∈ Icc 0 P.sBar, P.r s = a * s ^ α)
    (hf : ∀ s ∈ Icc 0 P.sBar, P.f s = b * s ^ β) (lam d : ℝ) :
    ∃ s ∈ ({(0 : ℝ), P.sBar} : Set ℝ), IsMaxOn (hjbStage P.r P.f lam d) (Icc 0 P.sBar) s := by
  have hzero_f : (∀ s ∈ Icc 0 P.sBar, P.f s = 0) →
      ∃ s ∈ ({(0 : ℝ), P.sBar} : Set ℝ), IsMaxOn (hjbStage P.r P.f lam d) (Icc 0 P.sBar) s := by
    intro hf0
    refine ⟨P.sBar, Or.inr rfl, fun s hs ↦ ?_⟩
    change hjbStage P.r P.f lam d s ≤ hjbStage P.r P.f lam d P.sBar
    simp only [hjbStage_def, hf0 s hs, hf0 P.sBar ⟨hA.sBar_nonneg, le_rfl⟩, mul_zero, zero_mul,
      sub_zero]
    exact hA.monotoneOn_r hs ⟨hA.sBar_nonneg, le_rfl⟩ hs.2
  rcases lt_trichotomy β 0 with hβ_neg | rfl | hβ_pos
  · refine hzero_f fun s hs ↦ ?_
    have hs1 : P.sBar / 2 ∈ Icc 0 P.sBar :=
      ⟨by linarith [hA.sBar_pos], by linarith [hA.sBar_pos]⟩
    have hs2 : P.sBar ∈ Icc 0 P.sBar := ⟨hA.sBar_nonneg, le_rfl⟩
    have hpow2 : 0 < P.sBar ^ β := Real.rpow_pos_of_pos hA.sBar_pos β
    have hb_nn : 0 ≤ b := by
      have hfn := hA.f_nonneg hs2
      rw [hf P.sBar hs2] at hfn
      by_contra! h
      nlinarith
    have hb_np : b ≤ 0 := by
      have hmono := hA.monotoneOn_f hs1 hs2 (by linarith [hA.sBar_pos])
      rw [hf (P.sBar / 2) hs1, hf P.sBar hs2] at hmono
      have hlt : P.sBar ^ β < (P.sBar / 2) ^ β :=
        Real.rpow_lt_rpow_of_neg (by linarith [hA.sBar_pos]) (by linarith [hA.sBar_pos]) hβ_neg
      by_contra! h
      nlinarith
    have hb0 : b = 0 := le_antisymm hb_np hb_nn
    rw [hf s hs, hb0, zero_mul]
  · refine hzero_f fun s hs ↦ ?_
    have hb0 : b = 0 := by
      have h0 := hf 0 ⟨le_rfl, hA.sBar_nonneg⟩
      rw [hA.f_zero, Real.rpow_zero, mul_one] at h0
      exact h0.symm
    rw [hf s hs, hb0, zero_mul]
  · have hpow_b : 0 < P.sBar ^ β := Real.rpow_pos_of_pos hA.sBar_pos β
    have hb_nn : 0 ≤ b := by
      have hfn := hA.f_nonneg ⟨hA.sBar_nonneg, le_rfl⟩
      rw [hf P.sBar ⟨hA.sBar_nonneg, le_rfl⟩] at hfn
      by_contra! h
      nlinarith
    rcases hb_nn.eq_or_lt with rfl | hb_pos
    · exact hzero_f fun s hs ↦ by rw [hf s hs, zero_mul]
    · have hα_pos : 0 < α := hβ_pos.trans_le hαβ
      have hr0 : P.r 0 = 0 := by
        rw [hr 0 ⟨le_rfl, hA.sBar_nonneg⟩, Real.zero_rpow hα_pos.ne', mul_zero]
      have ha : 0 ≤ a := by
        have hrm := hA.monotoneOn_r ⟨le_rfl, hA.sBar_nonneg⟩
          ⟨hA.sBar_nonneg, le_rfl⟩ hA.sBar_nonneg
        rw [hr0, hr P.sBar ⟨hA.sBar_nonneg, le_rfl⟩] at hrm
        have hpow_a : 0 < P.sBar ^ α := Real.rpow_pos_of_pos hA.sBar_pos α
        by_contra! h
        nlinarith
      have hf_pos : 0 < P.f P.sBar := by
        rw [hf P.sBar ⟨hA.sBar_nonneg, le_rfl⟩]
        exact mul_pos hb_pos hpow_b
      refine bangbang_attained_of_ratio_le hA hr0 hf_pos (fun s hs ↦ ?_) lam d
      rw [hr s ⟨hs.1.le, hs.2.le⟩, hr P.sBar ⟨hA.sBar_nonneg, le_rfl⟩,
        hf s ⟨hs.1.le, hs.2.le⟩, hf P.sBar ⟨hA.sBar_nonneg, le_rfl⟩]
      have hs_pow_eq : s ^ α = s ^ (α - β) * s ^ β := by
        rw [← Real.rpow_add hs.1, sub_add_cancel]
      have hsBar_pow_eq : P.sBar ^ α = P.sBar ^ (α - β) * P.sBar ^ β := by
        rw [← Real.rpow_add hA.sBar_pos, sub_add_cancel]
      rw [hs_pow_eq, hsBar_pow_eq]
      have hpow_le : s ^ (α - β) ≤ P.sBar ^ (α - β) :=
        Real.rpow_le_rpow hs.1.le hs.2.le (sub_nonneg.mpr hαβ)
      have hnonneg : 0 ≤ a * b * (s ^ β * P.sBar ^ β) :=
        mul_nonneg (mul_nonneg ha hb_pos.le)
          (mul_nonneg (Real.rpow_pos_of_pos hs.1 β).le (Real.rpow_pos_of_pos hA.sBar_pos β).le)
      calc a * (s ^ (α - β) * s ^ β) * (b * P.sBar ^ β)
        _ = s ^ (α - β) * (a * b * (s ^ β * P.sBar ^ β)) := by ring
        _ ≤ P.sBar ^ (α - β) * (a * b * (s ^ β * P.sBar ^ β)) :=
            mul_le_mul_of_nonneg_right hpow_le hnonneg
        _ = a * (P.sBar ^ (α - β) * P.sBar ^ β) * (b * s ^ β) := by ring

/-- When `r` is convex and `f` is concave on `[0, P.sBar]`, the stage objective attains its maximum
at `0` or `P.sBar` under `IsAssumptionOne P`. -/
theorem bangbang_of_convex_concave {P : SystemParams} (hA : IsAssumptionOne P)
    (hr_conv : ConvexOn ℝ (Icc 0 P.sBar) P.r)
    (hf_conc : ConcaveOn ℝ (Icc 0 P.sBar) P.f) (lam d : ℝ) :
    ∃ s ∈ ({(0 : ℝ), P.sBar} : Set ℝ), IsMaxOn (hjbStage P.r P.f lam d) (Icc 0 P.sBar) s := by
  rcases le_or_gt 0 (lam * d) with hld_nn | hld_neg
  · have hmax : ∀ s ∈ Icc 0 P.sBar,
        hjbStage P.r P.f lam d s ≤
          max (hjbStage P.r P.f lam d 0) (hjbStage P.r P.f lam d P.sBar) := by
      intro s hs
      let θ : ℝ := s / P.sBar
      have hθ0 : 0 ≤ θ := div_nonneg hs.1 hA.sBar_nonneg
      have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hA.sBar_pos).mpr hs.2)
      have hθ_sum : (1 - θ) + θ = 1 := by ring
      have hs_comb : (1 - θ) • (0 : ℝ) + θ • P.sBar = s := by
        simp only [smul_eq_mul, mul_zero, zero_add, θ]
        field_simp [hA.sBar_pos.ne']
      have hr_ineq := hr_conv.2 ⟨le_rfl, hA.sBar_nonneg⟩ ⟨hA.sBar_nonneg, le_rfl⟩ hθ1 hθ0 hθ_sum
      have hf_ineq := hf_conc.2 ⟨le_rfl, hA.sBar_nonneg⟩ ⟨hA.sBar_nonneg, le_rfl⟩ hθ1 hθ0 hθ_sum
      rw [hs_comb, smul_eq_mul, smul_eq_mul] at hr_ineq hf_ineq
      have hcomb : hjbStage P.r P.f lam d s ≤
          (1 - θ) * hjbStage P.r P.f lam d 0 + θ * hjbStage P.r P.f lam d P.sBar := by
        have hmul : (lam * d) * ((1 - θ) * P.f 0 + θ * P.f P.sBar) ≤ (lam * d) * P.f s :=
          mul_le_mul_of_nonneg_left hf_ineq hld_nn
        simp only [hjbStage_def]
        nlinarith
      have hle_max := le_trans hcomb (add_le_add
        (mul_le_mul_of_nonneg_left
          (le_max_left (hjbStage P.r P.f lam d 0) (hjbStage P.r P.f lam d P.sBar)) hθ1)
        (mul_le_mul_of_nonneg_left
          (le_max_right (hjbStage P.r P.f lam d 0) (hjbStage P.r P.f lam d P.sBar)) hθ0))
      simpa only [← add_mul, sub_add_cancel, one_mul] using hle_max
    rcases le_total (hjbStage P.r P.f lam d 0) (hjbStage P.r P.f lam d P.sBar) with hle | hle
    · refine ⟨P.sBar, Or.inr rfl, fun s hs ↦ (hmax s hs).trans ?_⟩
      rw [max_eq_right hle]
    · refine ⟨0, Or.inl rfl, fun s hs ↦ (hmax s hs).trans ?_⟩
      rw [max_eq_left hle]
  · refine ⟨P.sBar, Or.inr rfl, fun s hs ↦ ?_⟩
    have hr_le : P.r s ≤ P.r P.sBar := hA.monotoneOn_r hs ⟨hA.sBar_nonneg, le_rfl⟩ hs.2
    have hf_le : P.f s ≤ P.f P.sBar := hA.f_le_sBar hs
    have hmul : (-(lam * d)) * P.f s ≤ (-(lam * d)) * P.f P.sBar :=
      mul_le_mul_of_nonneg_left hf_le (by linarith)
    change hjbStage P.r P.f lam d s ≤ hjbStage P.r P.f lam d P.sBar
    simp only [hjbStage_def]
    linarith

/-- Switching threshold `switchCurve P hA lam t` (`\delta^{(\lambda, t)}`): the smallest
deterioration level `x ≤ P.xi` at which the optimal production rate `optRateMax` is no longer at
full capacity (or equivalently, for a bang-bang policy, is switched off to `0`). -/
noncomputable def switchCurve (P : SystemParams) (hA : IsAssumptionOne P) (lam t : ℝ) : ℕ :=
  sInf {x : ℕ | x ≤ P.xi ∧ optRateMax P hA lam x t = 0}

theorem switchCurve_def (P : SystemParams) (hA : IsAssumptionOne P) (lam t : ℝ) :
    switchCurve P hA lam t = sInf {x : ℕ | x ≤ P.xi ∧ optRateMax P hA lam x t = 0} := rfl

/-- Upper bound `switchCurve P hA lam t ≤ P.xi`. -/
theorem switchCurve_le_xi (P : SystemParams) (hA : IsAssumptionOne P) (lam t : ℝ) :
    switchCurve P hA lam t ≤ P.xi :=
  Nat.sInf_le ⟨le_rfl, by simp [optRateMax_def]⟩

/-- For `x ≥ switchCurve P hA lam t`, `optRateMax P hA lam x t = 0` under `P.r 0 = 0`, `0 ≤ lam`,
`0 ≤ t`, and `IsCostAssumptions P`. -/
theorem optRateMax_eq_zero_of_switchCurve_le {P : SystemParams} (hA : IsAssumptionOne P)
    (hC : IsCostAssumptions P) (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t)
    {x : ℕ} (hx : switchCurve P hA lam t ≤ x) :
    optRateMax P hA lam x t = 0 := by
  have hmem : switchCurve P hA lam t ∈ {y : ℕ | y ≤ P.xi ∧ optRateMax P hA lam y t = 0} :=
    Nat.sInf_mem ⟨P.xi, le_rfl, by simp [optRateMax_def]⟩
  have hanti := optRateMax_antitone_x hA hC hr0 hlam ht hx
  have hnn : 0 ≤ optRateMax P hA lam x t := (optRateMax_mem_Icc P hA lam x t).1
  linarith [hmem.2]

/-- Below the switching curve (`x < switchCurve P hA lam t`), `optRateMax` is nonzero. -/
theorem optRateMax_ne_zero_of_lt_switchCurve (P : SystemParams) (hA : IsAssumptionOne P)
    (lam t : ℝ) {x : ℕ} (hx : x < switchCurve P hA lam t) :
    optRateMax P hA lam x t ≠ 0 := by
  intro heq
  have hx_le : x ≤ P.xi := hx.le.trans (switchCurve_le_xi P hA lam t)
  exact hx.not_ge (Nat.sInf_le ⟨hx_le, heq⟩)

private lemma nonpos_from_of_hasDerivAt_nonpos_on_pos {u du : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_deriv : ∀ t, HasDerivAt u (du t) t)
    {t₁ : ℝ} (hu0 : u t₁ ≤ 0) (hderiv : ∀ s > t₁, 0 < u s → du s ≤ 0)
    {t₂ : ℝ} (ht : t₁ ≤ t₂) :
    u t₂ ≤ 0 := by
  by_contra! hpos
  let Z : Set ℝ := {s ∈ Icc t₁ t₂ | u s ≤ 0}
  have hZ_ne : Z.Nonempty := ⟨t₁, ⟨le_rfl, ht⟩, hu0⟩
  have hZ_cl : IsClosed Z :=
    hu_cont.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hZ_bdd : BddAbove Z := ⟨t₂, fun _ h ↦ h.1.2⟩
  let s₀ : ℝ := sSup Z
  have hs₀_mem : s₀ ∈ Z := hZ_cl.csSup_mem hZ_ne hZ_bdd
  have hs₀_lt : s₀ < t₂ := by
    rcases hs₀_mem.1.2.eq_or_lt with heq | hlt
    · have : u t₂ ≤ 0 := heq ▸ hs₀_mem.2
      linarith
    · exact hlt
  have hs₀_u : u s₀ ≤ 0 := hs₀_mem.2
  have hu_pos_gt : ∀ w ∈ Ioc s₀ t₂, 0 < u w := by
    intro w hw
    by_contra! hwle
    have hwZ : w ∈ Z := ⟨⟨hs₀_mem.1.1.trans hw.1.le, hw.2⟩, hwle⟩
    exact (le_csSup hZ_bdd hwZ).not_gt hw.1
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope u du hs₀_lt
    (hu_cont.continuousOn.mono (Icc_subset_Icc hs₀_mem.1.1 le_rfl))
    (fun w _ ↦ hu_deriv w)
  have hc_gt : t₁ < c := hs₀_mem.1.1.trans_lt hc_mem.1
  have huc_pos : 0 < u c := hu_pos_gt c ⟨hc_mem.1, hc_mem.2.le⟩
  have hdc_le : du c ≤ 0 := hderiv c hc_gt huc_pos
  have hslope_pos : 0 < (u t₂ - u s₀) / (t₂ - s₀) :=
    div_pos (by linarith) (sub_pos.mpr hs₀_lt)
  linarith

private lemma optRateMax_eq_zero_of_le {P : SystemParams} (hA : IsAssumptionOne P)
    {lam : ℝ} (hlam : 0 ≤ lam) {x : ℕ} (hx : x < P.xi) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hzero : optRateMax P hA lam x t₂ = 0) :
    optRateMax P hA lam x t₁ = 0 := by
  let H : ℝ → ℝ := hjbHam P.r P.f P.sBar lam
  let d : ℝ → ℝ := fun t ↦ hjbDelta P hA lam x t
  have hH_anti : Antitone H :=
    antitone_hjbHam hA.sBar_nonneg hA.continuousOn_r hA.continuousOn_f
      (fun r hr ↦ hA.f_nonneg hr) hlam
  obtain ⟨K, hK⟩ := lipschitzWith_hjbHam hA.sBar_nonneg hA.continuousOn_r hA.continuousOn_f lam
  have hH_ge : ∀ v : ℝ, P.r 0 ≤ H v := fun v ↦
    r_zero_le_hjbHam hA.sBar_nonneg hA.continuousOn_r hA.continuousOn_f hA.f_zero lam v
  have hH_t2 : H (d t₂) = P.r 0 := by
    have hmax2 : IsMaxOn (hjbStage P.r P.f lam (d t₂)) (Icc 0 P.sBar) 0 := by
      simpa only [d, ← hzero] using isMaxOn_optRateMax P hA lam hx t₂
    obtain ⟨s₀, hs₀, _, heq⟩ := exists_isMaxOn_hjbStage hA.sBar_nonneg hA.continuousOn_r
      hA.continuousOn_f lam (d t₂)
    refine le_antisymm ?_ (hH_ge (d t₂))
    rw [show H (d t₂) = hjbHam P.r P.f P.sBar lam (d t₂) from rfl, heq]
    have hle := hmax2 hs₀
    simp only [hjbStage_def, hA.f_zero, mul_zero, zero_mul, sub_zero] at hle
    exact hle
  have htail_ge : ∀ s : ℝ, P.r 0 ≤
      (if x + 1 < P.xi then H (hjbDelta P hA lam (x + 1) s) else 0) := fun s ↦ by
    split_ifs
    · exact hH_ge _
    · exact hA.r_zero_nonpos
  rcases (hH_ge (d t₁)).lt_or_eq with hH_t1_pos | hH_t1_eq
  · exfalso
    let Z : Set ℝ := {v : ℝ | d t₁ ≤ v ∧ H v = P.r 0}
    have hZ_ne : Z.Nonempty := by
      rcases le_or_gt (d t₁) (d t₂) with hle | hlt
      · exact ⟨d t₂, hle, hH_t2⟩
      · exact absurd (hH_anti hlt.le) (by linarith)
    have hZ_cl : IsClosed Z :=
      isClosed_Ici.inter (isClosed_singleton.preimage hK.continuous)
    have hZ_bdd : BddBelow Z := ⟨d t₁, fun _ h ↦ h.1⟩
    let dStar : ℝ := sInf Z
    have hdStar_mem : dStar ∈ Z := hZ_cl.csInf_mem hZ_ne hZ_bdd
    have hd1_lt : d t₁ < dStar :=
      lt_of_le_of_ne hdStar_mem.1 (fun h ↦ by linarith [h ▸ hdStar_mem.2])
    have hd2_lt : d t₂ < dStar := by
      by_contra! hd2_ge
      let w : ℝ → ℝ := fun s ↦ dStar - d s
      let S : Set ℝ := {s ∈ Icc t₁ t₂ | w s ≤ 0}
      have hS_ne : S.Nonempty := ⟨t₂, ⟨ht, le_rfl⟩, sub_nonpos.mpr hd2_ge⟩
      have hw_cont : Continuous w := continuous_const.sub (continuous_hjbDelta P hA lam x)
      have hS_cl : IsClosed S :=
        hw_cont.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hS_bdd : BddBelow S := ⟨t₁, fun _ h ↦ h.1.1⟩
      let s₀ : ℝ := sInf S
      have hs₀_mem : s₀ ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
      have hs₀_gt : t₁ < s₀ := by
        refine lt_of_le_of_ne hs₀_mem.1.1 (fun h ↦ ?_)
        have hw1 : w t₁ ≤ 0 := h ▸ hs₀_mem.2
        dsimp only [w] at hw1
        linarith
      have hw_pos : ∀ s ∈ Ico t₁ s₀, 0 < w s := fun s hs ↦ by
        by_contra! hle
        exact (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hs₀_mem.1.2⟩, hle⟩).not_gt hs.2
      have hw_s0 : w s₀ = 0 := by
        refine le_antisymm hs₀_mem.2 ?_
        have htend := hw_cont.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[Iio s₀] s₀ ≤ 𝓝 s₀)
        have hev : ∀ᶠ s in 𝓝[Iio s₀] s₀, 0 ≤ w s := by
          filter_upwards [Ioo_mem_nhdsLT hs₀_gt] with s hs
          exact (hw_pos s ⟨hs.1.le, hs.2⟩).le
        exact ge_of_tendsto htend hev
      let ψ : ℝ → ℝ := fun s ↦ Real.exp ((K : ℝ) * s) * w s
      have hψ_mono : MonotoneOn ψ (Icc t₁ s₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t₁ s₀)
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hw_cont).continuousOn
          (fun s _ ↦ (((Real.hasDerivAt_exp ((K : ℝ) * s)).comp s
            ((hasDerivAt_id' s).const_mul (K : ℝ))).mul
            ((hasDerivAt_hjbDelta P hA lam x s).const_sub
              dStar)).differentiableAt.differentiableWithinAt)
          fun s hs ↦ ?_
        rw [interior_Icc] at hs
        have hderiv_d := hasDerivAt_hjbDelta P hA lam x s
        rw [ite_eq_left hx] at hderiv_d
        have hderiv_ψ : HasDerivAt ψ (Real.exp ((K : ℝ) * s) *
            ((K : ℝ) * w s - (H (d s) -
              (if x + 1 < P.xi then H (hjbDelta P hA lam (x + 1) s) else 0)))) s := by
          have h1 := (Real.hasDerivAt_exp ((K : ℝ) * s)).comp s
            ((hasDerivAt_id' s).const_mul (K : ℝ))
          have h2 := hderiv_d.const_sub dStar
          refine (h1.mul h2).congr_deriv ?_
          dsimp only [Function.comp_apply, w, H, d]; ring
        rw [hderiv_ψ.deriv]
        have hws_nn : 0 ≤ w s := (hw_pos s ⟨hs.1.le, hs.2⟩).le
        have hlip : H (d s) - P.r 0 ≤ (K : ℝ) * w s := by
          have hdist := hK.dist_le_mul (d s) dStar
          change dist (H (d s)) (H dStar) ≤ (K : ℝ) * dist (d s) dStar at hdist
          rw [hdStar_mem.2, Real.dist_eq, Real.dist_eq, abs_sub_comm (d s) dStar,
            abs_of_nonneg hws_nn] at hdist
          exact (le_abs_self _).trans hdist
        have hbracket : 0 ≤ (K : ℝ) * w s -
            (H (d s) - (if x + 1 < P.xi then H (hjbDelta P hA lam (x + 1) s) else 0)) := by
          linarith [htail_ge s]
        exact mul_nonneg (Real.exp_pos _).le hbracket
      have hψ_le := hψ_mono ⟨le_rfl, hs₀_gt.le⟩ ⟨hs₀_gt.le, le_rfl⟩ hs₀_gt.le
      dsimp only [ψ] at hψ_le
      rw [hw_s0, mul_zero] at hψ_le
      have hψ_pos : 0 < Real.exp ((K : ℝ) * t₁) * w t₁ :=
        mul_pos (Real.exp_pos _) (by dsimp only [w]; linarith)
      linarith
    rcases lt_or_ge (d t₂) (d t₁) with hlt | hle
    · exact absurd (hH_anti hlt.le) (by linarith)
    · exact hd2_lt.not_ge (csInf_le hZ_bdd ⟨hle, hH_t2⟩)
  · let u : ℝ → ℝ := fun s ↦ d s - d t₁
    let du : ℝ → ℝ := fun s ↦
      H (d s) - (if x + 1 < P.xi then H (hjbDelta P hA lam (x + 1) s) else 0)
    have hu_cont : Continuous u := (continuous_hjbDelta P hA lam x).sub continuous_const
    have hu_deriv : ∀ s, HasDerivAt u (du s) s := fun s ↦ by
      have hd := hasDerivAt_hjbDelta P hA lam x s
      rw [ite_eq_left hx] at hd
      exact hd.sub_const _
    have hderiv_np : ∀ s > t₁, 0 < u s → du s ≤ 0 := fun s _ hs ↦ by
      have hds_gt : d t₁ < d s := by dsimp only [u] at hs; linarith
      have hHs : H (d s) = P.r 0 :=
        le_antisymm ((hH_anti hds_gt.le).trans hH_t1_eq.symm.le) (hH_ge _)
      dsimp only [du]
      linarith [htail_ge s]
    have hd2_le : d t₂ ≤ d t₁ := by
      have h := nonpos_from_of_hasDerivAt_nonpos_on_pos hu_cont hu_deriv (by simp [u]) hderiv_np ht
      dsimp only [u] at h
      linarith
    have hanti_sel := antitone_optRateSelectorMax_one hA.sBar_nonneg hA.continuousOn_r
      hA.continuousOn_f hA.monotoneOn_f
    have hopt_le : optRateMax P hA lam x t₁ ≤ optRateMax P hA lam x t₂ := by
      rw [optRateMax_def, ite_eq_left hx, optRateMax_def, ite_eq_left hx,
        optRateSelectorMax_eq_one P.r P.f P.sBar lam (hjbDelta P hA lam x t₁),
        optRateSelectorMax_eq_one P.r P.f P.sBar lam (hjbDelta P hA lam x t₂)]
      exact hanti_sel (mul_le_mul_of_nonneg_left hd2_le hlam)
    have hnn := (optRateMax_mem_Icc P hA lam x t₁).1
    linarith

/-- Time monotonicity of the switching threshold: under `IsAssumptionOne P` and `0 ≤ lam`,
`switchCurve P hA lam t` is non-decreasing (monotone) in remaining time `t`. -/
theorem switchCurve_monotone_t {P : SystemParams} (hA : IsAssumptionOne P)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Monotone (switchCurve P hA lam) := by
  intro t₁ t₂ ht
  change switchCurve P hA lam t₁ ≤ switchCurve P hA lam t₂
  let x₂ := switchCurve P hA lam t₂
  have hmem₂ : x₂ ∈ {x : ℕ | x ≤ P.xi ∧ optRateMax P hA lam x t₂ = 0} :=
    Nat.sInf_mem ⟨P.xi, le_rfl, by simp [optRateMax_def]⟩
  refine Nat.sInf_le ⟨hmem₂.1, ?_⟩
  by_cases hx₂ : x₂ < P.xi
  · exact optRateMax_eq_zero_of_le hA hlam hx₂ ht hmem₂.2
  · have hx_ge : P.xi ≤ x₂ := by omega
    rw [optRateMax_def, ite_eq_right (not_lt.mpr hx_ge)]

/-- Under `IsCostAssumptions P`, `P.r 0 = 0`, and `0 ≤ lam`, `switchCurve P hA lam` is antitone
in remaining time `t ≥ 0` (so `switchCurve` is constant on `[0, ∞)` by
`switchCurve_eq_zero`). -/
theorem switchCurve_antitone_t {P : SystemParams} (hA : IsAssumptionOne P)
    (hC : IsCostAssumptions P) (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam) :
    AntitoneOn (switchCurve P hA lam) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht
  change switchCurve P hA lam t₂ ≤ switchCurve P hA lam t₁
  refine Nat.sInf_le ⟨switchCurve_le_xi P hA lam t₁, ?_⟩
  have h1 : optRateMax P hA lam (switchCurve P hA lam t₁) t₁ = 0 :=
    optRateMax_eq_zero_of_switchCurve_le hA hC hr0 hlam ht₁ le_rfl
  have hanti := optRateMax_antitoneOn_t hA hC hr0 hlam (switchCurve P hA lam t₁) ht₁ ht₂ ht
  have hnn : 0 ≤ optRateMax P hA lam (switchCurve P hA lam t₁) t₂ :=
    (optRateMax_mem_Icc P hA lam _ t₂).1
  linarith

/-- Time invariance of `switchCurve` on `[0, ∞)` when `P.r 0 = 0`: combining
`switchCurve_monotone_t` and `switchCurve_antitone_t`, `switchCurve P hA lam t` equals
`switchCurve P hA lam 0` for every `t ≥ 0`. -/
theorem switchCurve_eq_zero {P : SystemParams} (hA : IsAssumptionOne P)
    (hC : IsCostAssumptions P) (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam)
    {t : ℝ} (ht : 0 ≤ t) :
    switchCurve P hA lam t = switchCurve P hA lam 0 :=
  le_antisymm (switchCurve_antitone_t hA hC hr0 hlam (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht)
    (switchCurve_monotone_t hA hlam ht)

/-- Base-rate monotonicity of the switching threshold: under `P.r 0 = 0` and `0 ≤ t`,
`switchCurve P hA lam t` is non-increasing (antitone) in the base rate `lam ≥ 0`. -/
theorem switchCurve_antitone_lam {P : SystemParams} (hA : IsAssumptionOne P)
    (hC : IsCostAssumptions P) (hr0 : P.r 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    AntitoneOn (fun lam ↦ switchCurve P hA lam t) (Ici 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlam
  change switchCurve P hA lam₂ t ≤ switchCurve P hA lam₁ t
  refine Nat.sInf_le ⟨switchCurve_le_xi P hA lam₁ t, ?_⟩
  have h1 : optRateMax P hA lam₁ (switchCurve P hA lam₁ t) t = 0 :=
    optRateMax_eq_zero_of_switchCurve_le hA hC hr0 hlam₁ ht le_rfl
  have hanti := optRateMax_antitoneOn_lam hA hC hr0 (switchCurve P hA lam₁ t) ht hlam₁ hlam₂ hlam
  have hnn : 0 ≤ optRateMax P hA lam₂ (switchCurve P hA lam₁ t) t :=
    (optRateMax_mem_Icc P hA lam₂ _ t).1
  linarith

end BangBangTheory

section MaintenanceIntervalOptimization

/-- General concavity-ratio theorem: if `J : ℝ → ℝ` is concave on `[0, ∞)` and `T'` is a strict
local maximizer of `T ↦ J T / T` on `(0, ∞)`, then `T'` is the strict global maximizer of
`T ↦ J T / T` on `(0, ∞)`. -/
theorem strictGlobalMax_div_id_of_concaveOn {J : ℝ → ℝ} (hJ : ConcaveOn ℝ (Ici 0) J)
    {T' : ℝ} (hT' : 0 < T')
    (hloc : ∃ δ > 0, ∀ T ∈ Ioi (0 : ℝ) ∩ Ioo (T' - δ) (T' + δ), T ≠ T' →
      J T / T < J T' / T') :
    ∀ T ∈ Ioi (0 : ℝ), T ≠ T' → J T / T < J T' / T' := by
  obtain ⟨δ, hδ_pos, hloc⟩ := hloc
  intro T hT hne
  have hT_pos : 0 < T := hT
  by_contra! hle
  have hdist : 0 < |T - T'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let θ : ℝ := min (1 / 2) (δ / (2 * |T - T'|))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hδ_pos (mul_pos two_pos hdist))
  have hθ_lt_one : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hθ_le_half : θ ≤ δ / (2 * |T - T'|) := min_le_right _ _
  let u : ℝ := (1 - θ) * T' + θ * T
  have hu_pos : 0 < u :=
    add_pos (mul_pos (sub_pos.mpr hθ_lt_one) hT') (mul_pos hθ_pos hT_pos)
  have hu_diff : |u - T'| = θ * |T - T'| := by
    have heq : u - T' = θ * (T - T') := by dsimp only [u]; ring
    rw [heq, abs_mul, abs_of_pos hθ_pos]
  have hu_bd : |u - T'| ≤ δ / 2 := by
    rw [hu_diff]
    calc θ * |T - T'|
      _ ≤ (δ / (2 * |T - T'|)) * |T - T'| := mul_le_mul_of_nonneg_right hθ_le_half (abs_nonneg _)
      _ = δ / 2 := by field_simp [hdist.ne']
  have hu_mem : u ∈ Ioo (T' - δ) (T' + δ) := by
    have habs : |u - T'| < δ := hu_bd.trans_lt (by linarith)
    rcases abs_sub_lt_iff.mp habs with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hu_ne : u ≠ T' := by
    intro heq
    have : θ * (T - T') = 0 := by dsimp only [u] at heq; linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exact hne (sub_eq_zero.mp h0)
  have hgu_lt : J u / u < J T' / T' := hloc u ⟨hu_pos, hu_mem⟩ hu_ne
  have hJu_ge : (1 - θ) * J T' + θ * J T ≤ J u := by
    have hconc := hJ.2 (mem_Ici.mpr hT'.le) (mem_Ici.mpr hT_pos.le)
      (sub_pos.mpr hθ_lt_one).le hθ_pos.le (by ring)
    simpa only [smul_eq_mul, u] using hconc
  have hJT : (J T' / T') * T ≤ J T := (le_div_iff₀ hT_pos).mp hle
  have hprod : ((1 - θ) * T' + θ * T) * (J T' / T') ≤ J u := by
    calc ((1 - θ) * T' + θ * T) * (J T' / T')
      _ = (1 - θ) * J T' + θ * ((J T' / T') * T) := by field_simp [hT'.ne']
      _ ≤ (1 - θ) * J T' + θ * J T := by gcongr
      _ ≤ J u := hJu_ge
  have hu_lt' : J u < (J T' / T') * u := (div_lt_iff₀ hu_pos).mp hgu_lt
  dsimp only [u] at hu_lt'
  linarith

/-- Optimal average profit rate per unit time `g T = hjbValue P hA lam 0 T / T`: under `P.r 0 = 0`,
`0 ≤ lam`, and `0 < T'`, every strict local maximizer on `(0, ∞)` is the unique strict global
maximizer on `(0, ∞)`. -/
theorem optAvgProfit_strictGlobalMax {P : SystemParams} (hA : IsAssumptionOne P)
    (hC : IsCostAssumptions P) (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam) {T' : ℝ}
    (hT' : 0 < T')
    (hloc : ∃ δ > 0, ∀ T ∈ Ioi (0 : ℝ) ∩ Ioo (T' - δ) (T' + δ), T ≠ T' →
      hjbValue P hA lam 0 T / T < hjbValue P hA lam 0 T' / T') :
    ∀ T ∈ Ioi (0 : ℝ), T ≠ T' →
      hjbValue P hA lam 0 T / T < hjbValue P hA lam 0 T' / T' :=
  strictGlobalMax_div_id_of_concaveOn (hjbValue_concaveOn_t hA hC hr0 hlam 0) hT' hloc

end MaintenanceIntervalOptimization

section StaticAndSequentialBenchmarks

/-- Erlang CDF `P[T_ξ ≤ t] = regularizedGamma xi (rate * t)` for shape `xi : ℕ` and rate
`rate : ℝ`. -/
noncomputable def erlangCdf (xi : ℕ) (rate t : ℝ) : ℝ :=
  TauCeti.regularizedGamma xi (rate * t)

theorem erlangCdf_def (xi : ℕ) (rate t : ℝ) :
    erlangCdf xi rate t = TauCeti.regularizedGamma xi (rate * t) := rfl

/-- Identification of `erlangCdf xi rate t` with `cdf (gammaMeasure xi rate) t` for `0 < xi` and
`0 < rate`. -/
theorem erlangCdf_eq_gammaMeasure {xi : ℕ} (hxi : 0 < xi) {rate : ℝ} (hrate : 0 < rate)
    (t : ℝ) :
    erlangCdf xi rate t = cdf (ProbabilityTheory.gammaMeasure xi rate) t := by
  rw [erlangCdf_def, TauCeti.Probability.cdf_gammaMeasure_eq (Nat.cast_pos.mpr hxi) hrate t]

/-- Expected truncated Erlang lifetime `E[min(T_ξ, t)] = ∫ u in 0..t, (1 - P[T_ξ ≤ u]) du`. -/
noncomputable def erlangTruncExp (xi : ℕ) (rate t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (1 - erlangCdf xi rate u)

theorem erlangTruncExp_def (xi : ℕ) (rate t : ℝ) :
    erlangTruncExp xi rate t = ∫ u in (0 : ℝ)..t, (1 - erlangCdf xi rate u) := rfl

/-- Continuity of `t ↦ erlangCdf xi rate t`. -/
theorem continuous_erlangCdf (xi : ℕ) (rate : ℝ) : Continuous (erlangCdf xi rate) :=
  (TauCeti.continuous_regularizedGamma xi).comp (continuous_const.mul continuous_id)

private lemma intervalIntegrable_one_sub_erlangCdf (xi : ℕ) (rate a b : ℝ) :
    IntervalIntegrable (fun u ↦ 1 - erlangCdf xi rate u) volume a b :=
  (continuous_const.sub (continuous_erlangCdf xi rate)).intervalIntegrable a b

private lemma continuous_erlangTruncExp (xi : ℕ) (rate : ℝ) :
    Continuous (erlangTruncExp xi rate) :=
  intervalIntegral.continuous_primitive (intervalIntegrable_one_sub_erlangCdf xi rate) 0

/-- Strict positivity of `erlangTruncExp xi rate t` for `0 < t`. -/
theorem erlangTruncExp_pos {xi : ℕ} {rate t : ℝ} (ht : 0 < t) :
    0 < erlangTruncExp xi rate t := by
  have hcont : ContinuousOn (fun u ↦ 1 - erlangCdf xi rate u) (Icc 0 t) :=
    (continuous_const.sub (continuous_erlangCdf xi rate)).continuousOn
  have hnn : ∀ u ∈ Ioc (0 : ℝ) t, 0 ≤ 1 - erlangCdf xi rate u := fun u _ ↦
    sub_nonneg.mpr (TauCeti.regularizedGamma_le_one _ _)
  have hpos : ∃ c ∈ Icc 0 t, 0 < 1 - erlangCdf xi rate c :=
    ⟨t, ⟨ht.le, le_rfl⟩, sub_pos.mpr (TauCeti.regularizedGamma_lt_one _ _)⟩
  exact intervalIntegral.integral_pos ht hcont hnn hpos

/-- For `t ≥ 0`, `erlangTruncExp xi rate t` equals the truncated-expectation formula
`t * (1 - P(ξ, rate * t)) + ∫_{0}^{t} x * f(x) dx` under `gammaMeasure xi rate`. -/
theorem erlangTruncExp_eq_expectation {xi : ℕ} (hxi : 0 < xi) {rate : ℝ} (hrate : 0 < rate)
    {t : ℝ} (ht : 0 ≤ t) :
    erlangTruncExp xi rate t =
      t * (1 - cdf (ProbabilityTheory.gammaMeasure xi rate) t) +
        ∫ x in (0 : ℝ)..t, x * ProbabilityTheory.gammaPDFReal xi rate x := by
  have hxi_pos : (0 : ℝ) < xi := Nat.cast_pos.mpr hxi
  have hdens := TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal (xi : ℝ) rate
  have hmeas : AEMeasurable (ProbabilityTheory.gammaPDFReal xi rate) :=
    (ProbabilityTheory.measurable_gammaPDFReal (xi : ℝ) rate).aemeasurable
  have hnn : 0 ≤ᵐ[volume] ProbabilityTheory.gammaPDFReal xi rate :=
    ae_of_all _ (ProbabilityTheory.gammaPDFReal_nonneg hxi_pos hrate)
  have _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure xi rate) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hxi_pos hrate
  have hint_all : Integrable (fun x ↦ x * ProbabilityTheory.gammaPDFReal xi rate x) := by
    have hid : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.gammaMeasure xi rate) :=
      (TauCeti.Probability.integrable_pow_gammaMeasure hxi_pos hrate 1).congr
        (ae_of_all _ fun x ↦ by simp)
    rw [TauCeti.Probability.integrable_gammaMeasure_iff hxi_pos hrate] at hid
    simpa only [smul_eq_mul, mul_comm] using hid
  let F : ℝ → ℝ := fun u ↦ erlangTruncExp xi rate u -
    (u * (1 - cdf (ProbabilityTheory.gammaMeasure xi rate) u) +
      ∫ x in (0 : ℝ)..u, x * ProbabilityTheory.gammaPDFReal xi rate x)
  have hF0 : F 0 = 0 := by simp [F, erlangTruncExp]
  have hcont_pdf : ContinuousOn (ProbabilityTheory.gammaPDFReal xi rate) (Ioi 0) :=
    TauCeti.Probability.continuousOn_gammaPDFReal (xi : ℝ) rate
  have hderiv_Ioi : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt F 0 u := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hpdf_cont : ContinuousAt (ProbabilityTheory.gammaPDFReal xi rate) u :=
      hcont_pdf.continuousAt (Ioi_mem_nhds hu_pos)
    have hcdf_deriv : HasDerivAt (cdf (ProbabilityTheory.gammaMeasure xi rate))
        (ProbabilityTheory.gammaPDFReal xi rate u) u :=
      TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hdens hmeas hnn hpdf_cont
    have h1 : HasDerivAt (erlangTruncExp xi rate) (1 - erlangCdf xi rate u) u := by
      have hcont_g : Continuous (fun s ↦ 1 - erlangCdf xi rate s) :=
        continuous_const.sub (continuous_erlangCdf xi rate)
      exact intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_one_sub_erlangCdf xi rate 0 u)
        (hcont_g.stronglyMeasurableAtFilter _ _) hcont_g.continuousAt
    have h2 : HasDerivAt (fun v ↦ v * (1 - cdf (ProbabilityTheory.gammaMeasure xi rate) v))
        (1 * (1 - cdf (ProbabilityTheory.gammaMeasure xi rate) u) +
          u * (-ProbabilityTheory.gammaPDFReal xi rate u)) u :=
      (hasDerivAt_id' u).mul (hcdf_deriv.const_sub 1)
    have h3 : HasDerivAt (fun v ↦ ∫ x in (0 : ℝ)..v, x * ProbabilityTheory.gammaPDFReal xi rate x)
        (u * ProbabilityTheory.gammaPDFReal xi rate u) u :=
      intervalIntegral.integral_hasDerivAt_right hint_all.intervalIntegrable
        hint_all.aestronglyMeasurable.stronglyMeasurableAtFilter
        (continuousAt_id.mul hpdf_cont)
    refine (h1.sub (h2.add h3)).congr_deriv ?_
    rw [erlangCdf_eq_gammaMeasure hxi hrate u]
    ring
  have hcont_F : Continuous F := by
    have h1c : Continuous (erlangTruncExp xi rate) := continuous_erlangTruncExp xi rate
    have h2c : Continuous (fun v ↦ v * (1 - cdf (ProbabilityTheory.gammaMeasure xi rate) v)) :=
      continuous_id.mul (continuous_const.sub
        (TauCeti.Probability.continuous_cdf_gammaMeasure hxi_pos hrate))
    have h3c : Continuous (fun v ↦ ∫ x in (0 : ℝ)..v,
        x * ProbabilityTheory.gammaPDFReal xi rate x) :=
      intervalIntegral.continuous_primitive (fun _ _ ↦ hint_all.intervalIntegrable) 0
    exact h1c.sub (h2c.add h3c)
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact sub_eq_zero.mp hF0
  · have hmv := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun u hu ↦ (hderiv_Ioi u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hderiv_Ioi u hu).deriv)
    obtain ⟨c, hc⟩ := hmv
    have hlim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have h0 := (hcont_F.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      simpa only [hF0] using h0
    have hc_eq : c = 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr'
        (by filter_upwards [self_mem_nhdsWithin] with x hx; exact (hc x hx).symm))
      hlim
    exact sub_eq_zero.mp ((hc t ht_pos).trans hc_eq)

/-- Static fixed-rate policy objective `r(s) * E[min(T_ξ, T)] - cp - (cu - cp) * P[T_ξ ≤ T]`,
where `T_ξ ~ Erlang(ξ, λ f(s))`. -/
noncomputable def fixedRateObj (r f : ℝ → ℝ) (xi : ℕ) (lam cp cu T s : ℝ) : ℝ :=
  r s * erlangTruncExp xi (lam * f s) T - cp - (cu - cp) * erlangCdf xi (lam * f s) T

theorem fixedRateObj_def (r f : ℝ → ℝ) (xi : ℕ) (lam cp cu T s : ℝ) :
    fixedRateObj r f xi lam cp cu T s =
      r s * erlangTruncExp xi (lam * f s) T - cp - (cu - cp) * erlangCdf xi (lam * f s) T :=
  rfl

/-- Continuity of `fixedRateObj` on `[0, P.sBar]` and attainment of a static fixed-rate optimal
rate in `[0, P.sBar]` under `IsAssumptionOne P`. -/
theorem exists_isMaxOn_fixedRateObj {P : SystemParams} (hA : IsAssumptionOne P)
    (lam cp cu T : ℝ) :
    ∃ s ∈ Icc 0 P.sBar, IsMaxOn (fixedRateObj P.r P.f P.xi lam cp cu T) (Icc 0 P.sBar) s := by
  have hcont_cdf : ContinuousOn (fun s ↦ erlangCdf P.xi (lam * P.f s) T) (Icc 0 P.sBar) := by
    have hinner : ContinuousOn (fun s ↦ lam * P.f s * T) (Icc 0 P.sBar) :=
      (continuousOn_const.mul hA.continuousOn_f).mul continuousOn_const
    exact (TauCeti.continuous_regularizedGamma P.xi).comp_continuousOn hinner
  have hcont_trunc : ContinuousOn (fun s ↦ erlangTruncExp P.xi (lam * P.f s) T) (Icc 0 P.sBar) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.mpr fun ⟨s₀, hs₀⟩ ↦ ?_
    change Tendsto (fun s : Icc 0 P.sBar ↦ erlangTruncExp P.xi (lam * P.f s.1) T)
      (𝓝 ⟨s₀, hs₀⟩) (𝓝 (erlangTruncExp P.xi (lam * P.f s₀) T))
    have htend_rate : Tendsto (fun s : Icc 0 P.sBar ↦ lam * P.f s.1)
        (𝓝 ⟨s₀, hs₀⟩) (𝓝 (lam * P.f s₀)) := by
      have hcont_sub : Continuous (fun s : Icc 0 P.sBar ↦ lam * P.f s.1) :=
        continuousOn_iff_continuous_domRestrict.mp (continuousOn_const.mul hA.continuousOn_f)
      exact (hcont_sub.continuousAt (x := ⟨s₀, hs₀⟩)).tendsto
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (1 : ℝ)) ?_ ?_ (intervalIntegrable_const) ?_
    · refine Eventually.of_forall fun s ↦ ?_
      exact (continuous_const.sub ((TauCeti.continuous_regularizedGamma P.xi).comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable
    · refine Eventually.of_forall fun s ↦ ?_
      filter_upwards with u _
      rw [Real.norm_eq_abs, abs_le]
      have h0 : 0 ≤ TauCeti.regularizedGamma (P.xi : ℝ) (lam * P.f s.1 * u) :=
        TauCeti.regularizedGamma_nonneg _ _
      have h1 : TauCeti.regularizedGamma (P.xi : ℝ) (lam * P.f s.1 * u) ≤ 1 :=
        TauCeti.regularizedGamma_le_one _ _
      simp only [erlangCdf_def]
      exact ⟨by linarith, by linarith⟩
    · filter_upwards with u _
      have h1 : Continuous (fun r : ℝ ↦ 1 - TauCeti.regularizedGamma P.xi (r * u)) :=
        continuous_const.sub ((TauCeti.continuous_regularizedGamma P.xi).comp
          (continuous_id.mul continuous_const))
      exact h1.continuousAt.tendsto.comp htend_rate
  have hcont_obj : ContinuousOn (fixedRateObj P.r P.f P.xi lam cp cu T) (Icc 0 P.sBar) :=
    ((hA.continuousOn_r.mul hcont_trunc).sub continuousOn_const).sub
      (continuousOn_const.mul hcont_cdf)
  exact isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hA.sBar_nonneg⟩ hcont_obj

/-- Asymptotic failure probability vanishing as `lam → 0`: for fixed `xi : ℕ`, `r0 T : ℝ`,
`erlangCdf xi (lam * r0) T → 0` as `lam → 0`. -/
theorem tendsto_erlangCdf_lam_zero (xi : ℕ) (r0 T : ℝ) :
    Tendsto (fun lam : ℝ ↦ erlangCdf xi (lam * r0) T) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous (fun lam : ℝ ↦ erlangCdf xi (lam * r0) T) :=
    (TauCeti.continuous_regularizedGamma xi).comp
      ((continuous_id.mul continuous_const).mul continuous_const)
  have h0 : erlangCdf xi ((0 : ℝ) * r0) T = 0 := by
    simp only [erlangCdf_def, zero_mul, TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl]
  simpa only [h0] using (hcont.continuousAt (x := 0)).tendsto

/-- Asymptotic failure probability vanishing as `xi → ∞`: for any fixed Poisson mean `μ ≥ 0`,
`regularizedGamma (xi : ℝ) μ → 0` as `xi → ∞`. -/
theorem tendsto_erlangCdf_xi_atTop {μ : ℝ} (hμ : 0 ≤ μ) :
    Tendsto (fun xi : ℕ ↦ TauCeti.regularizedGamma (xi : ℝ) μ) atTop (𝓝 0) := by
  let μnn : ℝ≥0 := μ.toNNReal
  have hμ_coe : (μnn : ℝ) = μ := Real.coe_toNNReal μ hμ
  have h_eq : ∀ xi : ℕ, xi ≠ 0 →
      TauCeti.regularizedGamma (xi : ℝ) μ = (poissonMeasure μnn).real {k : ℕ | xi ≤ k} := by
    intro xi hxi
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hxi
    have htail := TauCeti.Probability.poissonMeasure_tail_eq_regularizedGamma μnn n
    rw [← hμ_coe]
    have hcast : ((n.succ : ℕ) : ℝ) = (n : ℝ) + 1 := by simp
    rw [hcast, ← htail]
    rfl
  have h_tend_zero :
      Tendsto (fun xi : ℕ ↦ (poissonMeasure μnn).real {k : ℕ | xi ≤ k}) atTop (𝓝 0) := by
    let B : ℕ → Set ℕ := fun xi ↦ {k : ℕ | k < xi}
    have hm : ∀ xi : ℕ, (poissonMeasure μnn).real {k : ℕ | xi ≤ k} =
        1 - (poissonMeasure μnn).real (B xi) := by
      intro xi
      have hcompl : {k : ℕ | xi ≤ k} = (B xi)ᶜ := by ext k; simp [B]
      rw [hcompl, probReal_compl_eq_one_sub .of_discrete]
    simp_rw [hm]
    have h_univ : (⋃ xi : ℕ, B xi) = univ :=
      eq_univ_iff_forall.mpr fun k ↦ mem_iUnion.mpr ⟨k + 1, by simp [B]⟩
    have hmono : Monotone B := fun a b hab _ hk ↦ lt_of_lt_of_le hk hab
    have h_meas : Tendsto (fun xi : ℕ ↦ poissonMeasure μnn (B xi)) atTop
        (𝓝 (poissonMeasure μnn (⋃ xi : ℕ, B xi))) :=
      tendsto_measure_iUnion_atTop hmono
    rw [h_univ, measure_univ] at h_meas
    have h_real : Tendsto (fun xi : ℕ ↦ (poissonMeasure μnn).real (B xi)) atTop (𝓝 1) := by
      have hcomp := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h_meas
      rw [ENNReal.toReal_one] at hcomp
      exact hcomp
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h_real
  refine h_tend_zero.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with xi hxi
  exact (h_eq xi hxi).symm

/-- Sequential age-based maintenance average cost rate
`g_{mc}(t) = (cp + (cu - cp) * P[T_ξ ≤ t]) / E[min(T_ξ, t)]`. -/
noncomputable def seqMaintRate (xi : ℕ) (lam cp cu t : ℝ) : ℝ :=
  (cp + (cu - cp) * erlangCdf xi lam t) / erlangTruncExp xi lam t

theorem seqMaintRate_def (xi : ℕ) (lam cp cu t : ℝ) :
    seqMaintRate xi lam cp cu t =
      (cp + (cu - cp) * erlangCdf xi lam t) / erlangTruncExp xi lam t := rfl

/-- Hazard rate of the `Erlang(xi, lam)` lifetime distribution at `t > 0`. -/
noncomputable def erlangHazard (xi : ℕ) (lam t : ℝ) : ℝ :=
  ProbabilityTheory.gammaPDFReal xi lam t / (1 - erlangCdf xi lam t)

theorem erlangHazard_def (xi : ℕ) (lam t : ℝ) :
    erlangHazard xi lam t =
      ProbabilityTheory.gammaPDFReal xi lam t / (1 - erlangCdf xi lam t) := rfl

/-- Exact reciprocal hazard identity for Erlang(`xi`, `lam`) at `t > 0`:
`1 / erlangHazard xi lam t` equals a finite positive combination of negative powers `t ^ (-k)`
plus `1 / lam`. -/
private lemma erlangHazard_inv_eq_sum {xi : ℕ} (hxi : 1 ≤ xi) {lam t : ℝ} (hlam : 0 < lam)
    (ht : 0 < t) :
    (erlangHazard xi lam t)⁻¹ =
      ∑ j ∈ Finset.range xi,
        (((xi - 1).factorial : ℝ) / (lam ^ (xi - j) * (j.factorial : ℝ))) *
          t ^ (-((xi - 1 - j : ℕ) : ℝ)) := by
  have hxi0 : xi ≠ 0 := by omega
  have hsurv : 1 - erlangCdf xi lam t =
      Real.exp (-(lam * t)) * ∑ j ∈ Finset.range xi, (lam * t) ^ j / (j.factorial : ℝ) := by
    rw [erlangCdf_def, TauCeti.regularizedGamma_natCast hxi0 (mul_pos hlam ht).le]
    ring
  have hpdf := TauCeti.Probability.gammaPDFReal_nat_eq hxi ht.le (r := lam)
  rw [erlangHazard_def, inv_div, hsurv, hpdf]
  have hlt_pos : 0 < lam * t := mul_pos hlam ht
  have hexp_ne : Real.exp (-(lam * t)) ≠ 0 := Real.exp_ne_zero _
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have ht_ne : t ≠ 0 := ht.ne'
  have hfac_ne : (((xi - 1).factorial : ℝ)) ≠ 0 := by positivity
  calc (Real.exp (-(lam * t)) * ∑ j ∈ Finset.range xi, (lam * t) ^ j / (j.factorial : ℝ)) /
        (lam ^ xi / ((xi - 1).factorial : ℝ) * t ^ (xi - 1) * Real.exp (-(lam * t)))
    _ = (∑ j ∈ Finset.range xi,
          Real.exp (-(lam * t)) * ((lam * t) ^ j / (j.factorial : ℝ))) /
        (lam ^ xi / ((xi - 1).factorial : ℝ) * t ^ (xi - 1) * Real.exp (-(lam * t))) := by
        rw [Finset.mul_sum]
    _ = ∑ j ∈ Finset.range xi,
          (((xi - 1).factorial : ℝ) / (lam ^ (xi - j) * (j.factorial : ℝ))) *
            (t ^ (xi - 1 - j : ℕ))⁻¹ := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < xi := Finset.mem_range.mp hj
        have hxi_j : j + (xi - j) = xi := by omega
        have hxi1_j : j + (xi - 1 - j) = xi - 1 := by omega
        have hpow_lam : lam ^ xi = lam ^ j * lam ^ (xi - j) := by rw [← pow_add, hxi_j]
        have hpow_t : t ^ (xi - 1) = t ^ j * t ^ (xi - 1 - j) := by rw [← pow_add, hxi1_j]
        have hfj_ne : ((j.factorial : ℝ)) ≠ 0 := by positivity
        rw [mul_pow, hpow_lam, hpow_t]
        field_simp
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.rpow_neg ht.le, Real.rpow_natCast]

/-- Increasing failure rate (IFR) of `Erlang(xi, lam)` for `xi ≥ 2` and `lam > 0`:
`erlangHazard xi lam` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_erlangHazard {xi : ℕ} (hxi : 2 ≤ xi) {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (erlangHazard xi lam) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  have hpos : ∀ {t : ℝ}, 0 < t → 0 < erlangHazard xi lam t := fun {t} ht ↦ by
    rw [erlangHazard_def]
    refine div_pos ?_
      (sub_pos.mpr (by rw [erlangCdf_def]; exact TauCeti.regularizedGamma_lt_one _ _))
    rw [TauCeti.Probability.gammaPDFReal_nat_eq (by omega) ht.le]
    exact mul_pos (mul_pos (div_pos (pow_pos hlam _) (by positivity)) (pow_pos ht _))
      (Real.exp_pos _)
  rw [← inv_lt_inv₀ (hpos ht₂) (hpos ht₁), erlangHazard_inv_eq_sum (by omega) hlam ht₁,
    erlangHazard_inv_eq_sum (by omega) hlam ht₂]
  have hsub : ∀ j ∈ Finset.range xi,
      (((xi - 1).factorial : ℝ) / (lam ^ (xi - j) * (j.factorial : ℝ))) *
          t₂ ^ (-((xi - 1 - j : ℕ) : ℝ)) ≤
        (((xi - 1).factorial : ℝ) / (lam ^ (xi - j) * (j.factorial : ℝ))) *
          t₁ ^ (-((xi - 1 - j : ℕ) : ℝ)) := by
    intro j _
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.rpow_neg ht₂.le, Real.rpow_neg ht₁.le, Real.rpow_natCast, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos ht₁ _) (pow_le_pow_left₀ ht₁.le ht₁₂.le _)
  have hstrict :
      (((xi - 1).factorial : ℝ) / (lam ^ (xi - 0) * ((0 : ℕ).factorial : ℝ))) *
          t₂ ^ (-((xi - 1 - 0 : ℕ) : ℝ)) <
        (((xi - 1).factorial : ℝ) / (lam ^ (xi - 0) * ((0 : ℕ).factorial : ℝ))) *
          t₁ ^ (-((xi - 1 - 0 : ℕ) : ℝ)) := by
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    rw [Real.rpow_neg ht₂.le, Real.rpow_neg ht₁.le, Real.rpow_natCast, Real.rpow_natCast]
    refine inv_strictAnti₀ (pow_pos ht₁ _) ?_
    exact pow_lt_pow_left₀ ht₁₂ ht₁.le (by omega)
  exact Finset.sum_lt_sum hsub ⟨0, Finset.mem_range.mpr (by omega), hstrict⟩

/-- Right limit at `0` of `erlangHazard xi lam` is `0` for `xi ≥ 2`. -/
private lemma tendsto_erlangHazard_zero {xi : ℕ} (hxi : 2 ≤ xi) (lam : ℝ) :
    Tendsto (erlangHazard xi lam) (𝓝[>] 0) (𝓝 0) := by
  have h0_eq : ProbabilityTheory.gammaPDFReal xi lam 0 / (1 - erlangCdf xi lam 0) = 0 := by
    rw [TauCeti.Probability.gammaPDFReal_nat_eq (by omega) le_rfl, zero_pow (by omega), mul_zero,
      zero_mul, zero_div]
  have hcont : ContinuousWithinAt (erlangHazard xi lam) (Ici 0) 0 := by
    have hnum : ContinuousWithinAt (ProbabilityTheory.gammaPDFReal xi lam) (Ici 0) 0 := by
      refine ContinuousOn.continuousWithinAt ?_ (mem_Ici.mpr le_rfl)
      have heq : EqOn (ProbabilityTheory.gammaPDFReal xi lam)
          (fun t ↦ lam ^ xi / ((xi - 1).factorial : ℝ) * t ^ (xi - 1) * Real.exp (-(lam * t)))
          (Ici 0) := fun t ht ↦ TauCeti.Probability.gammaPDFReal_nat_eq (by omega) ht
      refine ContinuousOn.congr ?_ heq
      have hpoly : Continuous (fun t : ℝ ↦
          lam ^ xi / ((xi - 1).factorial : ℝ) * t ^ (xi - 1) * Real.exp (-(lam * t))) :=
        (continuous_const.mul (continuous_id.pow _)).mul
          (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg))
      exact hpoly.continuousOn
    have hden : ContinuousWithinAt (fun t ↦ 1 - erlangCdf xi lam t) (Ici 0) 0 :=
      (continuous_const.sub (continuous_erlangCdf xi lam)).continuousWithinAt
    exact hnum.div hden (by
      rw [erlangCdf_def, mul_zero, TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl,
        sub_zero]
      exact one_ne_zero)
  have hlim : Tendsto (erlangHazard xi lam) (𝓝[>] (0 : ℝ)) (𝓝 (erlangHazard xi lam 0)) :=
    hcont.tendsto.mono_left (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
  simpa only [erlangHazard_def, h0_eq] using hlim

/-- As `t → ∞`, the Erlang(`xi`, `lam`) hazard rate converges to `lam`. -/
private lemma tendsto_erlangHazard_atTop {xi : ℕ} (hxi : 2 ≤ xi) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (erlangHazard xi lam) atTop (𝓝 lam) := by
  have hinv : Tendsto (fun t ↦ (erlangHazard xi lam t)⁻¹) atTop (𝓝 lam⁻¹) := by
    have hsum_tend : Tendsto (fun t : ℝ ↦
        ∑ j ∈ Finset.range xi,
          (((xi - 1).factorial : ℝ) / (lam ^ (xi - j) * (j.factorial : ℝ))) *
            t ^ (-((xi - 1 - j : ℕ) : ℝ))) atTop
        (𝓝 (∑ j ∈ Finset.range xi,
          if j = xi - 1 then (((xi - 1).factorial : ℝ) / (lam ^ (xi - j) * (j.factorial : ℝ)))
          else 0)) := by
      refine tendsto_finsetSum _ fun j hj ↦ ?_
      have hj_lt : j < xi := Finset.mem_range.mp hj
      by_cases hj_top : j = xi - 1
      · subst hj_top
        simp only [Nat.sub_self, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one, ↓reduceIte]
        exact tendsto_const_nhds
      · rw [ite_eq_right hj_top]
        have hexp_neg : -((xi - 1 - j : ℕ) : ℝ) < 0 := by
          have : 0 < xi - 1 - j := by omega
          exact neg_lt_zero.mpr (Nat.cast_pos.mpr this)
        simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by linarith))
    have htarget :
        (∑ j ∈ Finset.range xi,
          if j = xi - 1 then (((xi - 1).factorial : ℝ) / (lam ^ (xi - j) * (j.factorial : ℝ)))
          else 0) = lam⁻¹ := by
      have hmem : xi - 1 ∈ Finset.range xi := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_ite_eq', ite_eq_left hmem,
        show xi - (xi - 1) = 1 by omega, pow_one]
      have hfac : (((xi - 1).factorial : ℝ)) ≠ 0 := by positivity
      field_simp
    rw [htarget] at hsum_tend
    refine hsum_tend.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (erlangHazard_inv_eq_sum (by omega) hlam ht).symm
  simpa only [inv_inv] using (hinv.inv₀ (inv_ne_zero hlam.ne'))

/-- Unique positive minimizer `tStar` of the sequential age-based maintenance rate
`seqMaintRate xi lam cp cu` under `2 ≤ xi`, `0 < lam`, `0 < cp`, and
`cp < (cu - cp) * (xi - 1)`. -/
theorem existsUnique_min_seqMaintRate {xi : ℕ} (hxi : 2 ≤ xi) {lam cp cu : ℝ} (hlam : 0 < lam)
    (hcp : 0 < cp) (hcu : cp < (cu - cp) * ((xi : ℝ) - 1)) :
    ∃! tStar : ℝ, 0 < tStar ∧
      ∀ t ∈ Ioi (0 : ℝ), t ≠ tStar →
        seqMaintRate xi lam cp cu tStar < seqMaintRate xi lam cp cu t := by
  have hxi_pos : (0 : ℝ) < xi := by positivity
  have hxi_sub_ge : (1 : ℝ) ≤ (xi : ℝ) - 1 := by
    have hle : (2 : ℝ) ≤ (xi : ℝ) := by exact_mod_cast hxi
    linarith
  have hcu_gt_cp : 0 < cu - cp := by nlinarith
  let Ψ : ℝ → ℝ := fun t ↦
    (cu - cp) * (erlangHazard xi lam t * erlangTruncExp xi lam t - erlangCdf xi lam t) - cp
  have hE_deriv : ∀ t : ℝ, HasDerivAt (erlangTruncExp xi lam) (1 - erlangCdf xi lam t) t := by
    intro t
    have hcont : Continuous (fun u ↦ 1 - erlangCdf xi lam u) :=
      continuous_const.sub (continuous_erlangCdf xi lam)
    exact intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_one_sub_erlangCdf xi lam 0 t)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hCdf_deriv : ∀ {t : ℝ}, 0 < t →
      HasDerivAt (erlangCdf xi lam) (ProbabilityTheory.gammaPDFReal xi lam t) t := by
    intro t ht
    have h1 := (TauCeti.hasDerivAt_regularizedGamma hxi_pos (mul_pos hlam ht)).comp t
      ((hasDerivAt_id' t).const_mul lam)
    refine h1.congr_deriv ?_
    have hxi_cast : (xi : ℝ) = ((xi - 1 : ℕ) : ℝ) + 1 := by
      have : xi = (xi - 1) + 1 := by omega
      exact_mod_cast this
    rw [TauCeti.Probability.gammaPDFReal_nat_eq (by omega) ht.le, hxi_cast,
      Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast, mul_pow, Real.exp_neg]
    have hpow : lam ^ (xi - 1) * lam = lam ^ xi := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hfac : (((xi - 1).factorial : ℝ)) ≠ 0 := by positivity
    rw [← hpow]
    ring
  have hRate_deriv : ∀ {t : ℝ}, 0 < t →
      HasDerivAt (seqMaintRate xi lam cp cu)
        ((1 - erlangCdf xi lam t) * Ψ t / (erlangTruncExp xi lam t) ^ 2) t := by
    intro t ht
    have hEpos : 0 < erlangTruncExp xi lam t := erlangTruncExp_pos ht
    have hnum : HasDerivAt (fun u ↦ cp + (cu - cp) * erlangCdf xi lam u)
        ((cu - cp) * ProbabilityTheory.gammaPDFReal xi lam t) t := by
      simpa using ((hCdf_deriv ht).const_mul (cu - cp)).const_add cp
    have hdiv := hnum.div (hE_deriv t) hEpos.ne'
    refine hdiv.congr_deriv ?_
    have hsurv_ne : 1 - erlangCdf xi lam t ≠ 0 :=
      (sub_pos.mpr (TauCeti.regularizedGamma_lt_one _ _)).ne'
    dsimp only [Ψ, erlangHazard_def]
    field_simp
    ring
  have hΨ_strictMono : StrictMonoOn Ψ (Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    have ht₁_pos : 0 < t₁ := ht₁
    have ht₂_pos : 0 < t₂ := ht₂
    have hhaz_lt : erlangHazard xi lam t₁ < erlangHazard xi lam t₂ :=
      strictMonoOn_erlangHazard hxi hlam ht₁ ht₂ ht₁₂
    have hE1_pos : 0 < erlangTruncExp xi lam t₁ := erlangTruncExp_pos ht₁_pos
    have hint_diff : erlangCdf xi lam t₂ - erlangCdf xi lam t₁ ≤
        erlangHazard xi lam t₂ * (erlangTruncExp xi lam t₂ - erlangTruncExp xi lam t₁) := by
      have hCdf_int : erlangCdf xi lam t₂ - erlangCdf xi lam t₁ =
          ∫ u in t₁..t₂, ProbabilityTheory.gammaPDFReal xi lam u := by
        have hdens := TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal (xi : ℝ) lam
        have hmeas : AEMeasurable (ProbabilityTheory.gammaPDFReal xi lam) :=
          (ProbabilityTheory.measurable_gammaPDFReal (xi : ℝ) lam).aemeasurable
        have hnn : 0 ≤ᵐ[volume] ProbabilityTheory.gammaPDFReal xi lam :=
          ae_of_all _ (ProbabilityTheory.gammaPDFReal_nonneg hxi_pos hlam)
        have _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure xi lam) :=
          ProbabilityTheory.isProbabilityMeasure_gammaMeasure hxi_pos hlam
        rw [erlangCdf_eq_gammaMeasure (by omega) hlam t₁,
          erlangCdf_eq_gammaMeasure (by omega) hlam t₂]
        exact TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hdens hmeas hnn t₁ t₂
      have hE_diff : erlangTruncExp xi lam t₂ - erlangTruncExp xi lam t₁ =
          ∫ u in t₁..t₂, (1 - erlangCdf xi lam u) := by
        rw [erlangTruncExp_def, erlangTruncExp_def]
        exact intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_one_sub_erlangCdf xi lam 0 t₂)
          (intervalIntegrable_one_sub_erlangCdf xi lam 0 t₁)
      rw [hCdf_int, hE_diff, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht₁₂.le ?_ ?_ ?_
      · exact (TauCeti.Probability.integrable_gammaPDFReal hxi_pos hlam).intervalIntegrable
      · exact (intervalIntegrable_one_sub_erlangCdf xi lam t₁ t₂).const_mul _
      · intro u hu
        have hu_pos : 0 < u := ht₁_pos.trans_le hu.1
        have hsurv_pos : 0 < 1 - erlangCdf xi lam u :=
          sub_pos.mpr (TauCeti.regularizedGamma_lt_one _ _)
        have hhaz_le : erlangHazard xi lam u ≤ erlangHazard xi lam t₂ :=
          (strictMonoOn_erlangHazard hxi hlam).monotoneOn hu_pos ht₂ hu.2
        calc ProbabilityTheory.gammaPDFReal xi lam u
          _ = erlangHazard xi lam u * (1 - erlangCdf xi lam u) := by
              rw [erlangHazard_def, div_mul_cancel₀ _ hsurv_pos.ne']
          _ ≤ erlangHazard xi lam t₂ * (1 - erlangCdf xi lam u) :=
              mul_le_mul_of_nonneg_right hhaz_le hsurv_pos.le
    dsimp only [Ψ]
    have hstrict_inner :
        erlangHazard xi lam t₁ * erlangTruncExp xi lam t₁ - erlangCdf xi lam t₁ <
          erlangHazard xi lam t₂ * erlangTruncExp xi lam t₂ - erlangCdf xi lam t₂ := by
      have hpos1 :
          0 < (erlangHazard xi lam t₂ - erlangHazard xi lam t₁) * erlangTruncExp xi lam t₁ :=
        mul_pos (sub_pos.mpr hhaz_lt) hE1_pos
      linarith
    linarith [mul_lt_mul_of_pos_left hstrict_inner hcu_gt_cp]
  have hΨ_cont : ContinuousOn Ψ (Ioi 0) := by
    have hpdf : ContinuousOn (ProbabilityTheory.gammaPDFReal xi lam) (Ioi 0) :=
      TauCeti.Probability.continuousOn_gammaPDFReal (xi : ℝ) lam
    have hcdf : ContinuousOn (erlangCdf xi lam) (Ioi 0) :=
      (continuous_erlangCdf xi lam).continuousOn
    have hsurv_ne : ∀ t ∈ Ioi (0 : ℝ), 1 - erlangCdf xi lam t ≠ 0 := fun t _ ↦
      (sub_pos.mpr (TauCeti.regularizedGamma_lt_one _ _)).ne'
    have hhaz : ContinuousOn (erlangHazard xi lam) (Ioi 0) :=
      hpdf.div (continuousOn_const.sub hcdf) hsurv_ne
    have hE : ContinuousOn (erlangTruncExp xi lam) (Ioi 0) :=
      (continuous_erlangTruncExp xi lam).continuousOn
    exact (continuousOn_const.mul ((hhaz.mul hE).sub hcdf)).sub continuousOn_const
  have hΨ_lim0 : Tendsto Ψ (𝓝[>] 0) (𝓝 (-cp)) := by
    have hE_lim0 : Tendsto (erlangTruncExp xi lam) (𝓝[>] 0) (𝓝 0) := by
      have h0 : erlangTruncExp xi lam 0 = 0 := by simp [erlangTruncExp]
      simpa only [h0] using (continuous_erlangTruncExp xi lam).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have hCdf_lim0 : Tendsto (erlangCdf xi lam) (𝓝[>] 0) (𝓝 0) := by
      have h0 : erlangCdf xi lam 0 = 0 := by simp [erlangCdf_def]
      simpa only [h0] using (continuous_erlangCdf xi lam).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have hhaz_lim0 := tendsto_erlangHazard_zero hxi lam
    simpa only [mul_zero, sub_zero, zero_sub] using
      (tendsto_const_nhds.mul ((hhaz_lim0.mul hE_lim0).sub hCdf_lim0)).sub tendsto_const_nhds
  have hΨ_limTop : Tendsto Ψ atTop (𝓝 ((cu - cp) * ((xi : ℝ) - 1) - cp)) := by
    have hmean : ∫ x, x ∂ProbabilityTheory.gammaMeasure xi lam = (xi : ℝ) / lam :=
      TauCeti.Probability.integral_id_gammaMeasure hxi_pos hlam
    have hE_tend : Tendsto (erlangTruncExp xi lam) atTop (𝓝 ((xi : ℝ) / lam)) := by
      have _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure xi lam) :=
        ProbabilityTheory.isProbabilityMeasure_gammaMeasure hxi_pos hlam
      have ht_surv : Tendsto (fun t ↦ t * (1 - erlangCdf xi lam t)) atTop (𝓝 0) := by
        have hseries : ∀ t > 0, t * (1 - erlangCdf xi lam t) =
            ∑ j ∈ Finset.range xi, (lam ^ j / (j.factorial : ℝ)) * t ^ (j + 1) *
              Real.exp (-(lam * t)) := by
          intro t ht
          rw [erlangCdf_def, TauCeti.regularizedGamma_natCast (by omega) (mul_pos hlam ht).le]
          have hsub_eq : 1 - (1 - Real.exp (-(lam * t)) *
              ∑ j ∈ Finset.range xi, (lam * t) ^ j / (j.factorial : ℝ)) =
              Real.exp (-(lam * t)) *
                ∑ j ∈ Finset.range xi, (lam * t) ^ j / (j.factorial : ℝ) := by ring
          rw [hsub_eq, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, pow_succ]; ring
        have hsum_lim : Tendsto (fun t : ℝ ↦
            ∑ j ∈ Finset.range xi, (lam ^ j / (j.factorial : ℝ)) * t ^ (j + 1) *
              Real.exp (-(lam * t))) atTop (𝓝 0) := by
          have hstep : Tendsto (fun t : ℝ ↦
              ∑ j ∈ Finset.range xi, (lam ^ j / (j.factorial : ℝ)) * t ^ (j + 1) *
                Real.exp (-(lam * t))) atTop (𝓝 (∑ _j ∈ Finset.range xi, (0 : ℝ))) := by
            refine tendsto_finsetSum (Finset.range xi) fun j _ ↦ ?_
            have hexp := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (j + 1)
            have hcomp := hexp.comp (Tendsto.const_mul_atTop hlam tendsto_id)
            have hmul := (tendsto_const_nhds (x := (1 / (lam * (j.factorial : ℝ))))).mul hcomp
            rw [mul_zero] at hmul
            refine hmul.congr' ?_
            filter_upwards [eventually_gt_atTop 0] with t _
            rw [Function.comp_apply, id_eq, mul_pow, pow_succ]
            have hlam_ne : lam ≠ 0 := hlam.ne'
            have hfj_ne : (j.factorial : ℝ) ≠ 0 := by positivity
            field_simp
          simpa only [Finset.sum_const_zero] using hstep
        refine hsum_lim.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with t ht
        exact (hseries t ht).symm
      have hint_lim :
          Tendsto (fun t ↦ ∫ x in (0 : ℝ)..t, x * ProbabilityTheory.gammaPDFReal xi lam x)
            atTop (𝓝 ((xi : ℝ) / lam)) := by
        have hid : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.gammaMeasure xi lam) :=
          (TauCeti.Probability.integrable_pow_gammaMeasure hxi_pos hlam 1).congr
            (ae_of_all _ fun x ↦ by simp)
        rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hxi_pos hlam] at hid
        have hIoi : IntegrableOn (fun x ↦ x * ProbabilityTheory.gammaPDFReal xi lam x) (Ioi 0) := by
          refine hid.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
          simp only [smul_eq_mul]
          rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, mul_comm]
        have hEq_Ioi : ∫ x in Ioi (0 : ℝ), x * ProbabilityTheory.gammaPDFReal xi lam x =
            (xi : ℝ) / lam := by
          rw [← hmean, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hxi_pos hlam]
          refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
          simp only [smul_eq_mul]
          rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, mul_comm]
        rw [← hEq_Ioi]
        exact intervalIntegral_tendsto_integral_Ioi 0 hIoi tendsto_id
      have hcomb := ht_surv.add hint_lim
      rw [zero_add] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [erlangTruncExp_eq_expectation (by omega) hlam ht,
        ← erlangCdf_eq_gammaMeasure (by omega) hlam t]
    have hCdf_lim : Tendsto (erlangCdf xi lam) atTop (𝓝 1) :=
      (TauCeti.tendsto_regularizedGamma_atTop hxi_pos).comp
        (Tendsto.const_mul_atTop hlam tendsto_id)
    have hhaz_lim := tendsto_erlangHazard_atTop hxi hlam
    have hmul : Tendsto (fun t ↦ erlangHazard xi lam t * erlangTruncExp xi lam t) atTop
        (𝓝 (lam * ((xi : ℝ) / lam))) := hhaz_lim.mul hE_tend
    rw [mul_div_cancel₀ _ hlam.ne'] at hmul
    exact (tendsto_const_nhds.mul (hmul.sub hCdf_lim)).sub tendsto_const_nhds
  obtain ⟨a, ha_pos, ha_neg⟩ : ∃ a > 0, Ψ a < 0 := by
    have hev := (hΨ_lim0.eventually (gt_mem_nhds (by linarith : (-cp) < 0))).and self_mem_nhdsWithin
    obtain ⟨a, ha_lt, ha_pos⟩ := hev.exists
    exact ⟨a, ha_pos, ha_lt⟩
  obtain ⟨b, hb_gt, hb_pos⟩ : ∃ b > a, 0 < Ψ b := by
    have hev := (hΨ_limTop.eventually (lt_mem_nhds (sub_pos.mpr hcu))).and (eventually_gt_atTop a)
    obtain ⟨b, hb_gt0, hb_a⟩ := hev.exists
    exact ⟨b, hb_a, hb_gt0⟩
  have hIVT : (0 : ℝ) ∈ Icc (Ψ a) (Ψ b) := ⟨ha_neg.le, hb_pos.le⟩
  obtain ⟨tStar, htStar_mem, htStar_eq⟩ := intermediate_value_Icc hb_gt.le
    (hΨ_cont.mono ((Icc_subset_Ioi_iff hb_gt.le).mpr ha_pos)) hIVT
  have htStar_pos : 0 < tStar := ha_pos.trans_le htStar_mem.1
  have hcont_rate : ContinuousOn (seqMaintRate xi lam cp cu) (Ioi 0) :=
    (continuousOn_const.add (continuousOn_const.mul
      (continuous_erlangCdf xi lam).continuousOn)).div
      (continuous_erlangTruncExp xi lam).continuousOn
      fun u hu ↦ (erlangTruncExp_pos hu).ne'
  have hmin_prop : ∀ t ∈ Ioi (0 : ℝ), t ≠ tStar →
      seqMaintRate xi lam cp cu tStar < seqMaintRate xi lam cp cu t := by
    intro t ht hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine strictAntiOn_of_deriv_neg (convex_Icc t tStar)
        (hcont_rate.mono (Icc_subset_Ioi_iff hlt.le |>.mpr ht)) ?_ ⟨le_rfl, hlt.le⟩
        ⟨hlt.le, le_rfl⟩ hlt
      intro u hu
      rw [interior_Icc] at hu
      have hu_pos : 0 < u := ht.trans hu.1
      rw [(hRate_deriv hu_pos).deriv]
      have hsurv : 0 < 1 - erlangCdf xi lam u := sub_pos.mpr (TauCeti.regularizedGamma_lt_one _ _)
      have hψ : Ψ u < 0 := htStar_eq ▸ hΨ_strictMono hu_pos htStar_pos hu.2
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hsurv hψ)
        (sq_pos_of_pos (erlangTruncExp_pos hu_pos))
    · refine strictMonoOn_of_deriv_pos (convex_Icc tStar t)
        (hcont_rate.mono (Icc_subset_Ioi_iff hgt.le |>.mpr htStar_pos)) ?_ ⟨le_rfl, hgt.le⟩
        ⟨hgt.le, le_rfl⟩ hgt
      intro u hu
      rw [interior_Icc] at hu
      have hu_pos : 0 < u := htStar_pos.trans hu.1
      rw [(hRate_deriv hu_pos).deriv]
      have hsurv : 0 < 1 - erlangCdf xi lam u := sub_pos.mpr (TauCeti.regularizedGamma_lt_one _ _)
      have hψ : 0 < Ψ u := htStar_eq ▸ hΨ_strictMono htStar_pos hu_pos hu.1
      exact div_pos (mul_pos hsurv hψ) (sq_pos_of_pos (erlangTruncExp_pos hu_pos))
  refine ⟨tStar, ⟨htStar_pos, hmin_prop⟩, fun t' ⟨ht'_pos, ht'_min⟩ ↦ ?_⟩
  by_contra hne
  exact absurd (ht'_min tStar htStar_pos (Ne.symm hne))
    (not_lt.mpr (le_of_lt (hmin_prop t' ht'_pos hne)))

end StaticAndSequentialBenchmarks

end Papers.arxiv_2308_07507
