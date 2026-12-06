module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "On the exact survival
   probability by setting discrete random variables in E. Sparre Andersen's model",
   arXiv:2306.16897, https://arxiv.org/abs/2306.16897, DOI:
   https://doi.org/10.3934/puqr.2023020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi

/-!
# Discrete-Time Risk Model and Integer Step Distributions

Foundations of the discrete-time renewal risk model with claim amounts `X_i` and
premium/inter-arrival incomes `c θ_i`: counting process `N(t)`, continuous-time risk process
`W(t)`, ultimate and finite-time survival probabilities `ultSurvProb` and `finSurvProb`,
integer-valued specializations `intSurvProb`, `intFinSurvProb`, step distribution `stepPmf` /
`stepCdf`, and two-point `Measure.infinitePi` helpers.

## Main declarations

- `countingProcess`, `riskProcess`, `ultSurvProb`, `finSurvProb`: continuous-time counting and
  risk processes together with discrete-skeleton ultimate and finite-time survival probabilities,
  continuity `tendsto_finSurvProb_atTop`, and the continuous-to-discrete equivalence
  `measureReal_riskProcess_pos_eq_ultSurvProb`.
- `intSurvProb`, `intFinSurvProb`, `stepPmf`, `stepCdf`: integer-valued survival probabilities
  and step laws, with `intSurvProb_eq_ultSurvProb` and `intFinSurvProb_eq_finSurvProb`.
- `twoPointNatPmf`: two-point discrete law helper for canonical `Measure.infinitePi` spaces.

## Source correspondence

All references are to `sn-article.tex`:
- Eqs. `(1)`–`(4)` (`countingProcess`, `riskProcess`, `ultSurvProb`, `finSurvProb`, `intSurvProb`,
  `intFinSurvProb`, `stepPmf`, `stepCdf`, and `measureReal_riskProcess_pos_eq_ultSurvProb`, with
  the standing renewal assumption `0 < θ_i` a.s. made explicit).

## Formalization Notes

None in this foundational module (finite-time recursion discrepancies are formalized in
`FiniteTimeRecursion.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16897

open Filter MeasureTheory Topology ProbabilityTheory
open scoped ENNReal MeasureTheory


/-! ### 1. Counting process, risk process, and survival probabilities -/

section RiskModel

variable {Ω : Type*}

/-- Counting process `N(t) = max {n ∈ ℕ | ∑_{i < n} θ_i ≤ t}` in `ℕ∞`, returning `⊤` when
infinitely many partial sums remain at most `t`. -/
@[expose, nolint defsWithUnderscore]
def countingProcess (θ : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∑ i ∈ Finset.range n, θ i ω ≤ t), (n : ℕ∞)

/-- Definitional expansion of `countingProcess`. -/
theorem countingProcess_def (θ : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    countingProcess θ t ω = ⨆ (n : ℕ) (_ : ∑ i ∈ Finset.range n, θ i ω ≤ t), (n : ℕ∞) :=
  rfl

private lemma monotone_sum_range_of_nonneg {θ : ℕ → Ω → ℝ} {ω : Ω} (hθ : ∀ k, 0 ≤ θ k ω) :
    Monotone fun n ↦ ∑ i ∈ Finset.range n, θ i ω :=
  monotone_nat_of_le_succ fun n ↦ by rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (hθ n)

/-- Partial sums of strictly positive inter-arrival times are strictly increasing. -/
theorem strictMono_sum_range_of_pos {θ : ℕ → Ω → ℝ} {ω : Ω} (hθ : ∀ k, 0 < θ k ω) :
    StrictMono fun n ↦ ∑ i ∈ Finset.range n, θ i ω :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [Finset.sum_range_succ]; exact lt_add_of_pos_right _ (hθ n)

/-- When inter-arrival times are nonnegative and `t < θ 0 ω`, no positive-index arrival has
occurred by time `t`, so `countingProcess θ t ω = 0`. -/
theorem countingProcess_eq_zero_of_lt {θ : ℕ → Ω → ℝ} {t : ℝ} {ω : Ω}
    (hθ : ∀ k, 0 ≤ θ k ω) (ht : t < θ 0 ω) : countingProcess θ t ω = 0 := by
  rw [countingProcess_def]
  refine le_antisymm (iSup₂_le fun n hn ↦ ?_) bot_le
  rcases n with _ | n
  · exact le_rfl
  · have h1 : θ 0 ω ≤ ∑ i ∈ Finset.range (n + 1), θ i ω := by
      simpa using monotone_sum_range_of_nonneg hθ (Nat.succ_le_succ (Nat.zero_le n))
    linarith

/-- When inter-arrival times are nonnegative with `0 < θ 0 ω`, the counting process vanishes for
every `t ≤ 0`. -/
theorem countingProcess_eq_zero_of_nonpos {θ : ℕ → Ω → ℝ} {t : ℝ} {ω : Ω}
    (hθ : ∀ k, 0 ≤ θ k ω) (h0 : 0 < θ 0 ω) (ht : t ≤ 0) : countingProcess θ t ω = 0 :=
  countingProcess_eq_zero_of_lt hθ (ht.trans_lt h0)

/-- For nonnegative inter-arrival times and `n ≥ 1`, `n ≤ countingProcess θ t ω` iff the `n`-th
arrival has occurred by time `t`. -/
theorem succ_natCast_le_countingProcess_iff {θ : ℕ → Ω → ℝ} {t : ℝ} {ω : Ω}
    (hθ : ∀ k, 0 ≤ θ k ω) {n : ℕ} :
    ((n + 1 : ℕ) : ℕ∞) ≤ countingProcess θ t ω ↔ ∑ i ∈ Finset.range (n + 1), θ i ω ≤ t := by
  rw [countingProcess_def]
  refine ⟨fun h ↦ by_contra fun ht ↦ ?_, fun h ↦
    le_iSup₂ (f := fun m (_ : ∑ i ∈ Finset.range m, θ i ω ≤ t) ↦ (m : ℕ∞)) (n + 1) h⟩
  push Not at ht
  have hle : (⨆ m : ℕ, ⨆ (_ : ∑ i ∈ Finset.range m, θ i ω ≤ t), (m : ℕ∞)) ≤ (n : ℕ∞) :=
    iSup₂_le fun m hm ↦ Nat.cast_le.mpr <| Nat.lt_succ_iff.mp <| by_contra fun hge ↦ by
      have := monotone_sum_range_of_nonneg hθ (not_lt.1 hge)
      linarith
  exact (h.trans hle).not_gt (Nat.cast_lt.mpr (Nat.lt_succ_self n))

/-- For nonnegative inter-arrival times and `0 ≤ t`, `n ≤ countingProcess θ t ω` iff the `n`-th
arrival has occurred by time `t`. -/
theorem natCast_le_countingProcess_iff {θ : ℕ → Ω → ℝ} {t : ℝ} {ω : Ω}
    (hθ : ∀ k, 0 ≤ θ k ω) (ht : 0 ≤ t) {n : ℕ} :
    (n : ℕ∞) ≤ countingProcess θ t ω ↔ ∑ i ∈ Finset.range n, θ i ω ≤ t := by
  cases n with
  | zero => simp [ht]
  | succ n => exact succ_natCast_le_countingProcess_iff hθ

/-- For nonnegative inter-arrival times and `0 ≤ t`, `countingProcess θ t ω = n` iff the `n`-th
arrival is at most `t` and the `(n + 1)`-st arrival is strictly after `t`. -/
theorem countingProcess_eq_natCast_iff {θ : ℕ → Ω → ℝ} {t : ℝ} {ω : Ω}
    (hθ : ∀ k, 0 ≤ θ k ω) (ht : 0 ≤ t) {n : ℕ} :
    countingProcess θ t ω = (n : ℕ∞) ↔
      ∑ i ∈ Finset.range n, θ i ω ≤ t ∧ t < ∑ i ∈ Finset.range (n + 1), θ i ω := by
  refine ⟨fun h ↦ ⟨(natCast_le_countingProcess_iff hθ ht).1 h.ge, not_le.1 fun hle ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ le_antisymm ?_ ((natCast_le_countingProcess_iff hθ ht).2 h₁)⟩
  · have hsucc := (succ_natCast_le_countingProcess_iff hθ).2 hle
    rw [h, Nat.cast_le] at hsucc; omega
  · rw [countingProcess_def]
    refine iSup₂_le fun m hm ↦ Nat.cast_le.mpr <| by_contra fun hgt ↦ ?_
    have := monotone_sum_range_of_nonneg hθ (not_le.1 hgt)
    linarith

/-- If the partial arrival times tend to infinity, the counting process is finite at every time
`t`. -/
theorem countingProcess_lt_top_of_tendsto {θ : ℕ → Ω → ℝ} {ω : Ω}
    (htend : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, θ i ω) atTop atTop) (t : ℝ) :
    countingProcess θ t ω < ⊤ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_gt_atTop t)
  rw [countingProcess_def]
  refine lt_of_le_of_lt (iSup₂_le fun m hm ↦ Nat.cast_le.mpr ?_) (WithTop.coe_lt_top N)
  exact by_contra fun hgt ↦ (hN m (not_le.1 hgt).le).not_ge hm

/-- For nonnegative inter-arrival times, the counting process is finite at every time `t` iff the
arrival times tend to infinity. -/
theorem countingProcess_lt_top_iff_tendsto {θ : ℕ → Ω → ℝ} {ω : Ω} (hθ : ∀ k, 0 ≤ θ k ω) :
    (∀ t : ℝ, countingProcess θ t ω < ⊤) ↔
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n, θ i ω) atTop atTop := by
  refine ⟨fun hfin ↦ tendsto_atTop_atTop_of_monotone (monotone_sum_range_of_nonneg hθ) fun t ↦ ?_,
    fun htend t ↦ countingProcess_lt_top_of_tendsto htend t⟩
  by_cases ht : 0 ≤ t
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (hfin t).ne
    exact ⟨n + 1, ((countingProcess_eq_natCast_iff hθ ht).1 hn.symm).2.le⟩
  · exact ⟨0, by simp; linarith⟩

/-- On a path where inter-arrival times are strictly positive and arrival sums diverge, at every
nonnegative time `t` the counting process takes an exact natural value `n` bracketing `t`. -/
theorem exists_countingProcess_eq_natCast {θ : ℕ → Ω → ℝ} {ω : Ω}
    (hθ : ∀ k, 0 < θ k ω)
    (htend : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, θ i ω) atTop atTop)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ n : ℕ, countingProcess θ t ω = (n : ℕ∞) ∧
      ∑ i ∈ Finset.range n, θ i ω ≤ t ∧ t < ∑ i ∈ Finset.range (n + 1), θ i ω := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (countingProcess_lt_top_of_tendsto htend t).ne
  have hiff := (countingProcess_eq_natCast_iff (fun k ↦ (hθ k).le) ht).1 hn.symm
  exact ⟨n, hn.symm, hiff.1, hiff.2⟩

/-- Almost-sure divergence of arrival sums for pairwise independent, identically distributed,
integrable inter-arrival times with strictly positive mean. -/
theorem ae_tendsto_sum_atTop [MeasurableSpace Ω] {P : Measure Ω} {θ : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (θ i) (θ j) P)
    (hident : ∀ n, IdentDistrib (θ n) (θ 0) P P)
    (hint : Integrable (θ 0) P) (hpos : 0 < ∫ ω, θ 0 ω ∂P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, θ i ω) atTop atTop := by
  filter_upwards [strong_law_ae_real θ hint (fun _ _ h ↦ hindep h) hident] with ω hω
  refine (hω.pos_mul_atTop hpos tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  field_simp [hn0]

/-- Almost-sure finiteness of `countingProcess θ t` simultaneously for all `t : ℝ`, for i.i.d.
integrable inter-arrival times with strictly positive mean. -/
theorem ae_countingProcess_lt_top [MeasurableSpace Ω] {P : Measure Ω} {θ : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (θ i) (θ j) P)
    (hident : ∀ n, IdentDistrib (θ n) (θ 0) P P)
    (hint : Integrable (θ 0) P) (hpos : 0 < ∫ ω, θ 0 ω ∂P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, countingProcess θ t ω < ⊤ := by
  filter_upwards [ae_tendsto_sum_atTop hindep hident hint hpos] with ω hω t
  exact countingProcess_lt_top_of_tendsto hω t

/-- Continuous-time risk process `W(t) = u + c t - ∑_{i < N(t)} X_i` for `t > 0` and `W(t) = u`
for `t ≤ 0`. -/
@[expose, nolint defsWithUnderscore]
def riskProcess (u c : ℝ) (X θ : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  if t ≤ 0 then u else u + c * t - ∑ i ∈ Finset.range (countingProcess θ t ω).toNat, X i ω

/-- Definitional expansion of `riskProcess`. -/
theorem riskProcess_def (u c : ℝ) (X θ : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    riskProcess u c X θ t ω =
      if t ≤ 0 then u else u + c * t - ∑ i ∈ Finset.range (countingProcess θ t ω).toNat, X i ω :=
  rfl

/-- At `t = 0`, the risk process equals the initial reserve `u`. -/
@[simp, grind =]
theorem riskProcess_zero (u c : ℝ) (X θ : ℕ → Ω → ℝ) (ω : Ω) :
    riskProcess u c X θ 0 ω = u := by simp [riskProcess_def]

/-- For `t ≤ 0`, the risk process equals `u`. -/
theorem riskProcess_of_nonpos (u c : ℝ) (X θ : ℕ → Ω → ℝ) {t : ℝ} (ht : t ≤ 0) (ω : Ω) :
    riskProcess u c X θ t ω = u := by simp [riskProcess_def, ht]

/-- For `0 < t`, `riskProcess u c X θ t ω = u + c * t - ∑_{i < N(t)} X_i`. -/
@[simp, grind =]
theorem riskProcess_of_pos (u c : ℝ) (X θ : ℕ → Ω → ℝ) {t : ℝ} (ht : 0 < t) (ω : Ω) :
    riskProcess u c X θ t ω =
      u + c * t - ∑ i ∈ Finset.range (countingProcess θ t ω).toNat, X i ω := by
  simp [riskProcess_def, not_le.2 ht]

/-- Ultimate-time discrete-skeleton survival probability
`P(∀ n ≥ 1, ∑_{i < n} (X_i - c θ_i) < u)`. -/
@[expose, nolint defsWithUnderscore]
def ultSurvProb [MeasurableSpace Ω] (P : Measure Ω) (X θ : ℕ → Ω → ℝ) (c u : ℝ) : ℝ :=
  P.real {ω | ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (X i ω - c * θ i ω) < u}

/-- Definitional expansion of `ultSurvProb`. -/
theorem ultSurvProb_def [MeasurableSpace Ω] (P : Measure Ω) (X θ : ℕ → Ω → ℝ) (c u : ℝ) :
    ultSurvProb P X θ c u =
      P.real {ω | ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (X i ω - c * θ i ω) < u} := rfl

/-- Finite-time discrete-skeleton survival probability
`P(∀ n ∈ [1, T], ∑_{i < n} (X_i - c θ_i) < u)`. -/
@[expose, nolint defsWithUnderscore]
def finSurvProb [MeasurableSpace Ω] (P : Measure Ω) (X θ : ℕ → Ω → ℝ) (c u : ℝ)
    (T : ℕ) : ℝ :=
  P.real {ω | ∀ n ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range n, (X i ω - c * θ i ω) < u}

/-- Definitional expansion of `finSurvProb`. -/
theorem finSurvProb_def [MeasurableSpace Ω] (P : Measure Ω) (X θ : ℕ → Ω → ℝ) (c u : ℝ) (T : ℕ) :
    finSurvProb P X θ c u T =
      P.real {ω | ∀ n ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range n, (X i ω - c * θ i ω) < u} := rfl

/-- Ultimate-time survival probability is nonnegative. -/
theorem ultSurvProb_nonneg [MeasurableSpace Ω] (P : Measure Ω) (X θ : ℕ → Ω → ℝ) (c u : ℝ) :
    0 ≤ ultSurvProb P X θ c u := measureReal_nonneg

/-- Ultimate-time survival probability is at most `1`. -/
theorem ultSurvProb_le_one [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X θ : ℕ → Ω → ℝ) (c u : ℝ) : ultSurvProb P X θ c u ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Ultimate-time survival probability is monotone in the initial reserve `u`. -/
theorem ultSurvProb_mono [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X θ : ℕ → Ω → ℝ) (c : ℝ) : Monotone fun u ↦ ultSurvProb P X θ c u := fun _ _ huv ↦
  measureReal_mono fun _ hω n ↦ (hω n).trans_le huv

/-- At horizon `T = 0`, the finite-time survival probability equals `1`. -/
@[simp, grind =]
theorem finSurvProb_zero [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X θ : ℕ → Ω → ℝ) (c u : ℝ) : finSurvProb P X θ c u 0 = 1 := by simp [finSurvProb_def]

/-- Finite-time survival probability is nonnegative. -/
theorem finSurvProb_nonneg [MeasurableSpace Ω] (P : Measure Ω) (X θ : ℕ → Ω → ℝ) (c u : ℝ)
    (T : ℕ) : 0 ≤ finSurvProb P X θ c u T := measureReal_nonneg

/-- Finite-time survival probability is at most `1`. -/
theorem finSurvProb_le_one [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X θ : ℕ → Ω → ℝ) (c u : ℝ) (T : ℕ) : finSurvProb P X θ c u T ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Finite-time survival probability is monotone in the initial reserve `u`. -/
theorem finSurvProb_mono [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X θ : ℕ → Ω → ℝ) (c : ℝ) (T : ℕ) : Monotone fun u ↦ finSurvProb P X θ c u T :=
  fun _ _ huv ↦ measureReal_mono fun _ hω n hn ↦ (hω n hn).trans_le huv

/-- Finite-time survival probability is antitone in the horizon `T`. -/
theorem finSurvProb_antitone [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X θ : ℕ → Ω → ℝ) (c u : ℝ) : Antitone (finSurvProb P X θ c u) := fun _ _ hT ↦
  measureReal_mono fun _ hω n hn ↦ hω n (Finset.Icc_subset_Icc_right hT hn)

/-- Ultimate-time survival probability is bounded above by every finite-time survival
probability. -/
theorem ultSurvProb_le_finSurvProb [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X θ : ℕ → Ω → ℝ) (c u : ℝ) (T : ℕ) :
    ultSurvProb P X θ c u ≤ finSurvProb P X θ c u T := by
  refine measureReal_mono fun ω hω n hn ↦ ?_
  simpa only [Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1] using hω (n - 1)

private lemma nullMeasurableSet_finSurvEvent [MeasurableSpace Ω] {P : Measure Ω}
    {X θ : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (hθ : ∀ i, AEMeasurable (θ i) P)
    (c u : ℝ) (T : ℕ) :
    NullMeasurableSet
      {ω | ∀ n ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range n, (X i ω - c * θ i ω) < u} P := by
  have heq : {ω | ∀ n ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range n, (X i ω - c * θ i ω) < u} =
      ⋂ n ∈ Finset.Icc 1 T, {ω | ∑ i ∈ Finset.range n, (X i ω - c * θ i ω) < u} := by ext; simp
  rw [heq]
  exact Finset.nullMeasurableSet_biInter _ fun n _ ↦
    (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX i).sub ((hθ i).const_mul c)).nullMeasurable
      measurableSet_Iio

/-- Continuity from above of the finite-time survival probability as `T → ∞`. -/
theorem tendsto_finSurvProb_atTop [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {X θ : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (hθ : ∀ i, AEMeasurable (θ i) P)
    (c u : ℝ) : Tendsto (finSurvProb P X θ c u) atTop (𝓝 (ultSurvProb P X θ c u)) := by
  let A : ℕ → Set Ω := fun T ↦
    {ω | ∀ n ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range n, (X i ω - c * θ i ω) < u}
  have hAnti : Antitone A := fun _ _ h _ hω n hn ↦ hω n (Finset.Icc_subset_Icc_right h hn)
  have hInter : ⋂ T : ℕ, A T =
      {ω | ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (X i ω - c * θ i ω) < u} := by
    ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_Icc, A]
    exact ⟨fun h n ↦ h (n + 1) (n + 1) ⟨Nat.le_add_left 1 n, le_rfl⟩,
      fun h T n hn ↦ by simpa only [Nat.sub_add_cancel hn.1] using h (n - 1)⟩
  have hP := tendsto_measure_iInter_atTop (nullMeasurableSet_finSurvEvent hX hθ c u) hAnti
    ⟨0, measure_ne_top P _⟩
  rw [hInter] at hP
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hP

/-- Pointwise equivalence between continuous-time positivity of the risk process `W(t) > 0` for
all `t > 0` and discrete-skeleton survival `∑_{i ≤ n} (X_i - c θ_i) < u` for all `n`. -/
theorem forall_riskProcess_pos_iff {u c : ℝ} {X θ : ℕ → Ω → ℝ} {ω : Ω}
    (hu : 0 ≤ u) (hc : 0 < c) (hX : ∀ i, 0 ≤ X i ω) (hθ : ∀ i, 0 < θ i ω)
    (htend : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, θ i ω) atTop atTop) :
    (∀ t : ℝ, 0 < t → 0 < riskProcess u c X θ t ω) ↔
      (∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (X i ω - c * θ i ω) < u) := by
  have hθ0 : ∀ k, 0 ≤ θ k ω := fun k ↦ (hθ k).le
  refine ⟨fun hW n ↦ ?_, fun hS t ht_pos ↦ ?_⟩
  · let t : ℝ := ∑ i ∈ Finset.range (n + 1), θ i ω
    have ht_pos : 0 < t := (hθ 0).trans_le <| by
      simpa using monotone_sum_range_of_nonneg hθ0 (Nat.succ_le_succ (Nat.zero_le n))
    have hWt := hW t ht_pos
    rw [riskProcess_of_pos _ _ _ _ ht_pos] at hWt
    obtain ⟨m, hm_eq, _, _⟩ := exists_countingProcess_eq_natCast hθ htend ht_pos.le
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ countingProcess θ t ω :=
      (succ_natCast_le_countingProcess_iff hθ0).2 le_rfl
    rw [hm_eq, Nat.cast_le] at hle
    have htoNat : (countingProcess θ t ω).toNat = m := by simp [hm_eq]
    rw [htoNat] at hWt
    have hXsum : ∑ i ∈ Finset.range (n + 1), X i ω ≤ ∑ i ∈ Finset.range m, X i ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun i _ _ ↦ hX i
    have hsplit : ∑ i ∈ Finset.range (n + 1), (X i ω - c * θ i ω) =
        (∑ i ∈ Finset.range (n + 1), X i ω) - c * t := by
      simp [t, Finset.sum_sub_distrib, Finset.mul_sum]
    linarith
  · rw [riskProcess_of_pos _ _ _ _ ht_pos]
    obtain ⟨m, hm_eq, hm_le, _⟩ := exists_countingProcess_eq_natCast hθ htend ht_pos.le
    have htoNat : (countingProcess θ t ω).toNat = m := by simp [hm_eq]
    rw [htoNat]
    cases m with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_zero]; nlinarith
    | succ k =>
      have hk := hS k
      have hsplit : ∑ i ∈ Finset.range (k + 1), (X i ω - c * θ i ω) =
          (∑ i ∈ Finset.range (k + 1), X i ω) - c * ∑ i ∈ Finset.range (k + 1), θ i ω := by
        simp [Finset.sum_sub_distrib, Finset.mul_sum]
      rw [hsplit] at hk
      have hct : c * ∑ i ∈ Finset.range (k + 1), θ i ω ≤ c * t :=
        mul_le_mul_of_nonneg_left hm_le hc.le
      linarith

/-- Continuous-to-discrete survival probability equivalence under
nonnegative claims, strictly positive inter-arrival times, and a.s. divergent arrival sums,
`P(∀ t > 0, W(t) > 0) = ultSurvProb P X θ c u`. -/
theorem measureReal_riskProcess_pos_eq_ultSurvProb [MeasurableSpace Ω] {P : Measure Ω}
    {u c : ℝ} {X θ : ℕ → Ω → ℝ} (hu : 0 ≤ u) (hc : 0 < c)
    (hX : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω) (hθ : ∀ i, ∀ᵐ ω ∂P, 0 < θ i ω)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, θ i ω) atTop atTop) :
    P.real {ω | ∀ t : ℝ, 0 < t → 0 < riskProcess u c X θ t ω} = ultSurvProb P X θ c u := by
  rw [ultSurvProb_def]
  refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [ae_all_iff.2 hX, ae_all_iff.2 hθ, htend] with ω hXω hθω hω
  exact forall_riskProcess_pos_iff hu hc hXω hθω hω

/-- Variant of `measureReal_riskProcess_pos_eq_ultSurvProb` deriving arrival-time divergence from
i.i.d. integrable inter-arrival times. -/
theorem measureReal_riskProcess_pos_eq_ultSurvProb_of_iid [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u c : ℝ} {X θ : ℕ → Ω → ℝ} (hu : 0 ≤ u) (hc : 0 < c)
    (hX : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω) (hθ : ∀ i, ∀ᵐ ω ∂P, 0 < θ i ω)
    (hindep : Pairwise fun i j ↦ IndepFun (θ i) (θ j) P)
    (hident : ∀ n, IdentDistrib (θ n) (θ 0) P P) (hint : Integrable (θ 0) P) :
    P.real {ω | ∀ t : ℝ, 0 < t → 0 < riskProcess u c X θ t ω} = ultSurvProb P X θ c u := by
  have hnonneg : 0 ≤ᵐ[P] θ 0 := (hθ 0).mono fun _ h ↦ h.le
  have hpos_int : 0 < ∫ ω, θ 0 ω ∂P := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) fun heq ↦ ?_
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).1 heq.symm
    obtain ⟨_, hlt, hz0⟩ := (Filter.Eventually.and (hθ 0) hz).exists
    exact hlt.ne' hz0
  exact measureReal_riskProcess_pos_eq_ultSurvProb hu hc hX hθ
    (ae_tendsto_sum_atTop hindep hident hint hpos_int)

end RiskModel

/-! ### 1b. Integer-valued risk model, step distribution, and law invariance -/

section IntegerRiskModel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Ultimate-time survival probability for integer-valued claims `X` and integer premium steps
`Y = c θ`. -/
@[expose, nolint defsWithUnderscore]
def intSurvProb (P : Measure Ω) (X Y : ℕ → Ω → ℕ) (u : ℕ) : ℝ :=
  P.real {ω | ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), ((X i ω : ℤ) - (Y i ω : ℤ)) < (u : ℤ)}

/-- Definitional expansion of `intSurvProb`. -/
theorem intSurvProb_def (P : Measure Ω) (X Y : ℕ → Ω → ℕ) (u : ℕ) :
    intSurvProb P X Y u =
      P.real {ω | ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), ((X i ω : ℤ) - (Y i ω : ℤ)) < (u : ℤ)} :=
  rfl

/-- Finite-time survival probability for integer-valued claims `X` and integer premium steps
`Y = c θ`. -/
@[expose, nolint defsWithUnderscore]
def intFinSurvProb (P : Measure Ω) (X Y : ℕ → Ω → ℕ) (u T : ℕ) : ℝ :=
  P.real {ω | ∀ n ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range n, ((X i ω : ℤ) - (Y i ω : ℤ)) < (u : ℤ)}

/-- Definitional expansion of `intFinSurvProb`. -/
theorem intFinSurvProb_def (P : Measure Ω) (X Y : ℕ → Ω → ℕ) (u T : ℕ) :
    intFinSurvProb P X Y u T =
      P.real
        {ω | ∀ n ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range n, ((X i ω : ℤ) - (Y i ω : ℤ)) < (u : ℤ)} :=
  rfl

/-- Integer-step ultimate survival probability equals `ultSurvProb` for the cast sequences with
`c = 1`. -/
theorem intSurvProb_eq_ultSurvProb (P : Measure Ω) (X Y : ℕ → Ω → ℕ) (u : ℕ) :
    intSurvProb P X Y u =
      ultSurvProb P (fun n ω ↦ (X n ω : ℝ)) (fun n ω ↦ (Y n ω : ℝ)) 1 (u : ℝ) := by
  rw [intSurvProb_def, ultSurvProb_def]
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, one_mul]
  exact forall_congr' fun n ↦ by norm_cast

/-- Integer-step ultimate survival probability equals `ultSurvProb` whenever `c * θ_i = Y_i` a.s. -/
theorem intSurvProb_eq_ultSurvProb_of_ae_eq (P : Measure Ω) {X Y : ℕ → Ω → ℕ}
    {θ : ℕ → Ω → ℝ} {c : ℝ} (hY : ∀ i, ∀ᵐ ω ∂P, c * θ i ω = (Y i ω : ℝ)) (u : ℕ) :
    intSurvProb P X Y u = ultSurvProb P (fun n ω ↦ (X n ω : ℝ)) θ c (u : ℝ) := by
  rw [intSurvProb_def, ultSurvProb_def]
  refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [ae_all_iff.2 hY] with ω hω
  exact forall_congr' fun n ↦ by
    have hsum : ∑ i ∈ Finset.range (n + 1), ((X i ω : ℝ) - c * θ i ω) =
        ∑ i ∈ Finset.range (n + 1), ((X i ω : ℝ) - (Y i ω : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hω i]
    rw [hsum]; norm_cast

/-- Integer-step finite-time survival probability equals `finSurvProb` for the cast sequences with
`c = 1`. -/
theorem intFinSurvProb_eq_finSurvProb (P : Measure Ω) (X Y : ℕ → Ω → ℕ) (u T : ℕ) :
    intFinSurvProb P X Y u T =
      finSurvProb P (fun n ω ↦ (X n ω : ℝ)) (fun n ω ↦ (Y n ω : ℝ)) 1 (u : ℝ) T := by
  rw [intFinSurvProb_def, finSurvProb_def]
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, one_mul]
  exact forall₂_congr fun n _ ↦ by norm_cast

/-- Integer-step finite-time survival probability equals `finSurvProb` whenever `c * θ_i = Y_i`
a.s. -/
theorem intFinSurvProb_eq_finSurvProb_of_ae_eq (P : Measure Ω) {X Y : ℕ → Ω → ℕ}
    {θ : ℕ → Ω → ℝ} {c : ℝ} (hY : ∀ i, ∀ᵐ ω ∂P, c * θ i ω = (Y i ω : ℝ)) (u T : ℕ) :
    intFinSurvProb P X Y u T = finSurvProb P (fun n ω ↦ (X n ω : ℝ)) θ c (u : ℝ) T := by
  rw [intFinSurvProb_def, finSurvProb_def]
  refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [ae_all_iff.2 hY] with ω hω
  exact forall₂_congr fun n _ ↦ by
    have hsum : ∑ i ∈ Finset.range n, ((X i ω : ℝ) - c * θ i ω) =
        ∑ i ∈ Finset.range n, ((X i ω : ℝ) - (Y i ω : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hω i]
    rw [hsum]; norm_cast

/-- Integer ultimate-time survival probability is nonnegative. -/
theorem intSurvProb_nonneg (P : Measure Ω) (X Y : ℕ → Ω → ℕ) (u : ℕ) :
    0 ≤ intSurvProb P X Y u := measureReal_nonneg

/-- Integer ultimate-time survival probability is at most `1`. -/
theorem intSurvProb_le_one (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℕ → Ω → ℕ) (u : ℕ) :
    intSurvProb P X Y u ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Integer ultimate-time survival probability is monotone in `u`. -/
theorem intSurvProb_mono (P : Measure Ω) [IsFiniteMeasure P] (X Y : ℕ → Ω → ℕ) :
    Monotone (intSurvProb P X Y) := fun _ _ huv ↦ by
  rw [intSurvProb_eq_ultSurvProb, intSurvProb_eq_ultSurvProb]
  exact ultSurvProb_mono P _ _ _ (Nat.cast_le.2 huv)

/-- At horizon `T = 0`, the integer finite-time survival probability equals `1`. -/
@[simp, grind =]
theorem intFinSurvProb_zero (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℕ → Ω → ℕ)
    (u : ℕ) : intFinSurvProb P X Y u 0 = 1 := by simp [intFinSurvProb_def]

/-- Integer finite-time survival probability is nonnegative. -/
theorem intFinSurvProb_nonneg (P : Measure Ω) (X Y : ℕ → Ω → ℕ) (u T : ℕ) :
    0 ≤ intFinSurvProb P X Y u T := measureReal_nonneg

/-- Integer finite-time survival probability is at most `1`. -/
theorem intFinSurvProb_le_one (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℕ → Ω → ℕ)
    (u T : ℕ) : intFinSurvProb P X Y u T ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Integer finite-time survival probability is monotone in `u`. -/
theorem intFinSurvProb_mono (P : Measure Ω) [IsFiniteMeasure P] (X Y : ℕ → Ω → ℕ) (T : ℕ) :
    Monotone (fun u ↦ intFinSurvProb P X Y u T) := fun _ _ huv ↦ by
  dsimp only; rw [intFinSurvProb_eq_finSurvProb, intFinSurvProb_eq_finSurvProb]
  exact finSurvProb_mono P _ _ _ T (Nat.cast_le.2 huv)

/-- Integer finite-time survival probability is antitone in `T`. -/
theorem intFinSurvProb_antitone (P : Measure Ω) [IsFiniteMeasure P] (X Y : ℕ → Ω → ℕ)
    (u : ℕ) : Antitone (intFinSurvProb P X Y u) := fun _ _ hT ↦ by
  rw [intFinSurvProb_eq_finSurvProb, intFinSurvProb_eq_finSurvProb]
  exact finSurvProb_antitone P _ _ _ _ hT

/-- Integer ultimate survival probability is bounded by every integer finite-time survival
probability. -/
theorem intSurvProb_le_intFinSurvProb (P : Measure Ω) [IsFiniteMeasure P] (X Y : ℕ → Ω → ℕ)
    (u T : ℕ) : intSurvProb P X Y u ≤ intFinSurvProb P X Y u T := by
  rw [intSurvProb_eq_ultSurvProb, intFinSurvProb_eq_finSurvProb]
  exact ultSurvProb_le_finSurvProb P _ _ _ _ T

/-- Continuity from above of the integer finite-time survival probability as `T → ∞`. -/
theorem tendsto_intFinSurvProb_atTop (P : Measure Ω) [IsFiniteMeasure P] {X Y : ℕ → Ω → ℕ}
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P) (u : ℕ) :
    Tendsto (intFinSurvProb P X Y u) atTop (𝓝 (intSurvProb P X Y u)) := by
  have heq : intFinSurvProb P X Y u =
      finSurvProb P (fun n ω ↦ (X n ω : ℝ)) (fun n ω ↦ (Y n ω : ℝ)) 1 (u : ℝ) :=
    funext fun T ↦ intFinSurvProb_eq_finSurvProb P X Y u T
  have hm : Measurable (fun n : ℕ ↦ (n : ℝ)) := measurable_of_countable _
  rw [heq, intSurvProb_eq_ultSurvProb]
  exact tendsto_finSurvProb_atTop P (fun i ↦ hm.comp_aemeasurable (hX i))
    (fun i ↦ hm.comp_aemeasurable (hY i)) 1 (u : ℝ)

/-- Point mass `P((X : ℤ) - (Y : ℤ) = j)` of the integer step `X - Y`. -/
@[expose, nolint defsWithUnderscore]
def stepPmf (P : Measure Ω) (X Y : Ω → ℕ) (j : ℤ) : ℝ :=
  P.real {ω | (X ω : ℤ) - (Y ω : ℤ) = j}

/-- Definitional expansion of `stepPmf`. -/
theorem stepPmf_def (P : Measure Ω) (X Y : Ω → ℕ) (j : ℤ) :
    stepPmf P X Y j = P.real {ω | (X ω : ℤ) - (Y ω : ℤ) = j} := rfl

/-- Cumulative distribution `P((X : ℤ) - (Y : ℤ) ≤ j)` of the integer step `X - Y`. -/
@[expose, nolint defsWithUnderscore]
def stepCdf (P : Measure Ω) (X Y : Ω → ℕ) (j : ℤ) : ℝ :=
  P.real {ω | (X ω : ℤ) - (Y ω : ℤ) ≤ j}

/-- Definitional expansion of `stepCdf`. -/
theorem stepCdf_def (P : Measure Ω) (X Y : Ω → ℕ) (j : ℤ) :
    stepCdf P X Y j = P.real {ω | (X ω : ℤ) - (Y ω : ℤ) ≤ j} := rfl

/-- Step point masses are nonnegative. -/
theorem stepPmf_nonneg (P : Measure Ω) (X Y : Ω → ℕ) (j : ℤ) : 0 ≤ stepPmf P X Y j :=
  measureReal_nonneg

/-- Step point masses are at most `1`. -/
theorem stepPmf_le_one (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℕ) (j : ℤ) :
    stepPmf P X Y j ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Step cdf values are nonnegative. -/
theorem stepCdf_nonneg (P : Measure Ω) (X Y : Ω → ℕ) (j : ℤ) : 0 ≤ stepCdf P X Y j :=
  measureReal_nonneg

/-- Step cdf values are at most `1`. -/
theorem stepCdf_le_one (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℕ) (j : ℤ) :
    stepCdf P X Y j ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- The step cdf is monotone in `j`. -/
theorem stepCdf_mono (P : Measure Ω) [IsFiniteMeasure P] (X Y : Ω → ℕ) :
    Monotone (stepCdf P X Y) := fun _ _ hab ↦ measureReal_mono fun _ hω ↦ hω.trans hab

/-- When `Y ≤ m` a.s., the step mass vanishes strictly below `-m`. -/
theorem stepPmf_eq_zero_of_lt {P : Measure Ω} {X Y : Ω → ℕ} {m : ℕ}
    (hm : ∀ᵐ ω ∂P, Y ω ≤ m) {j : ℤ} (hj : j < -(m : ℤ)) : stepPmf P X Y j = 0 := by
  have h0 : P {ω | (X ω : ℤ) - (Y ω : ℤ) = j} = 0 :=
    measure_mono_null (fun ω (hω : (X ω : ℤ) - (Y ω : ℤ) = j) ↦ by intro hYm; omega) (ae_iff.1 hm)
  rw [stepPmf_def, measureReal_def, h0, ENNReal.toReal_zero]

/-- When `Y ≤ m` a.s., the step cdf vanishes strictly below `-m`. -/
theorem stepCdf_eq_zero_of_lt {P : Measure Ω} {X Y : Ω → ℕ} {m : ℕ}
    (hm : ∀ᵐ ω ∂P, Y ω ≤ m) {j : ℤ} (hj : j < -(m : ℤ)) : stepCdf P X Y j = 0 := by
  have h0 : P {ω | (X ω : ℤ) - (Y ω : ℤ) ≤ j} = 0 :=
    measure_mono_null (fun ω (hω : (X ω : ℤ) - (Y ω : ℤ) ≤ j) ↦ by intro hYm; omega) (ae_iff.1 hm)
  rw [stepCdf_def, measureReal_def, h0, ENNReal.toReal_zero]

private lemma nullMeasurableSet_stepEq {P : Measure Ω} {X Y : Ω → ℕ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (k : ℤ) :
    NullMeasurableSet {ω | (X ω : ℤ) - (Y ω : ℤ) = k} P :=
  ((measurable_of_countable (fun n : ℕ ↦ (n : ℤ))).comp_aemeasurable hX |>.sub
    ((measurable_of_countable (fun n : ℕ ↦ (n : ℤ))).comp_aemeasurable hY)).nullMeasurable
      (measurableSet_singleton k)

/-- Summability of the integer step point masses `stepPmf P X Y`. -/
theorem summable_stepPmf {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℕ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) : Summable (stepPmf P X Y) := by
  have hdisj : Pairwise fun i j ↦
      Disjoint {ω | (X ω : ℤ) - (Y ω : ℤ) = i} {ω | (X ω : ℤ) - (Y ω : ℤ) = j} :=
    fun _ _ hij ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ hij (h1.symm.trans h2)
  have hsum : (∑' j : ℤ, P {ω | (X ω : ℤ) - (Y ω : ℤ) = j}) ≠ ⊤ := by
    rw [← measure_iUnion₀ hdisj.aedisjoint (nullMeasurableSet_stepEq hX hY)]
    exact measure_ne_top P _
  exact ENNReal.summable_toReal hsum

/-- Total mass of the integer step point masses equals `1`. -/
theorem tsum_stepPmf {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℕ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) : ∑' j : ℤ, stepPmf P X Y j = 1 := by
  have hdisj : Pairwise fun i j ↦
      Disjoint {ω | (X ω : ℤ) - (Y ω : ℤ) = i} {ω | (X ω : ℤ) - (Y ω : ℤ) = j} :=
    fun _ _ hij ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ hij (h1.symm.trans h2)
  have hU : (⋃ j : ℤ, {ω | (X ω : ℤ) - (Y ω : ℤ) = j}) = Set.univ := by ext ω; simp
  have hsum : ∑' j : ℤ, P {ω | (X ω : ℤ) - (Y ω : ℤ) = j} = 1 := by
    rw [← measure_iUnion₀ hdisj.aedisjoint (nullMeasurableSet_stepEq hX hY), hU, measure_univ]
  rw [← ENNReal.toReal_one, ← hsum,
    ENNReal.tsum_toReal_eq (fun j ↦ measure_ne_top P {ω | (X ω : ℤ) - (Y ω : ℤ) = j})]
  rfl

/-- When `Y ≤ m` a.s., the step cdf is the finite sum of `stepPmf` over `[-m, j]`. -/
theorem stepCdf_eq_sum_stepPmf {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℕ} {m : ℕ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hm : ∀ᵐ ω ∂P, Y ω ≤ m) (j : ℤ) :
    stepCdf P X Y j = ∑ k ∈ Finset.Icc (-(m : ℤ)) j, stepPmf P X Y k := by
  let A : ℤ → Set Ω := fun k ↦ {ω | (X ω : ℤ) - (Y ω : ℤ) = k}
  have hU : {ω | (X ω : ℤ) - (Y ω : ℤ) ≤ j} =ᵐ[P] ⋃ k ∈ Finset.Icc (-(m : ℤ)) j, A k := by
    rw [eventuallyEqSet_iff]
    filter_upwards [hm] with ω hYm
    simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop, A, Set.mem_ofPred_eq]
    exact ⟨fun hle ↦ ⟨(X ω : ℤ) - (Y ω : ℤ), ⟨by omega, hle⟩, rfl⟩,
      fun ⟨_, ⟨_, hkj⟩, hk⟩ ↦ hk ▸ hkj⟩
  have hdisj : Set.Pairwise (Finset.Icc (-(m : ℤ)) j : Set ℤ) fun a b ↦ AEDisjoint P (A a) (A b) :=
    fun _ _ _ _ hab ↦ (Set.disjoint_left.2 fun _ h1 h2 ↦ by
      simp only [A, Set.mem_ofPred_eq] at h1 h2
      exact hab (h1.symm.trans h2)).aedisjoint
  rw [stepCdf_def, measureReal_congr hU, measureReal_def,
    measure_biUnion_finset₀ hdisj (fun k _ ↦ nullMeasurableSet_stepEq hX hY k),
    ENNReal.toReal_sum (fun k _ ↦ measure_ne_top P (A k))]
  rfl

/-- The step cdf equals the infinite sum of `stepPmf` over `k ≤ j`. -/
theorem stepCdf_eq_tsum_stepPmf {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℕ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (j : ℤ) :
    stepCdf P X Y j = ∑' k : ℕ, stepPmf P X Y (j - (k : ℤ)) := by
  let A : ℕ → Set Ω := fun k ↦ {ω | (X ω : ℤ) - (Y ω : ℤ) = j - (k : ℤ)}
  have hU : {ω | (X ω : ℤ) - (Y ω : ℤ) ≤ j} = ⋃ k : ℕ, A k := by
    ext ω
    simp only [Set.mem_iUnion, A, Set.mem_ofPred_eq]
    exact ⟨fun hle ↦ ⟨(j - ((X ω : ℤ) - (Y ω : ℤ))).toNat, by omega⟩, fun ⟨k, hk⟩ ↦ by omega⟩
  have hdisj : Pairwise fun a b ↦ Disjoint (A a) (A b) := fun a b hab ↦
    Set.disjoint_left.2 fun _ h1 h2 ↦ by
      simp only [A, Set.mem_ofPred_eq] at h1 h2
      exact hab (by omega)
  rw [stepCdf_def, hU, measureReal_def,
    measure_iUnion₀ hdisj.aedisjoint (fun k ↦ nullMeasurableSet_stepEq hX hY _),
    ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top P (A k))]
  rfl


end IntegerRiskModel

/-! ### 2. Auxiliary two-point discrete laws on `Measure.infinitePi` -/

section TwoPointLaw

/-- Two-point probability mass function on `ℕ` supported on `{a, b}` with weights `p, q`. -/
@[expose, nolint defsWithUnderscore]
def twoPointNatPmf (a b : ℕ) (hab : a ≠ b) (p q : ℝ≥0∞) (hpq : p + q = 1) :
    PMF ℕ :=
  PMF.ofFinset (fun k ↦ if k = a then p else if k = b then q else 0) {a, b}
    (by simp [Finset.sum_pair hab, hab.symm, hpq])
    (fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2])

/-- Evaluation formula for `twoPointNatPmf`. -/
@[simp]
theorem twoPointNatPmf_apply (a b : ℕ) (hab : a ≠ b) (p q : ℝ≥0∞) (hpq : p + q = 1) (k : ℕ) :
    twoPointNatPmf a b hab p q hpq k = if k = a then p else if k = b then q else 0 :=
  rfl

/-- Measure representation of `twoPointNatPmf`. -/
theorem twoPointNatPmf_toMeasure {a b : ℕ} (hab : a ≠ b) {p q : ℝ≥0∞} (hpq : p + q = 1) :
    (twoPointNatPmf a b hab p q hpq).toMeasure = p • Measure.dirac a + q • Measure.dirac b := by
  ext s hs
  rw [PMF.toMeasure_apply _ hs, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  have hts : (∑' x : ℕ, s.indicator (twoPointNatPmf a b hab p q hpq) x) =
      ∑ x ∈ ({a, b} : Finset ℕ), s.indicator (twoPointNatPmf a b hab p q hpq) x := by
    refine tsum_eq_sum fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2]
  rw [hts, Finset.sum_pair hab]
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;>
    simp [hab.symm, ha, hb, smul_eq_mul]

/-- Almost sure two-point support along every coordinate of an i.i.d. product measure. -/
theorem ae_mem_twoPoint_infinitePi {a b : ℕ} (hab : a ≠ b) {p q : ℝ≥0∞} (hpq : p + q = 1)
    (k : ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (twoPointNatPmf a b hab p q hpq).toMeasure),
      ω k = a ∨ ω k = b := by
  rw [ae_iff]
  have hsub : {ω : ℕ → ℕ | ¬ (ω k = a ∨ ω k = b)} = (fun ω : ℕ → ℕ ↦ ω k) ⁻¹' {a, b}ᶜ := by
    ext ω; simp [not_or]
  have hmc : MeasurableSet ({a, b} : Set ℕ)ᶜ :=
    (measurableSet_singleton a |>.union (measurableSet_singleton b)).compl
  rw [hsub, ← Measure.map_apply (measurable_pi_apply k) hmc, Measure.infinitePi_map_eval,
    PMF.toMeasure_apply_eq_zero_iff _ hmc, Set.disjoint_iff_inter_eq_empty,
    Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hx_supp, hx_not⟩
  simp only [PMF.mem_support_iff, twoPointNatPmf_apply, Set.mem_compl_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx_supp hx_not
  simp [hx_not.1, hx_not.2] at hx_supp

/-- Pushforward of the 0-th coordinate under `twoPointNatPmf` product measure. -/
theorem twoPointNatPmf_map_eval0 {a b : ℕ} (hab : a ≠ b) {p q : ℝ≥0∞} (hpq : p + q = 1)
    {f : ℕ → ℝ} (hf : Measurable f) :
    (Measure.infinitePi fun _ : ℕ ↦ (twoPointNatPmf a b hab p q hpq).toMeasure).map
      (fun ω ↦ f (ω 0)) = p • Measure.dirac (f a) + q • Measure.dirac (f b) := by
  change (Measure.infinitePi fun _ : ℕ ↦ (twoPointNatPmf a b hab p q hpq).toMeasure).map
      (f ∘ fun ω ↦ ω 0) = _
  rw [← Measure.map_map hf (measurable_pi_apply 0), Measure.infinitePi_map_eval,
    twoPointNatPmf_toMeasure hab hpq, Measure.map_add _ _ hf, Measure.map_smul, Measure.map_smul]
  · simp [hf]
  · exact hf.aemeasurable
  · exact hf.aemeasurable

/-- Coordinate-singleton real probabilities under `twoPointNatPmf` product measure. -/
theorem twoPointNatPmf_eval0_real {a b : ℕ} (hab : a ≠ b) {p q : ℝ≥0∞} (hpq : p + q = 1)
    (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ (twoPointNatPmf a b hab p q hpq).toMeasure).real
      {ω | ω k = a} = p.toReal ∧
    (Measure.infinitePi fun _ : ℕ ↦ (twoPointNatPmf a b hab p q hpq).toMeasure).real
      {ω | ω k = b} = q.toReal := by
  constructor <;>
  · rw [measureReal_def]
    change ((Measure.infinitePi fun _ : ℕ ↦ (twoPointNatPmf a b hab p q hpq).toMeasure)
      ((fun ω : ℕ → ℕ ↦ ω k) ⁻¹' {_})).toReal = _
    rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton _),
      Measure.infinitePi_map_eval, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [hab.symm]

/-- Integrability and exact expectation of the 0-th coordinate for `twoPointNatPmf`. -/
theorem twoPointNatPmf_integral_cast {a b : ℕ} (hab : a ≠ b) {p q : ℝ≥0∞}
    (hpq : p + q = 1) :
    let P := Measure.infinitePi fun _ : ℕ ↦ (twoPointNatPmf a b hab p q hpq).toMeasure
    Integrable (fun ω : ℕ → ℕ ↦ (ω 0 : ℝ)) P ∧
      ∫ ω : ℕ → ℕ, (ω 0 : ℝ) ∂P = p.toReal * a + q.toReal * b := by
  have hp : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hpq ▸ le_self_add)
  have hq : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hpq ▸ le_add_self)
  let P := Measure.infinitePi fun _ : ℕ ↦ (twoPointNatPmf a b hab p q hpq).toMeasure
  have hm : Measurable (fun n : ℕ ↦ (n : ℝ)) := measurable_of_countable _
  have hint : Integrable (fun ω : ℕ → ℕ ↦ (ω 0 : ℝ)) P := by
    refine (integrable_const ((max a b : ℕ) : ℝ)).mono'
      (hm.comp (measurable_pi_apply 0)).aestronglyMeasurable ?_
    filter_upwards [ae_mem_twoPoint_infinitePi hab hpq 0] with ω hω
    rcases hω with h | h <;> simp [h]
  refine ⟨hint, ?_⟩
  have hcomp : ∫ ω, (ω 0 : ℝ) ∂P = ∫ x : ℝ, x ∂(P.map fun ω ↦ (ω 0 : ℝ)) :=
    (integral_map (hm.comp (measurable_pi_apply 0)).aemeasurable
      measurable_id.aestronglyMeasurable).symm
  rw [hcomp, twoPointNatPmf_map_eval0 hab hpq hm, integral_add_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  · simp [smul_eq_mul]
  · exact (integrable_dirac (by simp)).smul_measure hp
  · exact (integrable_dirac (by simp)).smul_measure hq

end TwoPointLaw

end Papers.arxiv_2306_16897
