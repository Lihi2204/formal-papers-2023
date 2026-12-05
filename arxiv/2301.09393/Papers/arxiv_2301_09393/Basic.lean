module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lev B. Klebanov, Yulia V. Kuvaeva,
   "Heavy-tailed probability distributions in social sciences", arXiv:2301.09393 (v1),
   https://arxiv.org/abs/2301.09393v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Shared Probabilistic Foundations for `arXiv:2301.09393v1`

This module defines the standing random-product setup and asymptotic transfer lemmas shared across
the formalization of Klebanov and Kuvaeva, *Heavy-tailed probability distributions in social
sciences* (`arXiv:2301.09393v1`), building on `TauCeti.Probability.pgf` and
`ProbabilityTheory.IsIIDSample`.

## Main declarations

- `Papers.arxiv_2301_09393.IsPositiveIIDSeq`: i.i.d. positive sequence `(X_j)_{j ≥ 0}` with
  integrable `Real.log (X 0)` (Section 2, item 1).
- `Papers.arxiv_2301_09393.IsRandomHorizonFamily`: family of positive integer-valued random
  horizons `(ν_p)_{p ∈ Δ}` independent of `(X_j)` with `𝔼[ν_p] = 1 / p` (Section 2, item 2).
- `Papers.arxiv_2301_09393.randomProduct`, `Papers.arxiv_2301_09393.sqrtRandomProduct`:
  stopped power products `Z_p = ∏_{j < ν_p} X_j^p` and `Z'_p = ∏_{j < ν_p} X_j^{√p}`.
- `Papers.arxiv_2301_09393.pgf_compound_sum`: composition identity
  `TauCeti.Probability.pgf (fun ω ↦ ∑ j ∈ Finset.range (N ω), C j ω) P z =`
  `TauCeti.Probability.pgf N P (TauCeti.Probability.pgf (C 0) P z)`.
- `Papers.arxiv_2301_09393.tendstoInMeasure_randomIndex_avg`: weak law of large numbers for
  randomly indexed averages `(∑_{j < ν_p} Y_j) / ν_p` when `ν_p → ∞` in probability.
- `Papers.arxiv_2301_09393.tendsto_measureReal_randomProduct_lt_of_log_tendsto`: transfer of
  convergence in distribution of `Real.log Z_p` to limiting tail/CDF probabilities `P {Z_p < x}`.

## Source correspondence

- `main.tex` (`\label{sec2}`, lines 117–127, 140; `\label{sec3}`,
  lines 220–221).

## Formalization Notes

None in this foundational module; see `README.md#formalization-notes` for Theorem 2.2.
-/

public section

namespace Papers.arxiv_2301_09393

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

section Definitions

variable {Ω : Type*}

/-- Stopped power product `Z_p = ∏_{j=1}^{ν_p} X_j^p` (`main.tex:127`). -/
@[expose]
noncomputable def randomProduct (X : ℕ → Ω → ℝ) (n : Ω → ℕ) (p : ℝ) (ω : Ω) : ℝ :=
  ∏ j ∈ Finset.range (n ω), (X j ω) ^ p

/-- Definition unfolding lemma for `randomProduct`. -/
theorem randomProduct_def (X : ℕ → Ω → ℝ) (n : Ω → ℕ) (p : ℝ) (ω : Ω) :
    randomProduct X n p ω = ∏ j ∈ Finset.range (n ω), (X j ω) ^ p :=
  rfl

/-- Stopped square-root power product `Z'_p = ∏_{j=1}^{ν_p} X_j^{√p}` (`main.tex:140`). -/
@[expose]
noncomputable def sqrtRandomProduct (X : ℕ → Ω → ℝ) (n : Ω → ℕ) (p : ℝ) (ω : Ω) : ℝ :=
  randomProduct X n (Real.sqrt p) ω

/-- Definition unfolding lemma for `sqrtRandomProduct`. -/
theorem sqrtRandomProduct_def (X : ℕ → Ω → ℝ) (n : Ω → ℕ) (p : ℝ) (ω : Ω) :
    sqrtRandomProduct X n p ω = ∏ j ∈ Finset.range (n ω), (X j ω) ^ (Real.sqrt p) :=
  rfl

/-- `randomProduct` is strictly positive whenever all factors `X_j` are strictly positive. -/
theorem randomProduct_pos {X : ℕ → Ω → ℝ} (hX : ∀ j ω, 0 < X j ω) (n : Ω → ℕ) (p : ℝ) (ω : Ω) :
    0 < randomProduct X n p ω :=
  Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hX j ω) p

/-- Logarithm of `randomProduct`: `log Z_p = p * ∑_{j < n(ω)} log X_j`. -/
theorem log_randomProduct {X : ℕ → Ω → ℝ} (hX : ∀ j ω, 0 < X j ω) (n : Ω → ℕ) (p : ℝ) (ω : Ω) :
    Real.log (randomProduct X n p ω) = p * ∑ j ∈ Finset.range (n ω), Real.log (X j ω) := by
  rw [randomProduct_def, Real.log_prod (fun j _ ↦ (Real.rpow_pos_of_pos (hX j ω) p).ne')]
  simp_rw [Real.log_rpow (hX _ ω)]
  rw [← Finset.mul_sum]

/-- Logarithm of `sqrtRandomProduct`: `log Z'_p = √p * ∑_{j < n(ω)} log X_j`. -/
theorem log_sqrtRandomProduct {X : ℕ → Ω → ℝ} (hX : ∀ j ω, 0 < X j ω) (n : Ω → ℕ) (p : ℝ)
    (ω : Ω) :
    Real.log (sqrtRandomProduct X n p ω) =
      Real.sqrt p * ∑ j ∈ Finset.range (n ω), Real.log (X j ω) :=
  log_randomProduct hX n (Real.sqrt p) ω

/-- For `x > 0` and positive factors `X_j`, `Z_p < x` holds iff `log Z_p < log x`. -/
theorem randomProduct_lt_iff_log_lt {X : ℕ → Ω → ℝ} (hX : ∀ j ω, 0 < X j ω) (n : Ω → ℕ)
    (p : ℝ) {x : ℝ} (hx : 0 < x) (ω : Ω) :
    randomProduct X n p ω < x ↔ Real.log (randomProduct X n p ω) < Real.log x :=
  (Real.log_lt_log_iff (randomProduct_pos hX n p ω) hx).symm

end Definitions

section RandomProducts

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Standing assumption 1 of Section 2 (`main.tex:119`): `(X_j)_{j ∈ ℕ}` is an i.i.d. sequence of
strictly positive real random variables with common law `ν` and integrable `Real.log (X 0)`. -/
@[expose]
def IsPositiveIIDSeq (X : ℕ → Ω → ℝ) (ν : Measure ℝ) (P : Measure Ω) : Prop :=
  IsIIDSample X ν P ∧ (∀ j ω, 0 < X j ω) ∧ Integrable (fun ω ↦ Real.log (X 0 ω)) P

/-- Unfolding characterization of `IsPositiveIIDSeq`. -/
theorem isPositiveIIDSeq_iff {X : ℕ → Ω → ℝ} {ν : Measure ℝ} {P : Measure Ω} :
    IsPositiveIIDSeq X ν P ↔
      IsIIDSample X ν P ∧ (∀ j ω, 0 < X j ω) ∧ Integrable (fun ω ↦ Real.log (X 0 ω)) P :=
  Iff.rfl

/-- If `X` is an i.i.d. sequence with common law `ν`, then `(Real.log (X j))` is an i.i.d.
sequence with common law `ν.map Real.log`. -/
theorem IsPositiveIIDSeq.log_isIIDSample {X : ℕ → Ω → ℝ} {ν : Measure ℝ} {P : Measure Ω}
    (h : IsPositiveIIDSeq X ν P) :
    IsIIDSample (fun j ω ↦ Real.log (X j ω)) (ν.map Real.log) P := by
  rw [isIIDSample_iff]
  refine ⟨h.1.iIndepFun.comp (fun _ ↦ Real.log) (fun _ ↦ Real.measurable_log),
    fun j ↦ Real.measurable_log.comp (h.1.measurable j), fun j ↦ ?_⟩
  change Measure.map (Real.log ∘ X j) P = Measure.map Real.log ν
  rw [← Measure.map_map Real.measurable_log (h.1.measurable j), h.1.map_eq j]

/-- Strong law of large numbers for the log-returns `Y_j = Real.log (X_j)` of `IsPositiveIIDSeq`. -/
theorem IsPositiveIIDSeq.log_strong_law {X : ℕ → Ω → ℝ} {ν : Measure ℝ} {P : Measure Ω}
    (h : IsPositiveIIDSeq X ν P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, Real.log (X j ω)) / (n : ℝ))
      atTop (𝓝 (∫ ω', Real.log (X 0 ω') ∂P)) := by
  have hlog := h.log_isIIDSample
  have hident : ∀ j : ℕ, IdentDistrib (fun ω ↦ Real.log (X j ω))
      (fun ω ↦ Real.log (X 0 ω)) P P := fun j ↦
    { aemeasurable_fst := (hlog.measurable j).aemeasurable
      aemeasurable_snd := (hlog.measurable 0).aemeasurable
      map_eq := hlog.map_eq_map j 0 }
  simpa [integral_eq] using
    strong_law_ae_real (fun j ω ↦ Real.log (X j ω)) h.2.2
      (fun i j hij ↦ hlog.iIndepFun.indepFun hij) hident

/-- Standing assumption 2 of Section 2 (`main.tex:120`): `(ν_p)_{p ∈ Δ}` is a family of positive
integer-valued random variables (`1 ≤ ν_p`), independent of the sequence `X` (viewed as a
random element `ω ↦ (fun j ↦ X j ω)`), with `0` as a cluster point of `Δ ⊆ (0, 1)` and
expectation `𝔼[ν_p] = 1 / p`. -/
@[expose]
def IsRandomHorizonFamily (X : ℕ → Ω → ℝ) (Δ : Set ℝ) (ν : ℝ → Ω → ℕ)
    (P : Measure Ω) : Prop :=
  Δ ⊆ Set.Ioo 0 1 ∧ ClusterPt 0 (𝓟 Δ) ∧
    ∀ p ∈ Δ, Measurable (ν p) ∧ IndepFun (ν p) (fun ω j ↦ X j ω) P ∧ (∀ ω, 1 ≤ ν p ω) ∧
      Integrable (fun ω ↦ (ν p ω : ℝ)) P ∧ ∫ ω, (ν p ω : ℝ) ∂P = 1 / p

/-- Unfolding characterization of `IsRandomHorizonFamily`. -/
theorem isRandomHorizonFamily_iff {X : ℕ → Ω → ℝ} {Δ : Set ℝ} {ν : ℝ → Ω → ℕ}
    {P : Measure Ω} :
    IsRandomHorizonFamily X Δ ν P ↔
      Δ ⊆ Set.Ioo 0 1 ∧ ClusterPt 0 (𝓟 Δ) ∧
        ∀ p ∈ Δ, Measurable (ν p) ∧ IndepFun (ν p) (fun ω j ↦ X j ω) P ∧ (∀ ω, 1 ≤ ν p ω) ∧
          Integrable (fun ω ↦ (ν p ω : ℝ)) P ∧ ∫ ω, (ν p ω : ℝ) ∂P = 1 / p :=
  Iff.rfl

/-- Measurability of a random-index family `ω ↦ f (n ω) ω` when `n : Ω → ℕ` and each `f k`
are measurable. -/
theorem measurable_eval_nat {α : Type*} [MeasurableSpace α] {f : ℕ → Ω → α}
    (hf : ∀ k, Measurable (f k)) {n : Ω → ℕ} (hn : Measurable n) :
    Measurable (fun ω ↦ f (n ω) ω) := by
  intro s hs
  have h_eq : (fun ω ↦ f (n ω) ω) ⁻¹' s = ⋃ k : ℕ, {ω | n ω = k} ∩ (f k ⁻¹' s) := by
    ext ω
    simp
  rw [h_eq]
  exact MeasurableSet.iUnion fun k ↦ (hn (measurableSet_singleton k)).inter (hf k hs)

/-- Measurability of `randomProduct` when each `X j` and `n` are measurable. -/
theorem measurable_randomProduct {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    {n : Ω → ℕ} (hn : Measurable n) (p : ℝ) :
    Measurable (randomProduct X n p) :=
  measurable_eval_nat (fun _ ↦ Finset.measurable_prod _ fun j _ ↦ (hX j).pow_const p) hn

end RandomProducts

section ConvergenceHelpers

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If `(Y_j)` satisfies the strong law of large numbers with limit `a` and `ν_i → ∞` in
probability along a filter `l`, then the randomly indexed sample average `(∑_{j < ν_i} Y_j) / ν_i`
converges to `a` in probability along `l`. -/
theorem tendstoInMeasure_randomIndex_avg {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hY : ∀ j, AEMeasurable (Y j) P) {a : ℝ}
    (h_slln : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, Y j ω) / (n : ℝ))
      atTop (𝓝 a))
    {ι : Type*} {l : Filter ι} {ν : ι → Ω → ℕ}
    (hν_atTop : ∀ M : ℕ, Tendsto (fun i ↦ P.real {ω | ν i ω ≤ M}) l (𝓝 0)) :
    TendstoInMeasure P
      (fun i ω ↦ (∑ j ∈ Finset.range (ν i ω), Y j ω) / (ν i ω : ℝ)) l (fun _ ↦ a) := by
  rw [tendstoInMeasure_iff_measureReal_eNorm]
  intro ε hε hε_top
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let r : ℝ := ε.toReal
  have hr : 0 < r := ENNReal.toReal_pos hε.ne' hε_top
  let S : ℕ → Ω → ℝ := fun n ω ↦ (∑ j ∈ Finset.range n, Y j ω) / (n : ℝ)
  have hS_meas : ∀ n : ℕ, AEMeasurable (S n) P := fun n ↦
    (Finset.aemeasurable_fun_sum _ fun j _ ↦ hY j).div_const _
  let bad : ℕ → Set Ω := fun M ↦ {ω | ∃ n ≥ M, r ≤ ‖S n ω - a‖}
  have h_bad_nullMeas : ∀ M : ℕ, NullMeasurableSet (bad M) P := by
    intro M
    have h_eq : bad M = ⋃ n : ℕ, ⋃ (_ : M ≤ n), {ω | r ≤ ‖S n ω - a‖} := by
      ext ω
      simp [bad]
    rw [h_eq]
    refine NullMeasurableSet.iUnion fun n ↦ NullMeasurableSet.iUnion fun _ ↦ ?_
    exact ((hS_meas n).sub_const a).norm.nullMeasurableSet_preimage measurableSet_Ici
  have h_bad_anti : Antitone bad := by
    intro M₁ M₂ hM ω ⟨n, hn, hrn⟩
    exact ⟨n, hM.trans hn, hrn⟩
  have h_inter_null : P (⋂ M : ℕ, bad M) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) h_slln
    intro h_lim
    change Tendsto (fun n ↦ S n ω) atTop (𝓝 a) at h_lim
    rw [Metric.tendsto_atTop] at h_lim
    obtain ⟨N, hN⟩ := h_lim r hr
    obtain ⟨n, hn, hrn⟩ := Set.mem_iInter.mp hω N
    exact not_lt.mpr hrn (by simpa [Real.dist_eq] using hN n hn)
  have h_bad_tendsto : Tendsto (fun M : ℕ ↦ P.real (bad M)) atTop (𝓝 0) := by
    have h_meas : Tendsto (fun M : ℕ ↦ P (bad M)) atTop (𝓝 (P (⋂ M : ℕ, bad M))) :=
      tendsto_measure_iInter_atTop h_bad_nullMeas h_bad_anti ⟨0, measure_ne_top P _⟩
    rw [h_inter_null] at h_meas
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_meas
  rw [Metric.tendsto_atTop] at h_bad_tendsto
  obtain ⟨M, hM⟩ := h_bad_tendsto (δ / 2) (half_pos hδ)
  have hM_lt : P.real (bad M) < δ / 2 := by
    have := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this
    exact this
  filter_upwards [Metric.tendsto_nhds.mp (hν_atTop M) (δ / 2) (half_pos hδ)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hi ⊢
  have h_sub : {ω | ε ≤ ‖S (ν i ω) ω - a‖ₑ} ⊆ bad M ∪ {ω | ν i ω ≤ M} := by
    intro ω hω
    by_cases hle : ν i ω ≤ M
    · exact Or.inr hle
    · left
      refine ⟨ν i ω, Nat.le_of_not_ge hle, ?_⟩
      have hω' : ε.toReal ≤ ‖S (ν i ω) ω - a‖ₑ.toReal :=
        ENNReal.toReal_mono (by simp) hω
      simpa [r] using hω'
  calc
    P.real {ω | ε ≤ ‖S (ν i ω) ω - a‖ₑ}
      ≤ P.real (bad M ∪ {ω | ν i ω ≤ M}) := measureReal_mono h_sub
    _ ≤ P.real (bad M) + P.real {ω | ν i ω ≤ M} := measureReal_union_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add hM_lt hi
    _ = δ := add_halves δ

/-- If `W_i` converges in distribution along `l` to a real random variable `Z` with atomless law,
then `P.real {ω | W_i ω < u}` converges to `P'.real {ω' | Z ω' < u}` for every `u : ℝ`. -/
theorem tendsto_measureReal_Iio_of_tendstoInDistribution
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {W : ι → Ω → ℝ} {Z : Ω' → ℝ}
    (hW : ∀ i, AEMeasurable (W i) P) (hZ : AEMeasurable Z P')
    [hZ_null : NullSingletonClass (P'.map Z)]
    (htend : TendstoInDistribution W l Z (fun _ ↦ P) P') (u : ℝ) :
    Tendsto (fun i ↦ P.real {ω | W i ω < u}) l (𝓝 (P'.real {ω' | Z ω' < u})) := by
  have h_sup : Tendsto (fun i ↦ sSup (Set.range fun x : ℝ ↦
      |P.real {ω | W i ω ≤ x} - P'.real {ω' | Z ω' ≤ x}|)) l (𝓝 0) :=
    (tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub hW hZ).mp htend
  have h_le : Tendsto (fun i ↦ P.real {ω | W i ω ≤ u}) l (𝓝 (P'.real {ω' | Z ω' ≤ u})) := by
    rw [Metric.tendsto_nhds] at h_sup ⊢
    intro ε hε
    filter_upwards [h_sup ε hε] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sSup_nonneg _)] at hi
    · have h_mem : |P.real {ω | W i ω ≤ u} - P'.real {ω' | Z ω' ≤ u}| ≤
          sSup (Set.range fun x : ℝ ↦ |P.real {ω | W i ω ≤ x} - P'.real {ω' | Z ω' ≤ x}|) :=
        le_csSup (bddAbove_range_abs_measureReal_le_sub P P' (W i) Z) ⟨u, rfl⟩
      rw [Real.dist_eq]
      exact lt_of_le_of_lt h_mem hi
    · rintro _ ⟨x, rfl⟩
      exact abs_nonneg _
  have h_at_u : Tendsto (fun i ↦ P.real {ω | W i ω = u}) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpW : ∀ i, IsProbabilityMeasure (P.map (W i)) := fun i ↦
      ⟨by rw [Measure.map_apply_of_aemeasurable (hW i) MeasurableSet.univ, Set.preimage_univ]
          exact measure_univ⟩
    have hpZ : IsProbabilityMeasure (P'.map Z) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hZ MeasurableSet.univ, Set.preimage_univ]
          exact measure_univ⟩
    let μZ : ProbabilityMeasure ℝ := ⟨P'.map Z, hpZ⟩
    have hμZ_null : NullSingletonClass (μZ : Measure ℝ) := hZ_null
    obtain ⟨η, hη, h_ev⟩ :=
      MeasureTheory.ProbabilityMeasure.eventually_forall_measureReal_Icc_lt_of_tendsto
        (μs := fun i ↦ ⟨P.map (W i), hpW i⟩) (μ := μZ) htend.tendsto hε
    filter_upwards [h_ev] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have h_eq_le : P.real {ω | W i ω = u} ≤ ((P.map (W i)).real (Set.Icc (u - η) (u + η))) := by
      have h_map_val : (Measure.map (W i) P) (Set.Icc (u - η) (u + η)) =
          P (W i ⁻¹' Set.Icc (u - η) (u + η)) :=
        Measure.map_apply_of_aemeasurable (hW i) measurableSet_Icc
      rw [Measure.real, Measure.real, h_map_val]
      refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω (hω : W i ω = u) ↦ ?_)
      simp [Set.mem_Icc, hω, hη.le]
    exact lt_of_le_of_lt h_eq_le (hi u)
  have h_rhs : P'.real {ω' | Z ω' < u} = P'.real {ω' | Z ω' ≤ u} := by
    have h_union : Set.Iic u = Set.Iio u ∪ {u} := Set.Iio_union_right.symm
    have h_disj : Disjoint (Set.Iio u) {u} := Set.disjoint_singleton_right.mpr (lt_irrefl u)
    have h_sing : (P'.map Z) {u} = 0 := measure_singleton u
    have h_map_eq : (P'.map Z) (Set.Iic u) = (P'.map Z) (Set.Iio u) := by
      rw [h_union, measure_union h_disj (measurableSet_singleton u), h_sing, add_zero]
    rw [Measure.map_apply_of_aemeasurable hZ measurableSet_Iic,
      Measure.map_apply_of_aemeasurable hZ measurableSet_Iio] at h_map_eq
    have h_set_eq : P' {ω' | Z ω' ≤ u} = P' {ω' | Z ω' < u} := h_map_eq
    simp [Measure.real, h_set_eq]
  rw [h_rhs]
  have h_split : ∀ i, P.real {ω | W i ω < u} =
      P.real {ω | W i ω ≤ u} - P.real {ω | W i ω = u} := by
    intro i
    have h_union : {ω | W i ω ≤ u} = {ω | W i ω < u} ∪ {ω | W i ω = u} := by
      ext ω
      simp [le_iff_lt_or_eq]
    have h_disj : Disjoint {ω | W i ω < u} {ω | W i ω = u} :=
      Set.disjoint_left.mpr fun ω hlt heq ↦ ne_of_lt hlt heq
    have h_null : NullMeasurableSet {ω | W i ω = u} P :=
      (hW i).nullMeasurableSet_preimage (measurableSet_singleton u)
    have h_meas := measure_union₀ h_null h_disj.aedisjoint
    rw [← h_union] at h_meas
    have h_real : P.real {ω | W i ω ≤ u} = P.real {ω | W i ω < u} + P.real {ω | W i ω = u} := by
      simp [Measure.real, h_meas, ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
    linarith
  simp_rw [h_split]
  simpa using h_le.sub h_at_u

/-- Transfer convergence in distribution of `Real.log (randomProduct X (n i) (p i))` to an
atomless limit `Z` into convergence of `P.real {ω | randomProduct X (n i) (p i) ω < x}` to
`P'.real {ω' | Z ω' < Real.log x}` for every `x > 0`. -/
theorem tendsto_measureReal_randomProduct_lt_of_log_tendsto
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {X : ℕ → Ω → ℝ} (hX : ∀ j ω, 0 < X j ω)
    {n : ι → Ω → ℕ} {p : ι → ℝ} {Z : Ω' → ℝ}
    (hlogW : ∀ i, AEMeasurable (fun ω ↦ Real.log (randomProduct X (n i) (p i) ω)) P)
    (hZ : AEMeasurable Z P') [NullSingletonClass (P'.map Z)]
    (htend : TendstoInDistribution
      (fun i ω ↦ Real.log (randomProduct X (n i) (p i) ω)) l Z (fun _ ↦ P) P')
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun i ↦ P.real {ω | randomProduct X (n i) (p i) ω < x}) l
      (𝓝 (P'.real {ω' | Z ω' < Real.log x})) := by
  have h_eq : ∀ i, {ω | randomProduct X (n i) (p i) ω < x} =
      {ω | Real.log (randomProduct X (n i) (p i) ω) < Real.log x} := by
    intro i
    ext ω
    exact randomProduct_lt_iff_log_lt hX (n i) (p i) hx ω
  simp_rw [h_eq]
  exact tendsto_measureReal_Iio_of_tendstoInDistribution hlogW hZ htend (Real.log x)

/-- Probability generating function of a compound sum `S(ω) = ∑_{j < N(ω)} C_j(ω)` where `N`
is independent of the i.i.d. sequence `(C_j)_{j ∈ ℕ}` (viewed as `ω ↦ fun j ↦ C j ω`):
`G_S(z) = G_N(G_{C_0}(z))` for `z ∈ [-1, 1]`. -/
theorem pgf_compound_sum {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → ℕ} (hN : Measurable N)
    {C : ℕ → Ω → ℕ} {ν : Measure ℕ} (hC : IsIIDSample C ν P)
    (hindep : IndepFun N (fun ω j ↦ C j ω) P) {z : ℝ} (hz : |z| ≤ 1) :
    TauCeti.Probability.pgf (fun ω ↦ ∑ j ∈ Finset.range (N ω), C j ω) P z =
      TauCeti.Probability.pgf N P (TauCeti.Probability.pgf (C 0) P z) := by
  have hC_meas : ∀ j, Measurable (C j) := hC.measurable
  have h_pow_mul : ∀ (k : ℕ) (ω : Ω),
      z ^ (∑ j ∈ Finset.range k, C j ω) = ∏ j ∈ Finset.range k, z ^ C j ω := by
    intro k ω
    induction Finset.range k using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]
  have h_block_indep : ∀ k : ℕ, IndepFun N (fun ω ↦ ∏ j ∈ Finset.range k, z ^ C j ω) P := by
    intro k
    have h_meas_fn : Measurable (fun f : ℕ → ℕ ↦ ∏ j ∈ Finset.range k, z ^ f j) :=
      Finset.measurable_prod _ fun j _ ↦ (measurable_pi_apply j).const_pow z
    exact hindep.comp measurable_id h_meas_fn
  have h_prod_indep : iIndepFun (fun j ω ↦ z ^ C j ω) P :=
    hC.iIndepFun.comp (fun _ n ↦ z ^ n) (fun _ ↦ measurable_const.pow measurable_id)
  have h_abs_prod_le : ∀ (s : Finset ℕ) (ω : Ω), |∏ j ∈ s, z ^ C j ω| ≤ 1 := by
    intro s ω
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, abs_mul]
      calc
        |z ^ C a ω| * |∏ j ∈ s, z ^ C j ω| ≤ 1 * 1 := by
          refine mul_le_mul ?_ ih (abs_nonneg _) zero_le_one
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg z) hz
        _ = 1 := mul_one 1
  have h_each : ∀ j : ℕ, ∫ ω, z ^ C j ω ∂P = TauCeti.Probability.pgf (C 0) P z := by
    intro j
    have hid : IdentDistrib (fun ω ↦ z ^ C j ω) (fun ω ↦ z ^ C 0 ω) P P :=
      { aemeasurable_fst := ((hC_meas j).const_pow z).aemeasurable
        aemeasurable_snd := ((hC_meas 0).const_pow z).aemeasurable
        map_eq := by
          change Measure.map ((fun n : ℕ ↦ z ^ n) ∘ C j) P =
            Measure.map ((fun n : ℕ ↦ z ^ n) ∘ C 0) P
          have hm : Measurable (fun n : ℕ ↦ z ^ n) := measurable_const.pow measurable_id
          rw [← Measure.map_map hm (hC_meas j), ← Measure.map_map hm (hC_meas 0),
            hC.map_eq_map j 0] }
    rw [TauCeti.Probability.pgf_def]
    exact hid.integral_eq
  have h_prod_int : ∀ k : ℕ,
      ∫ ω, (∏ j ∈ Finset.range k, z ^ C j ω) ∂P = (TauCeti.Probability.pgf (C 0) P z) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.prod_range_succ, pow_succ]
      have h_indep_step : IndepFun (fun ω ↦ ∏ j ∈ Finset.range k, z ^ C j ω)
          (fun ω ↦ z ^ C k ω) P := by
        have h_eq_prod : (fun ω ↦ ∏ j ∈ Finset.range k, z ^ C j ω) =
            ∏ j ∈ Finset.range k, fun ω ↦ z ^ C j ω := by
          ext ω; simp
        rw [h_eq_prod]
        exact h_prod_indep.indepFun_finsetProd_of_notMem
          (fun j ↦ (hC_meas j).const_pow z) Finset.notMem_range_self
      have h_int_left : Integrable (fun ω ↦ ∏ j ∈ Finset.range k, z ^ C j ω) P := by
        refine Integrable.of_bound
          (Finset.measurable_prod _ fun j _ ↦ (hC_meas j).const_pow z).aestronglyMeasurable 1 ?_
        refine ae_of_all _ fun ω ↦ ?_
        change |∏ j ∈ Finset.range k, z ^ C j ω| ≤ 1
        exact h_abs_prod_le (Finset.range k) ω
      have h_int_right : Integrable (fun ω ↦ z ^ C k ω) P := by
        refine Integrable.of_bound ((hC_meas k).const_pow z).aestronglyMeasurable 1 ?_
        exact ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_one₀ (abs_nonneg z) hz
      rw [h_indep_step.integral_fun_mul_eq_mul_integral h_int_left.aestronglyMeasurable
        h_int_right.aestronglyMeasurable, ih, h_each k]
  have h_cond_k : ∀ k : ℕ,
      ∫ ω in {ω | N ω = k}, z ^ (∑ j ∈ Finset.range (N ω), C j ω) ∂P =
        P.real {ω | N ω = k} * (TauCeti.Probability.pgf (C 0) P z) ^ k := by
    intro k
    have h_set_eq : Set.EqOn (fun ω ↦ z ^ (∑ j ∈ Finset.range (N ω), C j ω))
        (fun ω ↦ ∏ j ∈ Finset.range k, z ^ C j ω) {ω | N ω = k} := by
      intro ω (hω : N ω = k)
      simp [hω, h_pow_mul]
    have h_meas_k : MeasurableSet {ω | N ω = k} := hN (measurableSet_singleton k)
    rw [setIntegral_congr_fun h_meas_k h_set_eq]
    have h_ind_eq : ∫ ω in {ω | N ω = k}, (∏ j ∈ Finset.range k, z ^ C j ω) ∂P =
        ∫ ω, ({ω | N ω = k}.indicator (fun _ ↦ (1 : ℝ)) ω) *
          (∏ j ∈ Finset.range k, z ^ C j ω) ∂P := by
      rw [← integral_indicator h_meas_k]
      congr 1 with ω
      by_cases hω : N ω = k <;> simp [hω]
    rw [h_ind_eq]
    have h_ind_indep : IndepFun ({ω | N ω = k}.indicator (fun _ ↦ (1 : ℝ)))
        (fun ω ↦ ∏ j ∈ Finset.range k, z ^ C j ω) P := by
      have h_ind_fn : ({ω | N ω = k}.indicator (fun _ ↦ (1 : ℝ))) =
          (({k} : Set ℕ).indicator (fun _ ↦ (1 : ℝ))) ∘ N := by
        ext ω
        by_cases hω : N ω = k <;> simp [hω]
      rw [h_ind_fn]
      exact (h_block_indep k).comp
        (measurable_const.indicator (measurableSet_singleton k)) measurable_id
    have h_int1 : Integrable ({ω | N ω = k}.indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator h_meas_k
    have h_int2 : Integrable (fun ω ↦ ∏ j ∈ Finset.range k, z ^ C j ω) P := by
      refine Integrable.of_bound
        (Finset.measurable_prod _ fun j _ ↦ (hC_meas j).const_pow z).aestronglyMeasurable 1 ?_
      refine ae_of_all _ fun ω ↦ ?_
      change |∏ j ∈ Finset.range k, z ^ C j ω| ≤ 1
      exact h_abs_prod_le (Finset.range k) ω
    rw [h_ind_indep.integral_fun_mul_eq_mul_integral h_int1.aestronglyMeasurable
      h_int2.aestronglyMeasurable, integral_indicator_const _ h_meas_k, h_prod_int k]
    simp [Measure.real, smul_eq_mul]
  have h_sum_int : Integrable (fun ω ↦ z ^ (∑ j ∈ Finset.range (N ω), C j ω)) P := by
    have h_meas_S : Measurable (fun ω ↦ ∑ j ∈ Finset.range (N ω), C j ω) :=
      measurable_eval_nat (fun k ↦ Finset.measurable_sum _ fun j _ ↦ hC_meas j) hN
    refine Integrable.of_bound (h_meas_S.const_pow z).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg z) hz
  have h_split_lhs :
      TauCeti.Probability.pgf (fun ω ↦ ∑ j ∈ Finset.range (N ω), C j ω) P z =
        ∑' k : ℕ, P.real {ω | N ω = k} * (TauCeti.Probability.pgf (C 0) P z) ^ k := by
    rw [TauCeti.Probability.pgf_def]
    have h_cover : (⋃ k : ℕ, N ⁻¹' {k}) = Set.univ := by
      ext ω
      simp
    have h_disj_sets : Pairwise fun k₁ k₂ : ℕ ↦ Disjoint (N ⁻¹' {k₁}) (N ⁻¹' {k₂}) := by
      intro k₁ k₂ hne
      exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have h_tsum := integral_iUnion (fun k ↦ hN (measurableSet_singleton k)) h_disj_sets
      (h_sum_int.integrableOn)
    rw [h_cover, setIntegral_univ] at h_tsum
    rw [h_tsum]
    congr 1 with k
    exact h_cond_k k
  have h_pgf_bound : |TauCeti.Probability.pgf (C 0) P z| ≤ 1 := by
    rw [TauCeti.Probability.pgf_def]
    calc
      |∫ ω, z ^ C 0 ω ∂P| ≤ ∫ ω, |z ^ C 0 ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Ω, (1 : ℝ) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ abs_nonneg _) (integrable_const 1)
          (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg z) hz
      _ = 1 := by simp
  have h_rhs_int : Integrable (fun ω ↦ (TauCeti.Probability.pgf (C 0) P z) ^ N ω) P := by
    refine Integrable.of_bound (hN.const_pow _).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) h_pgf_bound
  have h_split_rhs : TauCeti.Probability.pgf N P (TauCeti.Probability.pgf (C 0) P z) =
      ∑' k : ℕ, P.real {ω | N ω = k} * (TauCeti.Probability.pgf (C 0) P z) ^ k := by
    rw [TauCeti.Probability.pgf_def]
    have h_cover : (⋃ k : ℕ, N ⁻¹' {k}) = Set.univ := by
      ext ω
      simp
    have h_disj_sets : Pairwise fun k₁ k₂ : ℕ ↦ Disjoint (N ⁻¹' {k₁}) (N ⁻¹' {k₂}) := by
      intro k₁ k₂ hne
      exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have h_tsum := integral_iUnion (fun k ↦ hN (measurableSet_singleton k)) h_disj_sets
      (h_rhs_int.integrableOn)
    rw [h_cover, setIntegral_univ] at h_tsum
    rw [h_tsum]
    congr 1 with k
    have h_set_eq : Set.EqOn (fun ω ↦ (TauCeti.Probability.pgf (C 0) P z) ^ N ω)
        (fun _ ↦ (TauCeti.Probability.pgf (C 0) P z) ^ k) (N ⁻¹' {k}) := by
      intro ω (hω : N ω = k)
      simp [hω]
    rw [setIntegral_congr_fun (hN (measurableSet_singleton k)) h_set_eq,
      setIntegral_const, Measure.real, smul_eq_mul]
    rfl
  rw [h_split_lhs, h_split_rhs]

/-- Power-difference bound on the unit disk: `‖z ^ k - w ^ k‖ ≤ k * ‖z - w‖` whenever
`‖z‖ ≤ 1` and `‖w‖ ≤ 1`. -/
theorem norm_pow_sub_pow_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (k : ℕ) :
    ‖z ^ k - w ^ k‖ ≤ (k : ℝ) * ‖z - w‖ := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h_id : z ^ (n + 1) - w ^ (n + 1) = z ^ n * (z - w) + (z ^ n - w ^ n) * w := by ring
    calc
      ‖z ^ (n + 1) - w ^ (n + 1)‖
        ≤ ‖z ^ n * (z - w)‖ + ‖(z ^ n - w ^ n) * w‖ := by rw [h_id]; exact norm_add_le _ _
      _ = ‖z‖ ^ n * ‖z - w‖ + ‖z ^ n - w ^ n‖ * ‖w‖ := by simp [norm_pow]
      _ ≤ 1 ^ n * ‖z - w‖ + ((n : ℝ) * ‖z - w‖) * 1 := by
        gcongr
      _ = ((n + 1 : ℕ) : ℝ) * ‖z - w‖ := by push_cast; ring

end ConvergenceHelpers

end Papers.arxiv_2301_09393

end
