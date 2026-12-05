module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Ramesh Srivatsa, Chandra R. Murthy,
   "Channel State Information Based User Censoring in Irregular Repetition Slotted Aloha",
   arXiv:2302.12489 (v1), https://arxiv.org/abs/2302.12489. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import Papers.arxiv_2302_12489.SystemModel

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Rayleigh Block Fading and Truncated Exponential Channel Gain Law

Formalization in Lean under standard Lean axioms of the Rayleigh block-fading uplink channel power
distribution, the truncated exponential channel power law of uncensored users, first-order
stochastic dominance over the uncensored exponential law, and the expected active user load in
Censored Irregular Repetition Slotted Aloha (C-IRSA).

## Main declarations

* `Papers.«arxiv-2302.12489».truncExpMeasure`,
  `Papers.«arxiv-2302.12489».truncExpMeasure_def`,
  `Papers.«arxiv-2302.12489».isProbabilityMeasure_truncExpMeasure`,
  `Papers.«arxiv-2302.12489».instIsProbabilityMeasureTruncExpMeasure`,
  `Papers.«arxiv-2302.12489».truncExpMeasure_Ici`,
  `Papers.«arxiv-2302.12489».truncExpMeasure_eq_map_add`,
  `Papers.«arxiv-2302.12489».truncExpMeasure_stochDom_expMeasure`,
  `Papers.«arxiv-2302.12489».truncExpMeasure_strict_stochDom_expMeasure`: unit-rate exponential
  channel power law conditioned on exceeding `ν`, its shifted-exponential representation, and
  first-order stochastic dominance over the uncensored exponential law.
* `Papers.«arxiv-2302.12489».hasLaw_normSq_properComplexGaussian`,
  `Papers.«arxiv-2302.12489».integral_activityIndicator_eq_exp`,
  `Papers.«arxiv-2302.12489».integral_activeLoad_eq`,
  `Papers.«arxiv-2302.12489».cond_map_normSq_eq_truncExpMeasure`,
  `Papers.«arxiv-2302.12489».expChainIntegral`,
  `Papers.«arxiv-2302.12489».expChainIntegral_eq_closed_form`: Rayleigh block-fading bridge
  connecting standard proper complex Gaussian channels to unit-rate exponential power gains,
  expected active user load `L * exp (-ν)`, conditional law of active users, and closed-form
  nested exponential chain integrals.

## Source correspondence

From `UserCSISelfCensoringIRSAArxiv.tex`
(`arXiv:2302.12489v1`):

* Section II & Section III (Rayleigh fading and active load, Eqs. (1) and (9)):
  `hasLaw_normSq_properComplexGaussian`, `integral_activityIndicator_eq_exp`,
  `integral_activeLoad_eq`, `cond_map_normSq_eq_truncExpMeasure`.
* Section IV-A & Appendix A (truncated exponential law, channel quality comparison, and nested
  exponential integrals, lines 461, 515, and 524--531): `truncExpMeasure`,
  `truncExpMeasure_eq_map_add`, `truncExpMeasure_stochDom_expMeasure`,
  `truncExpMeasure_strict_stochDom_expMeasure`, `expChainIntegral`,
  `expChainIntegral_eq_closed_form`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators ComplexOrder

namespace Papers.arxiv_2302_12489

/-! ### Truncated exponential channel gain law -/

/-- The unit-rate exponential channel power gain distribution conditioned on exceeding the
censoring threshold `ν`. -/
noncomputable def truncExpMeasure (ν : ℝ) : Measure ℝ :=
  (ProbabilityTheory.expMeasure 1)[|Set.Ici ν]

/-- Definitional unfolding of `truncExpMeasure`. -/
theorem truncExpMeasure_def (ν : ℝ) :
    truncExpMeasure ν = (ProbabilityTheory.expMeasure 1)[|Set.Ici ν] := rfl

private lemma expMeasure_one_Ici_eq_Ioi (x : ℝ) :
    (ProbabilityTheory.expMeasure 1) (Set.Ici x) =
      (ProbabilityTheory.expMeasure 1) (Set.Ioi x) := by
  have hnull : NullSingletonClass (ProbabilityTheory.expMeasure 1) :=
    TauCeti.Probability.nullSingletonClass_expMeasure 1
  refine le_antisymm ?_ (measure_mono Set.Ioi_subset_Ici_self)
  have hsub : Set.Ici x ⊆ ({x} : Set ℝ) ∪ Set.Ioi x := by
    intro y hy
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with rfl | hlt
    · exact Or.inl (Set.mem_singleton x)
    · exact Or.inr (Set.mem_Ioi.mpr hlt)
  calc
    (ProbabilityTheory.expMeasure 1) (Set.Ici x)
      ≤ (ProbabilityTheory.expMeasure 1) (({x} : Set ℝ) ∪ Set.Ioi x) := measure_mono hsub
    _ ≤ (ProbabilityTheory.expMeasure 1) {x} + (ProbabilityTheory.expMeasure 1) (Set.Ioi x) :=
        measure_union_le _ _
    _ = (ProbabilityTheory.expMeasure 1) (Set.Ioi x) := by
        rw [measure_singleton x, zero_add]

private lemma restrict_expMeasure_Ici_eq_Ioi (ν : ℝ) :
    (ProbabilityTheory.expMeasure 1).restrict (Set.Ici ν) =
      (ProbabilityTheory.expMeasure 1).restrict (Set.Ioi ν) := by
  have hnull : NullSingletonClass (ProbabilityTheory.expMeasure 1) :=
    TauCeti.Probability.nullSingletonClass_expMeasure 1
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right s Set.Ioi_subset_Ici_self))
  have hsub : s ∩ Set.Ici ν ⊆ ({ν} : Set ℝ) ∪ (s ∩ Set.Ioi ν) := by
    intro y ⟨hys, hyν⟩
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hyν) with rfl | hlt
    · exact Or.inl (Set.mem_singleton ν)
    · exact Or.inr ⟨hys, Set.mem_Ioi.mpr hlt⟩
  calc
    (ProbabilityTheory.expMeasure 1) (s ∩ Set.Ici ν)
      ≤ (ProbabilityTheory.expMeasure 1) (({ν} : Set ℝ) ∪ (s ∩ Set.Ioi ν)) := measure_mono hsub
    _ ≤ (ProbabilityTheory.expMeasure 1) {ν} + (ProbabilityTheory.expMeasure 1) (s ∩ Set.Ioi ν) :=
        measure_union_le _ _
    _ = (ProbabilityTheory.expMeasure 1) (s ∩ Set.Ioi ν) := by
        rw [measure_singleton ν, zero_add]

private lemma expMeasure_one_Ici_ne_zero (ν : ℝ) :
    (ProbabilityTheory.expMeasure 1) (Set.Ici ν) ≠ 0 := by
  rw [expMeasure_one_Ici_eq_Ioi, TauCeti.Probability.measure_Ioi_expMeasure one_pos ν]
  split_ifs
  · exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  · simp

/-- For every threshold `ν`, `truncExpMeasure ν` is a probability measure. -/
theorem isProbabilityMeasure_truncExpMeasure (ν : ℝ) :
    IsProbabilityMeasure (truncExpMeasure ν) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  exact ProbabilityTheory.cond_isProbabilityMeasure (expMeasure_one_Ici_ne_zero ν)

instance instIsProbabilityMeasureTruncExpMeasure (ν : ℝ) :
    IsProbabilityMeasure (truncExpMeasure ν) :=
  isProbabilityMeasure_truncExpMeasure ν

/-- Tail probability of `truncExpMeasure ν` on `[x, ∞)` for `0 ≤ ν`. -/
theorem truncExpMeasure_Ici {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) :
    (truncExpMeasure ν).real (Set.Ici x) = if x ≤ ν then 1 else Real.exp (ν - x) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  rw [truncExpMeasure_def, measureReal_def, cond_apply measurableSet_Ici,
    Set.Ici_inter_Ici, ENNReal.toReal_mul, ENNReal.toReal_inv]
  by_cases hx : x ≤ ν
  · rw [ite_eq_left hx, max_eq_left hx, inv_mul_cancel₀]
    exact ENNReal.toReal_ne_zero.mpr ⟨expMeasure_one_Ici_ne_zero ν, measure_ne_top _ _⟩
  · rw [ite_eq_right hx]
    have hlt : ν < x := not_le.mp hx
    have hx0 : 0 ≤ x := hν.trans hlt.le
    rw [max_eq_right hlt.le, expMeasure_one_Ici_eq_Ioi, expMeasure_one_Ici_eq_Ioi,
      TauCeti.Probability.measure_Ioi_expMeasure one_pos ν,
      TauCeti.Probability.measure_Ioi_expMeasure one_pos x,
      ite_eq_left hν, ite_eq_left hx0,
      ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ← Real.exp_neg, ← Real.exp_add]
    ring_nf

/-- For `0 ≤ ν`, `truncExpMeasure ν` equals the pushforward of `expMeasure 1` under `x ↦ ν + x`. -/
theorem truncExpMeasure_eq_map_add {ν : ℝ} (hν : 0 ≤ ν) :
    truncExpMeasure ν = (ProbabilityTheory.expMeasure 1).map (fun x ↦ ν + x) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hcond : (ProbabilityTheory.expMeasure 1)[|Set.Ici ν] =
      (ProbabilityTheory.expMeasure 1)[|Set.Ioi ν] := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, expMeasure_one_Ici_eq_Ioi,
      restrict_expMeasure_Ici_eq_Ioi]
  rw [truncExpMeasure_def, hcond]
  have hsub := TauCeti.Probability.map_sub_cond_expMeasure one_pos hν
  calc
    (ProbabilityTheory.expMeasure 1)[|Set.Ioi ν]
      = ((ProbabilityTheory.expMeasure 1)[|Set.Ioi ν]).map (fun x ↦ ν + (x - ν)) := by
          simp [add_sub_cancel]
    _ = (((ProbabilityTheory.expMeasure 1)[|Set.Ioi ν]).map (fun x ↦ x - ν)).map
          (fun x ↦ ν + x) :=
          (Measure.map_map (by fun_prop) (by fun_prop)).symm
    _ = (ProbabilityTheory.expMeasure 1).map (fun x ↦ ν + x) := by rw [hsub]

/-- First-order stochastic dominance: for `0 ≤ ν`, `truncExpMeasure ν` dominates `expMeasure 1`
on every upper ray `[x, ∞)`. -/
theorem truncExpMeasure_stochDom_expMeasure {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) :
    (ProbabilityTheory.expMeasure 1).real (Set.Ici x) ≤ (truncExpMeasure ν).real (Set.Ici x) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  rw [truncExpMeasure_Ici hν x]
  split_ifs with hx
  · rw [measureReal_def]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))).trans_eq
      (by simp)
  · have hx0 : 0 ≤ x := hν.trans (not_le.mp hx).le
    rw [measureReal_def, expMeasure_one_Ici_eq_Ioi,
      TauCeti.Probability.measure_Ioi_expMeasure one_pos x,
      ite_eq_left hx0, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith)

/-- Strict stochastic dominance on positive thresholds: for `0 < ν` and `0 < x`, the upper-ray
probability under `truncExpMeasure ν` is strictly greater than under `expMeasure 1`. -/
theorem truncExpMeasure_strict_stochDom_expMeasure {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    (ProbabilityTheory.expMeasure 1).real (Set.Ici x) < (truncExpMeasure ν).real (Set.Ici x) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  rw [measureReal_def, expMeasure_one_Ici_eq_Ioi,
    TauCeti.Probability.measure_Ioi_expMeasure one_pos x,
    ite_eq_left hx.le, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    truncExpMeasure_Ici hν.le x]
  split_ifs with hxν
  · exact Real.exp_lt_one_iff.mpr (by linarith)
  · exact Real.exp_lt_exp.mpr (by linarith)

/-! ### Rayleigh block-fading bridge and truncated exponential integration -/

/-- Under a standard proper complex Gaussian channel vector `h ~ CN(0, I_M)`, each user's squared
channel norm `Complex.normSq (h m)` follows the unit-rate exponential distribution
`ProbabilityTheory.expMeasure 1`. -/
theorem hasLaw_normSq_properComplexGaussian {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → Fin M → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) (m : Fin M) :
    HasLaw (fun ω ↦ Complex.normSq (h ω m)) (ProbabilityTheory.expMeasure 1) P := by
  have h1 : (1 : Matrix (Fin M) (Fin M) ℂ).PosSemidef := Matrix.PosSemidef.one
  have hraw := hh.norm_sq_sub_eval_properComplexGaussianMeasure h1 m
  have heq_fn : (fun ω ↦ ‖h ω m - (0 : Fin M → ℂ) m‖ ^ 2) =
      (fun ω ↦ Complex.normSq (h ω m)) := by
    funext ω
    simp [Complex.sq_norm]
  have heq_meas : (ProbabilityTheory.expMeasure 1).map
      (fun x : ℝ ↦ ((1 : Matrix (Fin M) (Fin M) ℂ) m m).re * x) =
      ProbabilityTheory.expMeasure 1 := by
    simp
  rwa [heq_fn, heq_meas] at hraw

/-- Under i.i.d. Rayleigh block fading (`|h_m|^2 ~ expMeasure 1`), the expected activity
indicator `E[a_m]` of user `m` at threshold `0 ≤ ν` equals `Real.exp (-ν)`. -/
theorem integral_activityIndicator_eq_exp {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → Fin M → ℂ}
    (hh : ∀ m, HasLaw (fun ω ↦ Complex.normSq (h ω m)) (ProbabilityTheory.expMeasure 1) P)
    {ν : ℝ} (hν : 0 ≤ ν) (m : Fin M) :
    ∫ ω, activityIndicator ν (h ω) m ∂P = Real.exp (-ν) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hind : (fun ω ↦ activityIndicator ν (h ω) m) =
      fun ω ↦ (Set.Ici ν).indicator (fun _ ↦ (1 : ℝ)) (Complex.normSq (h ω m)) := by
    funext ω
    simp [activityIndicator_def, Set.indicator_apply]
  rw [hind, ← integral_map (hh m).aemeasurable
    ((measurable_const.indicator measurableSet_Ici).aestronglyMeasurable),
    (hh m).map_eq, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul,
    mul_one, measureReal_def, expMeasure_one_Ici_eq_Ioi,
    TauCeti.Probability.measure_Ioi_expMeasure one_pos ν, ite_eq_left hν,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, one_mul]

/-- Under i.i.d. Rayleigh block fading (`|h_m|^2 ~ expMeasure 1`), the expected active load
`E[L_a]` equals `systemLoad M T * Real.exp (-ν)` for any `0 ≤ ν`. -/
theorem integral_activeLoad_eq {T M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Fin M → ℂ}
    (hh : ∀ m, HasLaw (fun ω ↦ Complex.normSq (h ω m)) (ProbabilityTheory.expMeasure 1) P)
    {ν : ℝ} (hν : 0 ≤ ν) :
    ∫ ω, activeLoad ν (h ω) T ∂P = systemLoad M T * Real.exp (-ν) := by
  have hint : ∀ m : Fin M, Integrable (fun ω ↦ activityIndicator ν (h ω) m) P := by
    intro m
    have hae : AEStronglyMeasurable (fun ω ↦ activityIndicator ν (h ω) m) P := by
      have hind : (fun ω ↦ activityIndicator ν (h ω) m) =
          fun ω ↦ (Set.Ici ν).indicator (fun _ ↦ (1 : ℝ)) (Complex.normSq (h ω m)) := by
        funext ω
        simp [activityIndicator_def, Set.indicator_apply]
      rw [hind]
      exact (measurable_const.indicator measurableSet_Ici).comp_aemeasurable
        (hh m).aemeasurable |>.aestronglyMeasurable
    refine Integrable.of_bound hae 1 (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (activityIndicator_nonneg ν (h ω) m)]
    exact activityIndicator_le_one ν (h ω) m
  have hcard : ∀ ω, (activeUserCount ν (h ω) : ℝ) = ∑ m : Fin M, activityIndicator ν (h ω) m := by
    intro ω
    rw [activeUserCount_def, activeUsers_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [activityIndicator_def]
    split_ifs <;> simp
  simp_rw [activeLoad_def, hcard, div_eq_mul_inv, integral_mul_const]
  rw [integral_finsetSum Finset.univ (fun m _ ↦ hint m)]
  simp_rw [integral_activityIndicator_eq_exp hh hν, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, systemLoad_def, div_eq_mul_inv]
  ring

/-- Conditioning a Rayleigh-faded user's squared channel norm `|h_m|^2 ~ expMeasure 1` on exceeding
the censor threshold `ν` recovers `truncExpMeasure ν`. -/
theorem cond_map_normSq_eq_truncExpMeasure {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → Fin M → ℂ}
    (hh : ∀ m, HasLaw (fun ω ↦ Complex.normSq (h ω m)) (ProbabilityTheory.expMeasure 1) P)
    (ν : ℝ) (m : Fin M) :
    ProbabilityTheory.cond (P.map (fun ω ↦ Complex.normSq (h ω m))) (Set.Ici ν) =
      truncExpMeasure ν := by
  rw [(hh m).map_eq, truncExpMeasure_def]

/-! ### Nested exponential chain integration -/

private lemma integral_exp_mul_indicator_Ici {α a : ℝ} (hα : 0 ≤ α) (ha : 0 ≤ a) :
    ∫ x, Real.exp (-α * x) * (if a ≤ x then (1 : ℝ) else 0)
      ∂(ProbabilityTheory.expMeasure 1) =
      (1 + α)⁻¹ * Real.exp (-(1 + α) * a) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hnull : NullSingletonClass (ProbabilityTheory.expMeasure 1) :=
    TauCeti.Probability.nullSingletonClass_expMeasure 1
  have hind : (fun x ↦ Real.exp (-α * x) * (if a ≤ x then (1 : ℝ) else 0)) =
      (Set.Ici a).indicator (fun x ↦ Real.exp (-α * x)) := by
    funext x
    simp [Set.indicator_apply]
  rw [hind, integral_indicator measurableSet_Ici]
  have hae : (Set.Ici a : Set ℝ) =ᵐ[ProbabilityTheory.expMeasure 1] Set.Ioi a := by
    have hdiff : (Set.Ici a : Set ℝ) \ Set.Ioi a ⊆ {a} := by
      intro x ⟨hx1, hx2⟩
      simp only [Set.mem_Ici, Set.mem_Ioi, not_lt] at hx1 hx2
      exact le_antisymm hx2 hx1
    have hnull1 : (ProbabilityTheory.expMeasure 1) ((Set.Ici a : Set ℝ) \ Set.Ioi a) = 0 :=
      measure_mono_null hdiff (measure_singleton a)
    have hnull2 : (ProbabilityTheory.expMeasure 1) (Set.Ioi a \ Set.Ici a) = 0 := by
      rw [Set.sdiff_eq_empty.mpr Set.Ioi_subset_Ici_self, measure_empty]
    exact ae_eq_set.mpr ⟨hnull1, hnull2⟩
  rw [setIntegral_congr_set hae]
  have hsub := TauCeti.Probability.map_sub_cond_expMeasure one_pos ha
  have hcond_eq : (ProbabilityTheory.expMeasure 1)[|Set.Ioi a] =
      (ProbabilityTheory.expMeasure 1).map (fun y ↦ y + a) := by
    calc
      (ProbabilityTheory.expMeasure 1)[|Set.Ioi a]
        = ((ProbabilityTheory.expMeasure 1)[|Set.Ioi a]).map (fun x ↦ (x - a) + a) := by
            simp [sub_add_cancel]
      _ = (((ProbabilityTheory.expMeasure 1)[|Set.Ioi a]).map (fun x ↦ x - a)).map
            (fun y ↦ y + a) :=
            (Measure.map_map (measurable_id.add_const a) (measurable_id.sub_const a)).symm
      _ = (ProbabilityTheory.expMeasure 1).map (fun y ↦ y + a) := by rw [hsub]
  have hmeas_ne : (ProbabilityTheory.expMeasure 1) (Set.Ioi a) ≠ 0 := by
    rw [TauCeti.Probability.measure_Ioi_expMeasure one_pos a, ite_eq_left ha]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hset : ∫ x in Set.Ioi a, Real.exp (-α * x) ∂(ProbabilityTheory.expMeasure 1) =
      ((ProbabilityTheory.expMeasure 1) (Set.Ioi a)).toReal *
        ∫ x, Real.exp (-α * x) ∂((ProbabilityTheory.expMeasure 1)[|Set.Ioi a]) := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      mul_inv_cancel_left₀ (ENNReal.toReal_ne_zero.mpr ⟨hmeas_ne, measure_ne_top _ _⟩)]
  have hmap_add : Measurable (fun y : ℝ ↦ y + a) := measurable_id.add_const a
  rw [hset, hcond_eq, integral_map hmap_add.aemeasurable (by fun_prop)]
  have hfun : (fun y : ℝ ↦ Real.exp (-α * (y + a))) =
      (fun y : ℝ ↦ Real.exp (-α * a) * Real.exp (-α * y)) := by
    funext y
    rw [← Real.exp_add]
    ring_nf
  rw [hfun, integral_const_mul]
  have hmgf : ∫ y, Real.exp (-α * y) ∂(ProbabilityTheory.expMeasure 1) = (1 + α)⁻¹ := by
    have h := TauCeti.Probability.mgf_id_expMeasure (r := 1) (t := -α) one_pos (by linarith)
    rw [ProbabilityTheory.mgf] at h
    simpa [sub_neg_eq_add] using h
  rw [hmgf, TauCeti.Probability.measure_Ioi_expMeasure one_pos a, ite_eq_left ha,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hexp_mul : Real.exp (-(1 * a)) * Real.exp (-α * a) = Real.exp (-(1 + α) * a) := by
    rw [← Real.exp_add]
    ring_nf
  calc
    Real.exp (-(1 * a)) * (Real.exp (-α * a) * (1 + α)⁻¹)
      = (1 + α)⁻¹ * (Real.exp (-(1 * a)) * Real.exp (-α * a)) := by ring
    _ = (1 + α)⁻¹ * Real.exp (-(1 + α) * a) := by rw [hexp_mul]

/-- Nested `n`-dimensional unit-exponential integral with `m ≤ n` upper-tail chain constraints
`c j + γ * ∑_{i > j} e_i ≤ e_j`. -/
noncomputable def expChainIntegral (n m : ℕ) (hm : m ≤ n) (α γ : ℝ) (c : Fin m → ℝ) : ℝ :=
  ∫ e : Fin n → ℝ,
    (∏ i : Fin n, Real.exp (-α * e i)) *
    (∏ j : Fin m,
      if c j + γ * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.val < i.val), e i ≤
          e (Fin.castLE hm j)
      then (1 : ℝ) else 0)
  ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)

private lemma ae_nonneg_pi_expMeasure (n : ℕ) :
    ∀ᵐ e : Fin n → ℝ ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1),
      ∀ i : Fin n, 0 ≤ e i := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  rw [ae_all_iff]
  intro i
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1) i).quasiMeasurePreserving.ae
    ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ h ↦ h.le)

private lemma expChainIntegral_zero_right (n : ℕ) {α : ℝ} (hα : 0 ≤ α) (γ : ℝ)
    (c : Fin 0 → ℝ) :
    expChainIntegral n 0 (Nat.zero_le n) α γ c = (1 + α)⁻¹ ^ n := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  induction n with
  | zero =>
    simp only [expChainIntegral, Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero,
      integral_const, smul_eq_mul]
    simp [measureReal_def]
  | succ n ih =>
    simp only [expChainIntegral, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at ih ⊢
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e0
        (Measure.pi fun _ : Fin (n + 1) ↦ ProbabilityTheory.expMeasure 1)
        ((ProbabilityTheory.expMeasure 1).prod
          (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ ProbabilityTheory.expMeasure 1) 0
    have hfun : (fun e : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), Real.exp (-α * e i)) =
        (fun z : ℝ × (Fin n → ℝ) ↦
          Real.exp (-α * z.1) * ∏ i : Fin n, Real.exp (-α * z.2 i)) ∘ e0 := by
      funext e
      rw [Fin.prod_univ_succ]
      rfl
    have hmap_eq :
        (Measure.pi fun _ : Fin (n + 1) ↦ ProbabilityTheory.expMeasure 1).map e0 =
          (ProbabilityTheory.expMeasure 1).prod
            (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1) :=
      hmp.map_eq
    have hae_prod : AEStronglyMeasurable
        (fun z : ℝ × (Fin n → ℝ) ↦ Real.exp (-α * z.1) * ∏ i : Fin n, Real.exp (-α * z.2 i))
        ((ProbabilityTheory.expMeasure 1).prod
          (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)) := by
      refine ((measurable_const.mul measurable_fst).exp).aestronglyMeasurable.mul ?_
      exact (Finset.measurable_fun_prod Finset.univ fun i _ ↦
        (measurable_const.mul
          ((measurable_pi_apply i).comp measurable_snd)).exp).aestronglyMeasurable
    have hmgf : ∫ x, Real.exp (-α * x) ∂(ProbabilityTheory.expMeasure 1) = (1 + α)⁻¹ := by
      have h := TauCeti.Probability.mgf_id_expMeasure (r := 1) (t := -α) one_pos (by linarith)
      rw [ProbabilityTheory.mgf] at h
      simpa [sub_neg_eq_add] using h
    calc
      ∫ e : Fin (n + 1) → ℝ, ∏ i : Fin (n + 1), Real.exp (-α * e i)
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ ProbabilityTheory.expMeasure 1)
        = ∫ e : Fin (n + 1) → ℝ,
            (fun z : ℝ × (Fin n → ℝ) ↦
              Real.exp (-α * z.1) * ∏ i : Fin n, Real.exp (-α * z.2 i)) (e0 e)
            ∂(Measure.pi fun _ : Fin (n + 1) ↦ ProbabilityTheory.expMeasure 1) := by
            rw [hfun]
            rfl
      _ = ∫ z : ℝ × (Fin n → ℝ),
            Real.exp (-α * z.1) * ∏ i : Fin n, Real.exp (-α * z.2 i)
            ∂((Measure.pi fun _ : Fin (n + 1) ↦ ProbabilityTheory.expMeasure 1).map e0) :=
            (integral_map e0.measurable.aemeasurable (hmap_eq ▸ hae_prod)).symm
      _ = ∫ z : ℝ × (Fin n → ℝ),
            Real.exp (-α * z.1) * ∏ i : Fin n, Real.exp (-α * z.2 i)
            ∂((ProbabilityTheory.expMeasure 1).prod
              (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)) := by
            rw [hmap_eq]
      _ = (∫ x, Real.exp (-α * x) ∂(ProbabilityTheory.expMeasure 1)) *
            (∫ e' : Fin n → ℝ, ∏ i : Fin n, Real.exp (-α * e' i)
              ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)) :=
            integral_prod_mul (fun x : ℝ ↦ Real.exp (-α * x))
              (fun e' : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-α * e' i))
      _ = (1 + α)⁻¹ ^ (n + 1) := by rw [hmgf, ih, pow_succ']

private lemma expChainIntegral_succ_succ (n m : ℕ) (hm : m + 1 ≤ n + 1) {α γ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (c : Fin (m + 1) → ℝ) (hc : ∀ j, 0 ≤ c j) :
    expChainIntegral (n + 1) (m + 1) hm α γ c =
      ((1 + α)⁻¹ * Real.exp (-(1 + α) * c 0)) *
        expChainIntegral n m (Nat.succ_le_succ_iff.mp hm) (α + (1 + α) * γ) γ
          (fun j ↦ c j.succ) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hmn : m ≤ n := Nat.succ_le_succ_iff.mp hm
  let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e0
      (Measure.pi fun _ : Fin (n + 1) ↦ ProbabilityTheory.expMeasure 1)
      ((ProbabilityTheory.expMeasure 1).prod
        (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)) :=
    MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ ProbabilityTheory.expMeasure 1) 0
  let F : ℝ → (Fin n → ℝ) → ℝ := fun x e' ↦
    (Real.exp (-α * x) * (if c 0 + γ * ∑ i : Fin n, e' i ≤ x then (1 : ℝ) else 0)) *
    ((∏ i : Fin n, Real.exp (-α * e' i)) *
      (∏ j : Fin m,
        if c j.succ + γ * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.val < i.val), e' i ≤
            e' (Fin.castLE hmn j)
        then (1 : ℝ) else 0))
  have hfun : (fun e : Fin (n + 1) → ℝ ↦
      (∏ i : Fin (n + 1), Real.exp (-α * e i)) *
      (∏ j : Fin (m + 1),
        if c j + γ * ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ j.val < i.val), e i ≤
            e (Fin.castLE hm j)
        then (1 : ℝ) else 0)) = (fun z : ℝ × (Fin n → ℝ) ↦ F z.1 z.2) ∘ e0 := by
    funext e
    dsimp only [Function.comp_apply, F]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hsum0 : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (0 : Fin (m + 1)).val < i.val),
        e i) = ∑ i : Fin n, e i.succ := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i.val - 1, by
        have hi' := (Finset.mem_filter.mp hi).2
        have hilt := i.isLt
        omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        simp only [Fin.val_zero] at ha' hb'
        have hval := congrArg Fin.val hab
        simp only at hval
        ext
        omega
      · intro b _
        refine ⟨b.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos b.val⟩, ?_⟩
        ext
        simp
      · intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        simp only [Fin.val_zero] at hi'
        congr 1
        ext
        simp only [Fin.succ_mk, Fin.val_mk]
        omega
    have hprod_tail :
        (∏ j : Fin m,
          if c j.succ + γ *
              ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ j.succ.val < i.val), e i ≤
              e (Fin.castLE hm j.succ)
          then (1 : ℝ) else 0) =
        (∏ j : Fin m,
          if c j.succ + γ *
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.val < i.val), e i.succ ≤
              e (Fin.castLE hmn j).succ
          then (1 : ℝ) else 0) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hsumj :
          (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ j.succ.val < i.val), e i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.val < i.val), e i.succ := by
        refine Finset.sum_bij (fun i hi ↦ ⟨i.val - 1, by
          have hi' := (Finset.mem_filter.mp hi).2
          have hilt := i.isLt
          omega⟩) ?_ ?_ ?_ ?_
        · intro i hi
          have hi' := (Finset.mem_filter.mp hi).2
          simp only [Fin.val_succ] at hi'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          simp only [Fin.val_succ] at ha' hb'
          have hval := congrArg Fin.val hab
          simp only at hval
          ext
          omega
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          refine ⟨b.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_lt_succ hb⟩, ?_⟩
          ext
          simp
        · intro i hi
          have hi' := (Finset.mem_filter.mp hi).2
          simp only [Fin.val_succ] at hi'
          congr 1
          ext
          simp only [Fin.succ_mk, Fin.val_mk]
          omega
      rw [hsumj]
      rfl
    rw [hsum0, hprod_tail]
    have hidx0 : Fin.castLE hm (0 : Fin (m + 1)) = 0 := rfl
    rw [hidx0]
    change (Real.exp (-α * e 0) * ∏ i : Fin n, Real.exp (-α * e i.succ)) *
        ((if c 0 + γ * ∑ i : Fin n, e i.succ ≤ e 0 then (1 : ℝ) else 0) *
          ∏ j : Fin m,
            if c j.succ + γ *
                ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.val < i.val), e i.succ ≤
                e (Fin.castLE hmn j).succ
            then (1 : ℝ) else 0) =
      (Real.exp (-α * e 0) * (if c 0 + γ * ∑ i : Fin n, e i.succ ≤ e 0 then (1 : ℝ) else 0)) *
        ((∏ i : Fin n, Real.exp (-α * e i.succ)) *
          ∏ j : Fin m,
            if c j.succ + γ *
                ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.val < i.val), e i.succ ≤
                e (Fin.castLE hmn j).succ
            then (1 : ℝ) else 0)
    ring
  have hF_meas : AEStronglyMeasurable (fun z : ℝ × (Fin n → ℝ) ↦ F z.1 z.2)
      ((ProbabilityTheory.expMeasure 1).prod
        (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)) := by
    classical
    refine AEStronglyMeasurable.mul ?_ ?_
    · refine AEStronglyMeasurable.mul
        ((measurable_const.mul measurable_fst).exp).aestronglyMeasurable ?_
      exact (Measurable.ite (measurableSet_le
        (measurable_const.add ((Finset.measurable_sum _ fun i _ ↦
          (measurable_pi_apply i).comp measurable_snd).const_mul _))
        measurable_fst) measurable_const measurable_const).aestronglyMeasurable
    · refine AEStronglyMeasurable.mul
        ((Finset.measurable_fun_prod Finset.univ fun i _ ↦
          (measurable_const.mul
            ((measurable_pi_apply i).comp measurable_snd)).exp).aestronglyMeasurable)
        ((Finset.measurable_fun_prod Finset.univ fun j _ ↦
          Measurable.ite (measurableSet_le
            (measurable_const.add ((Finset.measurable_sum _ fun i _ ↦
              (measurable_pi_apply i).comp measurable_snd).const_mul _))
            ((measurable_pi_apply (Fin.castLE hmn j)).comp measurable_snd))
            measurable_const measurable_const).aestronglyMeasurable)
  have hmap_eq :
      (Measure.pi fun _ : Fin (n + 1) ↦ ProbabilityTheory.expMeasure 1).map e0 =
        (ProbabilityTheory.expMeasure 1).prod
          (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1) :=
    hmp.map_eq
  have hint_step :
      expChainIntegral (n + 1) (m + 1) hm α γ c =
        ∫ z : ℝ × (Fin n → ℝ), F z.1 z.2
          ∂((ProbabilityTheory.expMeasure 1).prod
            (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)) := by
    rw [expChainIntegral]
    calc
      ∫ e : Fin (n + 1) → ℝ,
          (∏ i : Fin (n + 1), Real.exp (-α * e i)) *
          (∏ j : Fin (m + 1),
            if c j + γ * ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ j.val < i.val), e i ≤
                e (Fin.castLE hm j)
            then (1 : ℝ) else 0)
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ ProbabilityTheory.expMeasure 1)
        = ∫ e : Fin (n + 1) → ℝ, F (e0 e).1 (e0 e).2
            ∂(Measure.pi fun _ : Fin (n + 1) ↦ ProbabilityTheory.expMeasure 1) := by
            rw [hfun]
            rfl
      _ = ∫ z : ℝ × (Fin n → ℝ), F z.1 z.2
            ∂((Measure.pi fun _ : Fin (n + 1) ↦ ProbabilityTheory.expMeasure 1).map e0) :=
            (integral_map e0.measurable.aemeasurable (hmap_eq ▸ hF_meas)).symm
      _ = ∫ z : ℝ × (Fin n → ℝ), F z.1 z.2
            ∂((ProbabilityTheory.expMeasure 1).prod
              (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)) := by
            rw [hmap_eq]
  rw [hint_step]
  have hF_int : Integrable (fun z : ℝ × (Fin n → ℝ) ↦ F z.1 z.2)
      ((ProbabilityTheory.expMeasure 1).prod
        (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)) := by
    refine Integrable.of_bound hF_meas 1 ?_
    have hae_x : ∀ᵐ z ∂((ProbabilityTheory.expMeasure 1).prod
        (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)), 0 ≤ z.1 :=
      Measure.quasiMeasurePreserving_fst.ae
        ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ h ↦ h.le)
    have hae_e : ∀ᵐ z ∂((ProbabilityTheory.expMeasure 1).prod
        (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1)), ∀ i : Fin n, 0 ≤ z.2 i :=
      Measure.quasiMeasurePreserving_snd.ae (ae_nonneg_pi_expMeasure n)
    filter_upwards [hae_x, hae_e] with z hzx hze
    have h1 : ‖Real.exp (-α * z.1)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : ‖if c 0 + γ * ∑ i : Fin n, z.2 i ≤ z.1 then (1 : ℝ) else 0‖ ≤ 1 := by
      split_ifs <;> norm_num
    have h3 : ‖∏ i : Fin n, Real.exp (-α * z.2 i)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ (Real.exp_pos _).le)]
      exact Finset.prod_le_one₀ (fun i _ ↦ (Real.exp_pos _).le)
        fun i _ ↦ Real.exp_le_one_iff.mpr (by nlinarith [hze i])
    have h4 : ‖∏ j : Fin m,
        if c j.succ + γ * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.val < i.val), z.2 i ≤
            z.2 (Fin.castLE hmn j)
        then (1 : ℝ) else 0‖ ≤ 1 := by
      have hprod_nonneg : 0 ≤ ∏ j : Fin m,
          if c j.succ + γ * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.val < i.val), z.2 i ≤
              z.2 (Fin.castLE hmn j)
          then (1 : ℝ) else 0 :=
        Finset.prod_nonneg fun j _ ↦ by split_ifs <;> norm_num
      rw [Real.norm_of_nonneg hprod_nonneg]
      exact Finset.prod_le_one₀ (fun j _ ↦ by split_ifs <;> norm_num) fun j _ ↦ by
        split_ifs <;> norm_num
    have h12 : ‖Real.exp (-α * z.1)‖ *
        ‖if c 0 + γ * ∑ i : Fin n, z.2 i ≤ z.1 then (1 : ℝ) else 0‖ ≤ 1 :=
      (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h34 : ‖∏ i : Fin n, Real.exp (-α * z.2 i)‖ * ‖∏ j : Fin m,
        if c j.succ + γ * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.val < i.val), z.2 i ≤
            z.2 (Fin.castLE hmn j)
        then (1 : ℝ) else 0‖ ≤ 1 :=
      (mul_le_mul h3 h4 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul]
    exact (mul_le_mul h12 h34 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).trans_eq
      (one_mul 1)
  rw [integral_prod_symm _ hF_int]
  have hcongr : (fun e' : Fin n → ℝ ↦ ∫ x, F x e' ∂(ProbabilityTheory.expMeasure 1)) =ᵐ[
      Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1]
      (fun e' : Fin n → ℝ ↦
        ((1 + α)⁻¹ * Real.exp (-(1 + α) * c 0)) *
          ((∏ i : Fin n, Real.exp (-(α + (1 + α) * γ) * e' i)) *
            (∏ j : Fin m,
              if c j.succ + γ *
                  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.val < i.val), e' i ≤
                  e' (Fin.castLE hmn j)
              then (1 : ℝ) else 0))) := by
    filter_upwards [ae_nonneg_pi_expMeasure n] with e' he'
    dsimp only [F]
    rw [integral_mul_const]
    have ha_nonneg : 0 ≤ c 0 + γ * ∑ i : Fin n, e' i :=
      add_nonneg (hc 0) (mul_nonneg hγ (Finset.sum_nonneg fun i _ ↦ he' i))
    rw [integral_exp_mul_indicator_Ici hα ha_nonneg]
    have hexp_split :
        Real.exp (-(1 + α) * (c 0 + γ * ∑ i : Fin n, e' i)) *
          (∏ i : Fin n, Real.exp (-α * e' i)) =
          Real.exp (-(1 + α) * c 0) *
            (∏ i : Fin n, Real.exp (-(α + (1 + α) * γ) * e' i)) := by
      have hprod_exp :
          Real.exp (-(1 + α) * (γ * ∑ i : Fin n, e' i)) =
            ∏ i : Fin n, Real.exp (-(1 + α) * γ * e' i) := by
        rw [Finset.mul_sum, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        ring_nf
      calc
        Real.exp (-(1 + α) * (c 0 + γ * ∑ i : Fin n, e' i)) *
            (∏ i : Fin n, Real.exp (-α * e' i))
          = Real.exp (-(1 + α) * c 0) *
              (Real.exp (-(1 + α) * (γ * ∑ i : Fin n, e' i)) *
                ∏ i : Fin n, Real.exp (-α * e' i)) := by
              rw [mul_add, Real.exp_add, mul_assoc]
        _ = Real.exp (-(1 + α) * c 0) *
              ((∏ i : Fin n, Real.exp (-(1 + α) * γ * e' i)) *
                ∏ i : Fin n, Real.exp (-α * e' i)) := by
              rw [hprod_exp]
        _ = Real.exp (-(1 + α) * c 0) *
              (∏ i : Fin n, Real.exp (-(α + (1 + α) * γ) * e' i)) := by
              rw [← Finset.prod_mul_distrib]
              congr 1
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [← Real.exp_add]
              ring_nf
    let tail : ℝ := ∏ j : Fin m,
      if c j.succ + γ * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.val < i.val), e' i ≤
          e' (Fin.castLE hmn j)
      then (1 : ℝ) else 0
    change (1 + α)⁻¹ * Real.exp (-(1 + α) * (c 0 + γ * ∑ i : Fin n, e' i)) *
        ((∏ i : Fin n, Real.exp (-α * e' i)) * tail) =
      ((1 + α)⁻¹ * Real.exp (-(1 + α) * c 0)) *
        ((∏ i : Fin n, Real.exp (-(α + (1 + α) * γ) * e' i)) * tail)
    calc
      (1 + α)⁻¹ * Real.exp (-(1 + α) * (c 0 + γ * ∑ i : Fin n, e' i)) *
          ((∏ i : Fin n, Real.exp (-α * e' i)) * tail)
        = (1 + α)⁻¹ * (Real.exp (-(1 + α) * (c 0 + γ * ∑ i : Fin n, e' i)) *
            (∏ i : Fin n, Real.exp (-α * e' i))) * tail := by ring
      _ = (1 + α)⁻¹ * (Real.exp (-(1 + α) * c 0) *
            (∏ i : Fin n, Real.exp (-(α + (1 + α) * γ) * e' i))) * tail := by
            rw [hexp_split]
      _ = ((1 + α)⁻¹ * Real.exp (-(1 + α) * c 0)) *
            ((∏ i : Fin n, Real.exp (-(α + (1 + α) * γ) * e' i)) * tail) := by ring
  rw [integral_congr_ae hcongr, integral_const_mul]
  rfl

private lemma nat_mul_succ_div_two_le (m n : ℕ) (h : m ≤ n) :
    m * (m + 1) / 2 ≤ n * m := by
  have h1 : m * (m + 1) / 2 ≤ m * m := by
    induction m with
    | zero => simp
    | succ k ih =>
      have hk1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [hk1, Nat.add_mul_div_left _ _ zero_lt_two]
      have hk2 : k * k + (k + 1) ≤ (k + 1) * (k + 1) := by nlinarith
      omega
  exact h1.trans (Nat.mul_le_mul_right m h)

private lemma nat_succ_tri_sub (m n : ℕ) (h : m + 1 ≤ n + 1) :
    n + (n * m - m * (m + 1) / 2) = (n + 1) * (m + 1) - (m + 1) * (m + 2) / 2 := by
  have hmn : m ≤ n := Nat.succ_le_succ_iff.mp h
  have hdiv1 : m * (m + 1) / 2 ≤ n * m := nat_mul_succ_div_two_le m n hmn
  have hdiv2 : (m + 1) * (m + 2) / 2 ≤ (n + 1) * (m + 1) :=
    nat_mul_succ_div_two_le (m + 1) (n + 1) h
  have htri : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
    have h1 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
    rw [h1, Nat.add_mul_div_left _ _ zero_lt_two]
  have hmul : (n + 1) * (m + 1) = n + n * m + (m + 1) := by ring
  omega

/-- Closed-form evaluation of `expChainIntegral n m hm α γ c` for `m ≤ n`, `0 ≤ α`, `0 ≤ γ`,
and nonnegative thresholds `c : Fin m → ℝ`. -/
theorem expChainIntegral_eq_closed_form :
    ∀ (m n : ℕ) (hm : m ≤ n) (α γ : ℝ) (_hα : 0 ≤ α) (_hγ : 0 ≤ γ)
      (c : Fin m → ℝ) (_hc : ∀ j, 0 ≤ c j),
      expChainIntegral n m hm α γ c =
        ((1 + α) ^ n * (1 + γ) ^ (n * m - m * (m + 1) / 2))⁻¹ *
          Real.exp (- ∑ j : Fin m, (1 + α) * (1 + γ) ^ j.val * c j)
  | 0, n, hm, α, γ, hα, _, c, _ => by
    have hzero : hm = Nat.zero_le n := Subsingleton.elim _ _
    subst hzero
    rw [expChainIntegral_zero_right n hα γ c]
    simp [inv_pow]
  | m + 1, 0, hm, _, _, _, _, _, _ =>
    False.elim (Nat.not_succ_le_zero m hm)
  | m + 1, n + 1, hm, α, γ, hα, hγ, c, hc => by
    have hmn : m ≤ n := Nat.succ_le_succ_iff.mp hm
    have hα' : 0 ≤ α + (1 + α) * γ := add_nonneg hα (mul_nonneg (by linarith) hγ)
    rw [expChainIntegral_succ_succ n m hm hα hγ c hc,
      expChainIntegral_eq_closed_form m n hmn (α + (1 + α) * γ) γ hα' hγ
        (fun j ↦ c j.succ) (fun j ↦ hc j.succ)]
    have h1α : 1 + (α + (1 + α) * γ) = (1 + α) * (1 + γ) := by ring
    have hsum : ∑ j : Fin (m + 1), (1 + α) * (1 + γ) ^ j.val * c j =
        (1 + α) * c 0 +
          ∑ j : Fin m, (1 + (α + (1 + α) * γ)) * (1 + γ) ^ j.val * c j.succ := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, h1α]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hexp : Real.exp (-(1 + α) * c 0) *
        Real.exp (- ∑ j : Fin m, (1 + (α + (1 + α) * γ)) * (1 + γ) ^ j.val * c j.succ) =
        Real.exp (- ∑ j : Fin (m + 1), (1 + α) * (1 + γ) ^ j.val * c j) := by
      rw [← Real.exp_add, hsum]
      ring_nf
    have hpow : (1 + α) * (((1 + α) * (1 + γ)) ^ n *
        (1 + γ) ^ (n * m - m * (m + 1) / 2)) =
        (1 + α) ^ (n + 1) * (1 + γ) ^ ((n + 1) * (m + 1) - (m + 1) * (m + 2) / 2) := by
      have hexp_nat : n + (n * m - m * (m + 1) / 2) =
          (n + 1) * (m + 1) - (m + 1) * (m + 2) / 2 :=
        nat_succ_tri_sub m n hm
      calc
        (1 + α) * (((1 + α) * (1 + γ)) ^ n * (1 + γ) ^ (n * m - m * (m + 1) / 2))
          = (1 + α) * ((1 + α) ^ n * (1 + γ) ^ n * (1 + γ) ^ (n * m - m * (m + 1) / 2)) := by
              rw [mul_pow]
        _ = ((1 + α) * (1 + α) ^ n) * ((1 + γ) ^ n * (1 + γ) ^ (n * m - m * (m + 1) / 2)) := by
              ring
        _ = (1 + α) ^ (n + 1) * (1 + γ) ^ (n + (n * m - m * (m + 1) / 2)) := by
              rw [← pow_succ', ← pow_add]
        _ = (1 + α) ^ (n + 1) * (1 + γ) ^ ((n + 1) * (m + 1) - (m + 1) * (m + 2) / 2) := by
              rw [hexp_nat]
    rw [h1α]
    calc
      (1 + α)⁻¹ * Real.exp (-(1 + α) * c 0) *
          ((((1 + α) * (1 + γ)) ^ n * (1 + γ) ^ (n * m - m * (m + 1) / 2))⁻¹ *
            Real.exp (- ∑ j : Fin m, ((1 + α) * (1 + γ)) * (1 + γ) ^ j.val * c j.succ))
        = ((1 + α) * (((1 + α) * (1 + γ)) ^ n * (1 + γ) ^ (n * m - m * (m + 1) / 2)))⁻¹ *
            (Real.exp (-(1 + α) * c 0) *
              Real.exp (- ∑ j : Fin m, ((1 + α) * (1 + γ)) * (1 + γ) ^ j.val * c j.succ)) := by
            rw [mul_inv_rev, mul_inv_rev]
            ring
      _ = ((1 + α) ^ (n + 1) * (1 + γ) ^ ((n + 1) * (m + 1) - (m + 1) * (m + 2) / 2))⁻¹ *
            Real.exp (- ∑ j : Fin (m + 1), (1 + α) * (1 + γ) ^ j.val * c j) := by
            rw [hpow]
            congr 1
            simpa [h1α] using hexp

end Papers.arxiv_2302_12489
