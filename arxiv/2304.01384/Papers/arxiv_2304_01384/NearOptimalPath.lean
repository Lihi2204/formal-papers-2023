module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.LaplacePrinciple
public import Papers.arxiv_2304_01384.RateFunction

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Self-Interacting Markov Chains: Near-Optimal Nondegenerate Time-Reversed Control

This module formalizes Section 5 Subsections 5.1–5.2 (`\label{sec:prelimest}` through
`\label{subsec:non-degen}`, `main.tex`, lines 1106–1326) together with the relative-entropy
perturbation, interval-averaging, matrix disintegration, time-reversed ODE, and Grönwall
comparison estimates needed for Steps 2–3 in `Papers.arxiv_2304_01384.NearOptimalControl`, of
Amarjit Budhiraja, Adam Waterbury, and Pavlos Zoubouloglou, *Large deviations for empirical measures
of self-interacting Markov chains* (`arXiv:2304.01384`). All results hold under standard Lean
axioms.

## Main declarations and source correspondence

- Finite-state KL bounds, disintegration, and interval averages:
  `klDiv_convexCombProb_le`, `klDiv_le_ofReal_abs_log_of_lower`, `abs_log_sub_log_le`,
  `abs_toReal_klDiv_sub_le_of_lower`, `abs_mul_log_div_sub_le`, `abs_toReal_klDiv_sub_le_joint`,
  `probOfIntervalAvg`, `l1Dist_probOfIntervalAvg_le`, `measurable_probOfIntervalAvg`,
  `klDiv_probOfIntervalAvg_le`, `disintegrateMatrix`, `isStationaryMeasure_disintegrateMatrix`,
  `isIrreducible_disintegrateMatrix`, `eq_of_isStationaryMeasure_of_isIrreducible`.
- Time-reversed ODE solution and Grönwall comparison:
  `timeRevODESolution`, `probMass_timeRevODESolution`, `continuousOn_probMass_timeRevODESolution`,
  `timeRevODESolution_integral_eq`, `l1Dist_timeRevODESolution_le_two_mul`, `gronwall_integral_le`,
  `gronwall_l1Dist_timeRevODE`, `l1Dist_timeRevODE_le_of_forcing_bound`,
  `continuous_timeRevODESolution`.
- `main.tex`, Subsection 5.1 (`\label{sec:prelimest}`,
  `\eqref{eq:300}`, `\eqref{eq:301}`, lines 1106–1143): `laplaceDual_simcRate_ne_top`,
  `laplaceDual_simcRate_ne_bot`, `exists_nearOptimal_admissibleControl`.
- Subsection 5.2, Step 1 (`\label{subsec:non-degen}`, `\eqref{eq:dGpi}`–`\eqref{eq:1945aaa}`,
  lines 1145–1326): `exists_nondegenerate_timeReversed_control`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Relative Entropy Perturbation Estimates, Interval Averages, and Irreducible Kernels -/

section KLAndDisintegration

theorem integral_finset_sum_prob {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by classical
  have h : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun a ↦ ∑ i ∈ t, f i a) μ ∧
        ∫ a, (∑ i ∈ t, f i a) ∂μ = ∑ i ∈ t, ∫ a, f i a ∂μ := fun t ↦
    Finset.induction_on t (fun _ ↦ ⟨integrable_zero _ _ _, by simp⟩) fun i u hiu ih htu ↦ by
      have hi := htu i (Finset.mem_insert_self i u)
      have hu := ih fun j hj ↦ htu j (Finset.mem_insert_of_mem hj)
      simp_rw [Finset.sum_insert hiu]
      exact ⟨hi.add hu.1, (integral_add hi hu.1).trans (congrArg _ hu.2)⟩
  exact (h s hf).2

private theorem continuousOn_finset_sum_loc {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {t : Set α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) t := by classical
  exact Finset.induction_on s (fun _ ↦ continuousOn_const) (fun i u hiu ih htu ↦ by
    simp_rw [Finset.sum_insert hiu]; exact (htu i (Finset.mem_insert_self i u)).add
      (ih fun j hj ↦ htu j (Finset.mem_insert_of_mem hj))) hf

theorem integrableOn_Icc_of_measurable_bounded {f : ℝ → ℝ} (hf : Measurable f)
    {a b C : ℝ} (hC : ∀ x ∈ Set.Icc a b, |f x| ≤ C) : IntegrableOn f (Set.Icc a b) :=
  ⟨hf.aestronglyMeasurable, HasFiniteIntegral.restrict_of_bounded (C := C) measure_Icc_lt_top
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hC x hx)⟩

theorem integrableOn_Icc_probMass {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {η : ℝ → ProbabilityMeasure α} (hη : Measurable η) (a : α)
    (u v : ℝ) : IntegrableOn (fun r ↦ probMass (η r) a) (Set.Icc u v) :=
  integrableOn_Icc_of_measurable_bounded ((measurable_iff_forall_probMass.mp hη) a) (C := 1)
    fun r _ ↦ by rw [abs_of_nonneg (probMass_nonneg (η r) a)]; exact probMass_le_one (η r) a

theorem setIntegral_Icc_sub_Icc {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hg : IntegrableOn g (Set.Icc a c)) :
    (∫ r in Set.Icc a c, g r) - (∫ r in Set.Icc a b, g r) = ∫ r in Set.Ioc b c, g r := by
  have hdisj : Disjoint (Set.Icc a b) (Set.Ioc b c) :=
    Set.disjoint_left.mpr fun r (h1 : r ∈ Set.Icc a b) (h2 : r ∈ Set.Ioc b c) ↦ h2.1.not_ge h1.2
  rw [show Set.Icc a c = Set.Icc a b ∪ Set.Ioc b c from (Set.Icc_union_Ioc_eq_Icc hab hbc).symm,
    setIntegral_union hdisj measurableSet_Ioc (hg.mono_set (Set.Icc_subset_Icc_right hbc))
      (hg.mono_set fun r hr ↦ ⟨hab.trans hr.1.le, hr.2⟩), add_sub_cancel_left]

theorem setIntegral_Icc_shift (g : ℝ → ℝ) (s : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ u in Set.Icc s (s + κ), g u = ∫ r in Set.Icc 0 κ, g (s + r) := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hκ]
  have h := intervalIntegral.integral_comp_add_right g s (a := (0 : ℝ)) (b := κ)
  rw [zero_add, add_comm κ s] at h
  exact h.symm.trans (intervalIntegral.integral_congr fun r _ ↦ by rw [add_comm])

theorem setIntegral_Icc_shift_sub {g : ℝ → ℝ} {u v κ : ℝ} (huv : u ≤ v) (hκ : 0 ≤ κ)
    (hg : IntegrableOn g (Set.Icc u (v + κ))) :
    (∫ r in Set.Icc u (u + κ), g r) - (∫ r in Set.Icc v (v + κ), g r) =
      (∫ r in Set.Icc u v, g r) - (∫ r in Set.Icc (u + κ) (v + κ), g r) := by
  have hI : ∀ c d : ℝ, u ≤ c → c ≤ d → d ≤ v + κ → IntervalIntegrable g volume c d :=
    fun c d huc hcd hdv ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
      (hg.mono_set fun r hr ↦ ⟨huc.trans hr.1, hr.2.trans hdv⟩)
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hI u (u + κ) le_rfl (by linarith) (by linarith))
    (hI (u + κ) (v + κ) (by linarith) (by linarith) le_rfl)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hI u v le_rfl huv (by linarith)) (hI v (v + κ) huv (by linarith) le_rfl)
  rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_of_le (by linarith)] at h1
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_of_le (by linarith)] at h2
  simp_rw [← integral_Icc_eq_integral_Ioc] at h1 h2; linarith

theorem fstProb_convexCombProb {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (γ₁ γ₂ : ProbabilityMeasure (S × S)) :
    fstProb (convexCombProb κ hκ0 hκ1 γ₁ γ₂) =
      convexCombProb κ hκ0 hκ1 (fstProb γ₁) (fstProb γ₂) := by
  cases nonempty_fintype S; refine ext_probMass fun x ↦ ?_
  rw [probMass_fstProb, probMass_convexCombProb]; simp_rw [probMass_convexCombProb]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← probMass_fstProb,
    ← probMass_fstProb]

theorem sndProb_convexCombProb {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (γ₁ γ₂ : ProbabilityMeasure (S × S)) :
    sndProb (convexCombProb κ hκ0 hκ1 γ₁ γ₂) =
      convexCombProb κ hκ0 hκ1 (sndProb γ₁) (sndProb γ₂) := by
  cases nonempty_fintype S; refine ext_probMass fun y ↦ ?_
  rw [probMass_sndProb, probMass_convexCombProb]; simp_rw [probMass_convexCombProb]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← probMass_sndProb,
    ← probMass_sndProb]

theorem sum_abs_probMass_semiDirectProb_sub_le {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (μ₁ μ₂ : ProbabilityMeasure S)
    {K₁ K₂ : Matrix S S ℝ} (hK₁ : IsStochasticMatrix K₁) (hK₂ : IsStochasticMatrix K₂) :
    ∑ p : S × S, |probMass (semiDirectProb μ₁ K₁ hK₁) p -
        probMass (semiDirectProb μ₂ K₂ hK₂) p| ≤
      l1Dist μ₁ μ₂ + ∑ x : S, ∑ y : S, |K₁ x y - K₂ x y| := by
  rw [Fintype.sum_prod_type, l1Dist_eq_sum]
  calc ∑ x : S, ∑ y : S, |probMass (semiDirectProb μ₁ K₁ hK₁) (x, y) -
          probMass (semiDirectProb μ₂ K₂ hK₂) (x, y)|
      ≤ ∑ x : S, ∑ y : S, (|probMass μ₁ x - probMass μ₂ x| * K₁ x y +
          probMass μ₂ x * |K₁ x y - K₂ x y|) :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
          rw [probMass_semiDirectProb, probMass_semiDirectProb,
            show probMass μ₁ x * K₁ x y - probMass μ₂ x * K₂ x y =
              (probMass μ₁ x - probMass μ₂ x) * K₁ x y + probMass μ₂ x * (K₁ x y - K₂ x y) by ring]
          exact (abs_add_le _ _).trans_eq (by
            rw [abs_mul, abs_mul, abs_of_nonneg (hK₁.nonneg x y),
              abs_of_nonneg (probMass_nonneg μ₂ x)])
    _ ≤ ∑ x : S, (|probMass μ₁ x - probMass μ₂ x| + ∑ y : S, |K₁ x y - K₂ x y|) :=
        Finset.sum_le_sum fun x _ ↦ by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hK₁.row_sum x, mul_one, ← Finset.mul_sum]
          exact add_le_add_right (mul_le_of_le_one_left
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (probMass_le_one μ₂ x)) _
    _ = _ := Finset.sum_add_distrib

/-- Joint convexity of relative entropy for two-point convex combinations of probability measures.
-/
theorem klDiv_convexCombProb_le {α : Type*} [MeasurableSpace α] {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ1 : κ ≤ 1) (ν₁ ν₂ μ₁ μ₂ : ProbabilityMeasure α) :
    klDiv (convexCombProb κ hκ0 hκ1 ν₁ ν₂ : Measure α)
        (convexCombProb κ hκ0 hκ1 μ₁ μ₂ : Measure α) ≤
      ENNReal.ofReal κ * klDiv (ν₁ : Measure α) (μ₁ : Measure α) +
        ENNReal.ofReal (1 - κ) * klDiv (ν₂ : Measure α) (μ₂ : Measure α) := by
  let a : ℝ≥0 := ⟨κ, hκ0⟩; let b : ℝ≥0 := ⟨1 - κ, sub_nonneg.mpr hκ1⟩
  have ha : ENNReal.ofReal κ = (a : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hκ0
  have hb : ENNReal.ofReal (1 - κ) = (b : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hκ1)
  have hsmul : ∀ m₁ m₂ : ProbabilityMeasure α,
      (convexCombProb κ hκ0 hκ1 m₁ m₂ : Measure α) = a • (m₁ : Measure α) + b • (m₂ : Measure α) :=
    fun m₁ m₂ ↦ by
      ext s _
      change ((ENNReal.ofReal κ • (m₁ : Measure α) +
        ENNReal.ofReal (1 - κ) • (m₂ : Measure α)) s) = _
      rw [ha, hb]; rfl
  have hmain := InformationTheory.klDiv_smul_add_smul_le_add (μ₁ := (ν₁ : Measure α))
    (μ₂ := (ν₂ : Measure α)) (ν₁ := (μ₁ : Measure α)) (ν₂ := (μ₂ : Measure α))
    (NNReal.eq (add_sub_cancel κ 1) : a + b = 1)
  rwa [← hsmul ν₁ ν₂, ← hsmul μ₁ μ₂, ← ha, ← hb] at hmain

/-- Uniform upper bound $R(\nu \| \mu) \le |\log \delta|$ whenever $\nu$ is supported on a set $E$
on which $\mu \ge \delta \in (0, 1]$. -/
theorem klDiv_le_ofReal_abs_log_of_lower {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {ν μ : ProbabilityMeasure α} {E : Set α} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hsupp : ∀ a ∉ E, probMass ν a = 0)
    (hlow : ∀ a ∈ E, δ ≤ probMass μ a) :
    klDiv (ν : Measure α) (μ : Measure α) ≤ ENNReal.ofReal |Real.log δ| := by classical
  cases nonempty_fintype α
  have hac : ∀ a : α, probMass μ a = 0 → probMass ν a = 0 := fun a hμ ↦
    if ha : a ∈ E then by linarith [hlow a ha] else hsupp a ha
  rw [klDiv_probMeasure_eq_ofReal_sum hac]; refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ a : α, probMass ν a * Real.log (probMass ν a / probMass μ a)
      ≤ ∑ a : α, probMass ν a * |Real.log δ| := Finset.sum_le_sum fun a _ ↦ by
        by_cases hν0 : probMass ν a = 0
        · simp [hν0]
        · have ha : a ∈ E := by by_contra h; exact hν0 (hsupp a h)
          have hνp : 0 < probMass ν a := lt_of_le_of_ne (probMass_nonneg ν a) (Ne.symm hν0)
          refine mul_le_mul_of_nonneg_left ?_ hνp.le
          rw [Real.log_div hν0 (hδ0.trans_le (hlow a ha)).ne',
            abs_of_nonpos (Real.log_nonpos hδ0.le hδ1)]
          linarith [Real.log_nonpos hνp.le (probMass_le_one ν a), Real.log_le_log hδ0 (hlow a ha)]
    _ = |Real.log δ| := by rw [← Finset.sum_mul, sum_probMass, one_mul]

/-- Lipschitz bound $|\log a - \log b| \le r^{-1} |a - b|$ on $[r, \infty)$ for $r > 0$. -/
theorem abs_log_sub_log_le {r a b : ℝ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    |Real.log a - Real.log b| ≤ r⁻¹ * |a - b| := by
  have h1 : ∀ u v : ℝ, r ≤ u → r ≤ v → Real.log u - Real.log v ≤ r⁻¹ * |u - v| := fun u v hu hv ↦ by
    have hup : 0 < u := hr.trans_le hu; have hvp : 0 < v := hr.trans_le hv
    calc Real.log u - Real.log v = Real.log (u / v) := (Real.log_div hup.ne' hvp.ne').symm
      _ ≤ (u - v) / v := (Real.log_le_sub_one_of_pos (div_pos hup hvp)).trans_eq
          (by field_simp [hvp.ne'])
      _ ≤ r⁻¹ * |u - v| := ((div_le_div_of_nonneg_right (le_abs_self _) hvp.le).trans
          (div_le_div_of_nonneg_left (abs_nonneg _) hr hv)).trans_eq
          (by rw [div_eq_mul_inv, mul_comm])
  exact abs_le.mpr ⟨by have := h1 b a hb ha; rw [abs_sub_comm] at this; linarith, h1 a b ha hb⟩

/-- Perturbation bound for relative entropy in its reference argument when both reference measures
are bounded below by $r > 0$ on the support $E$ of $\nu$. -/
theorem abs_toReal_klDiv_sub_le_of_lower {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {ν μ₁ μ₂ : ProbabilityMeasure α} {E : Set α}
    [DecidablePred (· ∈ E)] {r : ℝ} (hr : 0 < r) (hsupp : ∀ a ∉ E, probMass ν a = 0)
    (hlow₁ : ∀ a ∈ E, r ≤ probMass μ₁ a) (hlow₂ : ∀ a ∈ E, r ≤ probMass μ₂ a) :
    |(klDiv (ν : Measure α) (μ₁ : Measure α)).toReal -
        (klDiv (ν : Measure α) (μ₂ : Measure α)).toReal| ≤
      r⁻¹ * ∑ a : α, if a ∈ E then |probMass μ₁ a - probMass μ₂ a| else 0 := by
  have hac₁ : ∀ a, probMass μ₁ a = 0 → probMass ν a = 0 := fun a _ ↦
    if ha : a ∈ E then by linarith [hlow₁ a ha] else hsupp a ha
  have hac₂ : ∀ a, probMass μ₂ a = 0 → probMass ν a = 0 := fun a _ ↦
    if ha : a ∈ E then by linarith [hlow₂ a ha] else hsupp a ha
  rw [klDiv_probMeasure_eq_ofReal_sum hac₁, klDiv_probMeasure_eq_ofReal_sum hac₂,
    ENNReal.toReal_ofReal (sum_probMass_mul_log_div_nonneg hac₁),
    ENNReal.toReal_ofReal (sum_probMass_mul_log_div_nonneg hac₂), ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  by_cases ha : a ∈ E
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h]
    by_cases hν0 : probMass ν a = 0
    · simp [hν0, mul_nonneg (inv_nonneg.mpr hr.le) (abs_nonneg _)]
    · rw [show probMass ν a * Real.log (probMass ν a / probMass μ₁ a) -
          probMass ν a * Real.log (probMass ν a / probMass μ₂ a) =
          probMass ν a * (Real.log (probMass μ₂ a) - Real.log (probMass μ₁ a)) by
            rw [Real.log_div hν0 (hr.trans_le (hlow₁ a ha)).ne',
              Real.log_div hν0 (hr.trans_le (hlow₂ a ha)).ne']; ring,
        abs_mul, abs_of_nonneg (probMass_nonneg ν a), abs_sub_comm]
      exact (mul_le_of_le_one_left (abs_nonneg _) (probMass_le_one ν a)).trans
        (abs_log_sub_log_le hr (hlow₁ a ha) (hlow₂ a ha))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, mul_zero, hsupp a ha]; simp

/-- Joint Lipschitz estimate for $(a, b) \mapsto a \log(a / b)$ on $[\gamma, 1]^2$ with
$\gamma \in (0, 1]$. -/
theorem abs_mul_log_div_sub_le {γ a₁ a₂ b₁ b₂ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (ha₁ : γ ≤ a₁) (ha₁' : a₁ ≤ 1) (ha₂ : γ ≤ a₂) (ha₂' : a₂ ≤ 1)
    (hb₁ : γ ≤ b₁) (hb₁' : b₁ ≤ 1) (hb₂ : γ ≤ b₂) :
    |a₁ * Real.log (a₁ / b₁) - a₂ * Real.log (a₂ / b₂)| ≤
      (2 * |Real.log γ| + γ⁻¹) * (|a₁ - a₂| + |b₁ - b₂|) := by
  have ha₁p : 0 < a₁ := hγ0.trans_le ha₁; have ha₂p : 0 < a₂ := hγ0.trans_le ha₂
  have hb₁p : 0 < b₁ := hγ0.trans_le hb₁; have hb₂p : 0 < b₂ := hγ0.trans_le hb₂
  have hlog : ∀ u, γ ≤ u → u ≤ 1 → |Real.log u| ≤ |Real.log γ| := fun u hu hu1 ↦ by
    rw [abs_of_nonpos (Real.log_nonpos (hγ0.trans_le hu).le hu1),
      abs_of_nonpos (Real.log_nonpos hγ0.le hγ1)]; linarith [Real.log_le_log hγ0 hu]
  have h1 : |Real.log (a₁ / b₁)| ≤ 2 * |Real.log γ| := by
    rw [Real.log_div ha₁p.ne' hb₁p.ne']
    linarith [abs_sub (Real.log a₁) (Real.log b₁), hlog a₁ ha₁ ha₁', hlog b₁ hb₁ hb₁']
  have h2 : |Real.log (a₁ / b₁) - Real.log (a₂ / b₂)| ≤ γ⁻¹ * (|a₁ - a₂| + |b₁ - b₂|) := by
    rw [Real.log_div ha₁p.ne' hb₁p.ne', Real.log_div ha₂p.ne' hb₂p.ne',
      show (Real.log a₁ - Real.log b₁) - (Real.log a₂ - Real.log b₂) =
        (Real.log a₁ - Real.log a₂) - (Real.log b₁ - Real.log b₂) by ring]
    linarith [abs_sub (Real.log a₁ - Real.log a₂) (Real.log b₁ - Real.log b₂),
      abs_log_sub_log_le hγ0 ha₁ ha₂, abs_log_sub_log_le hγ0 hb₁ hb₂]
  rw [show a₁ * Real.log (a₁ / b₁) - a₂ * Real.log (a₂ / b₂) =
    (a₁ - a₂) * Real.log (a₁ / b₁) + a₂ * (Real.log (a₁ / b₁) - Real.log (a₂ / b₂)) by ring]
  have htri : |(a₁ - a₂) * Real.log (a₁ / b₁) + a₂ * (Real.log (a₁ / b₁) - Real.log (a₂ / b₂))| ≤
      |a₁ - a₂| * |Real.log (a₁ / b₁)| + a₂ * |Real.log (a₁ / b₁) - Real.log (a₂ / b₂)| := by
    simpa [abs_mul, abs_of_pos ha₂p] using abs_add_le ((a₁ - a₂) * Real.log (a₁ / b₁))
      (a₂ * (Real.log (a₁ / b₁) - Real.log (a₂ / b₂)))
  linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (a₁ - a₂)),
    mul_le_mul ha₂' h2 (abs_nonneg _) zero_le_one,
    (by positivity : 0 ≤ 2 * |Real.log γ| * |b₁ - b₂|),
    (by positivity : 0 ≤ γ⁻¹ * |a₁ - a₂|), (by positivity : 0 ≤ γ⁻¹ * |b₁ - b₂|)]

/-- Joint Lipschitz estimate for the finite-state KL divergence `(ν, μ) ↦ R(ν ‖ μ).toReal`
when both arguments have common support $E$ and uniform positive mass floor $\gamma \in (0, 1]$
on $E$. -/
theorem abs_toReal_klDiv_sub_le_joint {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {ν₁ ν₂ μ₁ μ₂ : ProbabilityMeasure α} {E : Set α} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hs₁ : ∀ a ∉ E, probMass ν₁ a = 0) (hs₂ : ∀ a ∉ E, probMass ν₂ a = 0)
    (hν₁ : ∀ a ∈ E, γ ≤ probMass ν₁ a) (hν₂ : ∀ a ∈ E, γ ≤ probMass ν₂ a)
    (hμ₁ : ∀ a ∈ E, γ ≤ probMass μ₁ a) (hμ₂ : ∀ a ∈ E, γ ≤ probMass μ₂ a) :
    |(klDiv (ν₁ : Measure α) (μ₁ : Measure α)).toReal -
        (klDiv (ν₂ : Measure α) (μ₂ : Measure α)).toReal| ≤
      (2 * |Real.log γ| + γ⁻¹) * (l1Dist ν₁ ν₂ + l1Dist μ₁ μ₂) := by classical
  have hac₁ : ∀ a, probMass μ₁ a = 0 → probMass ν₁ a = 0 := fun a _ ↦
    if ha : a ∈ E then by linarith [hμ₁ a ha] else hs₁ a ha
  have hac₂ : ∀ a, probMass μ₂ a = 0 → probMass ν₂ a = 0 := fun a _ ↦
    if ha : a ∈ E then by linarith [hμ₂ a ha] else hs₂ a ha
  rw [klDiv_probMeasure_eq_ofReal_sum hac₁, klDiv_probMeasure_eq_ofReal_sum hac₂,
    ENNReal.toReal_ofReal (sum_probMass_mul_log_div_nonneg hac₁),
    ENNReal.toReal_ofReal (sum_probMass_mul_log_div_nonneg hac₂), ← Finset.sum_sub_distrib,
    l1Dist_eq_sum, l1Dist_eq_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  by_cases ha : a ∈ E
  · exact abs_mul_log_div_sub_le hγ0 hγ1 (hν₁ a ha) (probMass_le_one _ a) (hν₂ a ha)
      (probMass_le_one _ a) (hμ₁ a ha) (probMass_le_one _ a) (hμ₂ a ha)
  · simp only [hs₁ a ha, hs₂ a ha, zero_mul, sub_self, abs_zero]
    exact mul_nonneg (add_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (inv_nonneg.mpr hγ0.le))
      (add_nonneg le_rfl (abs_nonneg _))

/-- Interval-averaged probability measure $\kappa^{-1} \int_s^{s + \kappa} \eta(u)\,du$. -/
noncomputable def probOfIntervalAvg {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (κ : ℝ) (hκ : 0 < κ) (η : ℝ → ProbabilityMeasure α)
    (hη : Measurable η) (s : ℝ) : ProbabilityMeasure α :=
  probOfWeights (fun a ↦ κ⁻¹ * ∫ u in Set.Icc s (s + κ), probMass (η u) a)
    (fun a ↦ mul_nonneg (inv_nonneg.mpr hκ.le)
      (setIntegral_nonneg measurableSet_Icc fun u _ ↦ probMass_nonneg (η u) a))
    (by
      rw [← Finset.mul_sum,
        ← integral_finset_sum_prob Finset.univ (fun a _ ↦ integrableOn_Icc_probMass hη a s (s + κ))]
      simp_rw [sum_probMass]; simp [Real.volume_real_Icc_of_le (by linarith : s ≤ s + κ), hκ.ne'])

@[simp] theorem probMass_probOfIntervalAvg {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (κ : ℝ) (hκ : 0 < κ) (η : ℝ → ProbabilityMeasure α)
    (hη : Measurable η) (s : ℝ) (a : α) :
    probMass (probOfIntervalAvg κ hκ η hη s) a =
      κ⁻¹ * ∫ u in Set.Icc s (s + κ), probMass (η u) a :=
  probMass_probOfWeights _ _ _ a

/-- Lipschitz continuity of `probOfIntervalAvg` in `l1Dist` with constant $2 \kappa^{-1}$. -/
theorem l1Dist_probOfIntervalAvg_le {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {κ : ℝ} (hκ : 0 < κ) {η : ℝ → ProbabilityMeasure α}
    (hη : Measurable η) (s t : ℝ) :
    l1Dist (probOfIntervalAvg κ hκ η hη s) (probOfIntervalAvg κ hκ η hη t) ≤
      2 * κ⁻¹ * |s - t| := by
  have hle : ∀ u v : ℝ, u ≤ v →
      l1Dist (probOfIntervalAvg κ hκ η hη u) (probOfIntervalAvg κ hκ η hη v) ≤
        2 * κ⁻¹ * (v - u) := fun u v huv ↦ by
    rw [l1Dist_eq_sum]
    calc ∑ a : α, |probMass (probOfIntervalAvg κ hκ η hη u) a -
            probMass (probOfIntervalAvg κ hκ η hη v) a|
        = κ⁻¹ * ∑ a : α, |(∫ r in Set.Icc u v, probMass (η r) a) -
            (∫ r in Set.Icc (u + κ) (v + κ), probMass (η r) a)| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [probMass_probOfIntervalAvg, probMass_probOfIntervalAvg, ← mul_sub, abs_mul,
            abs_of_pos (inv_pos.mpr hκ),
            setIntegral_Icc_shift_sub huv hκ.le (integrableOn_Icc_probMass hη a u (v + κ))]
      _ ≤ κ⁻¹ * ∑ a : α, ((∫ r in Set.Icc u v, probMass (η r) a) +
            (∫ r in Set.Icc (u + κ) (v + κ), probMass (η r) a)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ (abs_sub _ _).trans (by
            rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ probMass_nonneg _ _),
              abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ probMass_nonneg _ _)]))
            (inv_nonneg.mpr hκ.le)
      _ = 2 * κ⁻¹ * (v - u) := by
          rw [Finset.sum_add_distrib,
            ← integral_finset_sum_prob Finset.univ (fun a _ ↦ integrableOn_Icc_probMass hη a u v),
            ← integral_finset_sum_prob Finset.univ
              (fun a _ ↦ integrableOn_Icc_probMass hη a (u + κ) (v + κ))]
          simp_rw [sum_probMass]
          simp [Real.volume_real_Icc_of_le huv,
            Real.volume_real_Icc_of_le (by linarith : u + κ ≤ v + κ)]; ring
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]; exact hle s t hst
  · rw [l1Dist_comm, abs_of_nonneg (sub_nonneg.mpr hts)]; exact hle t s hts

/-- Measurability of `probOfIntervalAvg`. -/
theorem measurable_probOfIntervalAvg {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {κ : ℝ} (hκ : 0 < κ) {η : ℝ → ProbabilityMeasure α}
    (hη : Measurable η) : Measurable (probOfIntervalAvg κ hκ η hη) :=
  measurable_iff_forall_probMass.mpr fun a ↦
    (Metric.continuous_iff.mpr fun s ε hε ↦
      ⟨ε / (2 * κ⁻¹ + 1), div_pos hε (by positivity), fun t hst ↦ by
        rw [Real.dist_eq] at hst ⊢
        linarith [(abs_probMass_sub_le_l1Dist _ _ a).trans (l1Dist_probOfIntervalAvg_le hκ hη t s),
          (lt_div_iff₀' (by positivity : 0 < 2 * κ⁻¹ + 1)).mp hst,
          mul_le_mul_of_nonneg_right (by linarith : 2 * κ⁻¹ ≤ 2 * κ⁻¹ + 1) (abs_nonneg (t - s))]⟩
      ).measurable

/-- Integral Jensen inequality for relative entropy on interval-averaged probability measures. -/
theorem klDiv_probOfIntervalAvg_le {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {κ : ℝ} (hκ : 0 < κ) {η ρ : ℝ → ProbabilityMeasure α}
    (hη : Measurable η) (hρ : Measurable ρ) (s : ℝ) :
    klDiv (probOfIntervalAvg κ hκ η hη s : Measure α)
        (probOfIntervalAvg κ hκ ρ hρ s : Measure α) ≤
      ENNReal.ofReal κ⁻¹ *
        ∫⁻ u in Set.Icc s (s + κ), klDiv (η u : Measure α) (ρ u : Measure α) := by
  let P : Measure ℝ := ENNReal.ofReal κ⁻¹ • volume.restrict (Set.Icc s (s + κ))
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Icc, add_sub_cancel_left, ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ.le),
      inv_mul_cancel₀ hκ.ne', ENNReal.ofReal_one]⟩
  let mkK : ∀ (f : ℝ → ProbabilityMeasure α), Measurable f → Kernel ℝ α :=
    fun f hf ↦ Kernel.mk (fun u ↦ (f u : Measure α)) (measurable_subtype_coe.comp hf)
  have hmark : ∀ f hf, IsMarkovKernel (mkK f hf) := fun f _ ↦
    ⟨fun u ↦ by change IsProbabilityMeasure (f u : Measure α); infer_instance⟩
  have hmap : ∀ f hf, (P ⊗ₘ mkK f hf).map Prod.snd = (probOfIntervalAvg κ hκ f hf s : Measure α) :=
    fun f hf ↦ by
      have := hmark f hf
      have hpm : IsProbabilityMeasure ((P ⊗ₘ mkK f hf).map Prod.snd) :=
        (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
      suffices (⟨(P ⊗ₘ mkK f hf).map Prod.snd, hpm⟩ : ProbabilityMeasure α) =
          probOfIntervalAvg κ hκ f hf s from congrArg ProbabilityMeasure.toMeasure this
      refine ext_probMass fun a ↦ ?_
      rw [probMass_probOfIntervalAvg]; change ((P ⊗ₘ mkK f hf).map Prod.snd).real {a} = _
      rw [Measure.real, Measure.map_apply measurable_snd (measurableSet_singleton a),
        Measure.compProd_apply (measurable_snd (measurableSet_singleton a))]
      simp_rw [show ∀ u : ℝ, mkK f hf u (Prod.mk u ⁻¹' (Prod.snd ⁻¹' {a})) =
        ENNReal.ofReal (probMass (f u) a) from fun u ↦ (ofReal_probMass (f u) a).symm]
      rw [lintegral_smul_measure,
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Icc_probMass hf a s (s + κ))
          (Eventually.of_forall fun u ↦ probMass_nonneg (f u) a),
        smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ.le), ENNReal.toReal_ofReal
          (mul_nonneg (inv_nonneg.mpr hκ.le)
            (setIntegral_nonneg (μ := volume) measurableSet_Icc
              fun u _ ↦ probMass_nonneg (f u) a))]
  have := hmark η hη; have := hmark ρ hρ
  calc klDiv (probOfIntervalAvg κ hκ η hη s : Measure α)
        (probOfIntervalAvg κ hκ ρ hρ s : Measure α)
      = klDiv ((P ⊗ₘ mkK η hη).map Prod.snd) ((P ⊗ₘ mkK ρ hρ).map Prod.snd) := by
        rw [hmap η hη, hmap ρ hρ]
    _ ≤ ∫⁻ u, klDiv (mkK η hη u) (mkK ρ hρ u) ∂P :=
        (klDiv_map_le _ _ measurable_snd).trans_eq TauCeti.klDiv_compProd_right
    _ = _ := by rw [lintegral_smul_measure]; rfl

/-- Transition matrix $Q(x, y) = \gamma_{2|1}(y \mid x)$ obtained by row-disintegrating a joint
probability measure $\gamma \in \mathcal{P}(S \times S)$. -/
noncomputable def disintegrateMatrix {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (γ : ProbabilityMeasure (S × S)) : Matrix S S ℝ :=
  Matrix.of fun x y ↦ probMass (disintegrateRow γ x) y

theorem disintegrateMatrix_apply {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (γ : ProbabilityMeasure (S × S)) (x y : S) :
    disintegrateMatrix γ x y = probMass (disintegrateRow γ x) y := rfl

theorem isStochasticMatrix_disintegrateMatrix {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (γ : ProbabilityMeasure (S × S)) :
    IsStochasticMatrix (disintegrateMatrix γ) :=
  ⟨fun x y ↦ probMass_nonneg (disintegrateRow γ x) y, fun x ↦ sum_probMass (disintegrateRow γ x)⟩

/-- If $\gamma$ is balanced ($\gamma_{(1)} = \gamma_{(2)}$), then $\gamma_{(1)}$ is a stationary
distribution for `disintegrateMatrix γ`. -/
theorem isStationaryMeasure_disintegrateMatrix {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {γ : ProbabilityMeasure (S × S)} (hbal : fstProb γ = sndProb γ) :
    IsStationaryMeasure (disintegrateMatrix γ) (probMass (fstProb γ)) := by
  ext y
  change ∑ x : S, probMass (fstProb γ) x * probMass (disintegrateRow γ x) y = probMass (fstProb γ) y
  simp_rw [mul_probMass_disintegrateRow, ← probMass_sndProb, hbal]

/-- If $\gamma$ has the same positive support as an irreducible adjacency matrix $A$ and strictly
positive first marginal, then `disintegrateMatrix γ` is irreducible and vanishes precisely off
$A_+$. -/
theorem isIrreducible_disintegrateMatrix {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {A : Matrix S S ℝ} (hA : IsAdjacencyMatrix A)
    (hIrr : A.IsIrreducible) {γ : ProbabilityMeasure (S × S)}
    (hpos : ∀ p ∈ posSupport A, 0 < probMass γ p)
    (hzero : ∀ p ∉ posSupport A, probMass γ p = 0)
    (hfst : IsStrictlyPositiveProb (fstProb γ)) :
    (disintegrateMatrix γ).IsIrreducible ∧
      (∀ x y : S, disintegrateMatrix γ x y = 0 ↔ (x, y) ∉ posSupport A) := by
  have hiff : ∀ x y : S, 0 < disintegrateMatrix γ x y ↔ 0 < A x y := fun x y ↦ by
    rw [disintegrateMatrix_apply, probMass_disintegrateRow_of_pos (hfst x)]
    rcases hA x y with h0 | h1
    · simp [hzero (x, y) ((hA.notMem_posSupport_iff).mpr h0), h0]
    · exact ⟨fun _ ↦ by linarith, fun _ ↦ div_pos (hpos (x, y) h1) (hfst x)⟩
  have hzeroQ : ∀ x y : S, disintegrateMatrix γ x y = 0 ↔ (x, y) ∉ posSupport A := fun x y ↦ by
    rw [hA.notMem_posSupport_iff]; rcases hA x y with h0 | h1
    · rw [disintegrateMatrix_apply, probMass_disintegrateRow_of_pos (hfst x),
        hzero (x, y) ((hA.notMem_posSupport_iff).mpr h0), zero_div]; simp [h0]
    · simp [((hiff x y).mpr (by linarith)).ne', h1]
  refine ⟨⟨(isStochasticMatrix_disintegrateMatrix γ).nonneg, fun x y ↦ ?_⟩, hzeroQ⟩
  obtain ⟨p, hp⟩ := hIrr.connected x y
  suffices ∀ {u v : S} (q : @Quiver.Path S A.toQuiver u v),
      ∃ q' : @Quiver.Path S (disintegrateMatrix γ).toQuiver u v,
        @Quiver.Path.length S (disintegrateMatrix γ).toQuiver u v q' =
          @Quiver.Path.length S A.toQuiver u v q by
    obtain ⟨q', hlen⟩ := this p
    exact ⟨q', hlen.symm ▸ hp⟩
  intro u v q; induction q with
  | nil => exact ⟨@Quiver.Path.nil S (disintegrateMatrix γ).toQuiver u, rfl⟩
  | @cons b c _ e ih =>
    obtain ⟨q'', hlen⟩ := ih
    exact ⟨@Quiver.Path.cons S (disintegrateMatrix γ).toQuiver u b c q''
      (PLift.up ((hiff b c).mpr e.down)), by simpa [Quiver.Path.length_cons] using hlen⟩

/-- Uniqueness of the stationary probability distribution for an irreducible stochastic matrix
admitting a strictly positive stationary probability distribution. -/
theorem eq_of_isStationaryMeasure_of_isIrreducible {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {Q : Matrix S S ℝ} (hIrr : Q.IsIrreducible)
    {q μ : ProbabilityMeasure S} (hq_pos : IsStrictlyPositiveProb q)
    (hq : IsStationaryMeasure Q (probMass q)) (hμ : IsStationaryMeasure Q (probMass μ)) :
    μ = q := by
  have hμ_ne : probMass μ ≠ 0 := fun h0 ↦ by have h1 := sum_probMass μ; simp [h0] at h1
  have huniq := Matrix.stationaryVec_eq_inv_sum_smul_of_vecMul_eq hIrr hq_pos (sum_probMass q)
    hq hμ_ne hμ
  exact ext_probMass fun x ↦ by simpa [sum_probMass] using congrFun huniq.2 x

end KLAndDisintegration

/-! ### 2. Time-Reversed ODE Solution and Grönwall Comparison -/

section TimeReversedODE

private theorem integrableOn_Icc_exp_fstProb {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {η : ℝ → ProbabilityMeasure (S × S)}
    (hη : Measurable η) (x : S) (a b : ℝ) :
    IntegrableOn (fun s ↦ Real.exp s * probMass (fstProb (η s)) x) (Set.Icc a b) :=
  integrableOn_Icc_of_measurable_bounded
    (hf := Real.continuous_exp.measurable.mul
      (((measurable_iff_forall_probMass.mp measurable_fstProb) x).comp hη))
    (C := Real.exp b) fun s hs ↦ by
      change |Real.exp s * probMass (fstProb (η s)) x| ≤ Real.exp b
      rw [abs_mul, abs_of_pos (Real.exp_pos s), abs_of_nonneg (probMass_nonneg _ x)]
      exact (mul_le_of_le_one_right (Real.exp_pos s).le (probMass_le_one _ x)).trans
        (Real.exp_le_exp.mpr hs.2)

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Explicit variation-of-constants solution of the time-reversed integral equation
$\hat M(t) = q + \int_0^t \hat\eta_{(1)}(s)\,ds - \int_0^t \hat M(s)\,ds$ for $t \ge 0$. -/
noncomputable def timeRevODESolution (q : ProbabilityMeasure S)
    (η : ℝ → ProbabilityMeasure (S × S)) (hη : Measurable η) (t : ℝ) : ProbabilityMeasure S :=
  let u : ℝ := max t 0
  probOfWeights
    (fun x ↦ Real.exp (-u) * (probMass q x +
      ∫ s in Set.Icc (0 : ℝ) u, Real.exp s * probMass (fstProb (η s)) x))
    (fun x ↦ mul_nonneg (Real.exp_pos _).le (add_nonneg (probMass_nonneg q x)
      (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        mul_nonneg (Real.exp_pos _).le (probMass_nonneg _ x))))
    (by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_probMass,
        ← integral_finset_sum_prob Finset.univ (fun x _ ↦ integrableOn_Icc_exp_fstProb hη x 0 u)]
      have hsum : (fun s ↦ ∑ x : S, Real.exp s * probMass (fstProb (η s)) x) = Real.exp := by
        ext s; rw [← Finset.mul_sum, sum_probMass, mul_one]
      rw [hsum, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_max_right t 0),
        integral_exp, Real.exp_zero, add_sub_cancel, ← Real.exp_add, neg_add_cancel, Real.exp_zero])

theorem probMass_timeRevODESolution (q : ProbabilityMeasure S)
    (η : ℝ → ProbabilityMeasure (S × S)) (hη : Measurable η) {t : ℝ} (ht : 0 ≤ t) (x : S) :
    probMass (timeRevODESolution q η hη t) x = Real.exp (-t) * (probMass q x +
      ∫ s in Set.Icc (0 : ℝ) t, Real.exp s * probMass (fstProb (η s)) x) := by
  dsimp [timeRevODESolution]; rw [probMass_probOfWeights, max_eq_left ht]

@[simp] theorem timeRevODESolution_of_nonpos (q : ProbabilityMeasure S)
    (η : ℝ → ProbabilityMeasure (S × S)) (hη : Measurable η) {s : ℝ} (hs : s ≤ 0) :
    timeRevODESolution q η hη s = q := ext_probMass fun x ↦ by
  dsimp [timeRevODESolution]; rw [probMass_probOfWeights, max_eq_right hs]; simp

theorem timeRevODESolution_zero (q : ProbabilityMeasure S)
    (η : ℝ → ProbabilityMeasure (S × S)) (hη : Measurable η) :
    timeRevODESolution q η hη 0 = q := timeRevODESolution_of_nonpos q η hη le_rfl

/-- Continuity of each coordinate $t \mapsto \hat M(t)_x$ of `timeRevODESolution` on $[0, T]$. -/
theorem continuousOn_probMass_timeRevODESolution (q : ProbabilityMeasure S)
    (η : ℝ → ProbabilityMeasure (S × S)) (hη : Measurable η) (x : S) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun t : ℝ ↦ probMass (timeRevODESolution q η hη t) x) (Set.Icc 0 T) := by
  have hprim := intervalIntegral.continuousOn_primitive_interval
    (f := fun s ↦ Real.exp s * probMass (fstProb (η s)) x) (a := (0 : ℝ)) (b := T)
    (by rw [Set.uIcc_of_le hT]; exact integrableOn_Icc_exp_fstProb hη x 0 T)
  rw [Set.uIcc_of_le hT] at hprim
  exact ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
      ((continuousOn_const (c := probMass q x)).add hprim)).congr fun t ht ↦ by
    rw [probMass_timeRevODESolution q η hη ht.1 x, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht.1]; rfl

/-- `timeRevODESolution q η hη` solves the time-reversed integral equation
$M(t) = q + \int_0^t \eta_{(1)}(s)\,ds - \int_0^t M(s)\,ds$ for all $t \ge 0$. -/
theorem timeRevODESolution_integral_eq (q : ProbabilityMeasure S)
    (η : ℝ → ProbabilityMeasure (S × S)) (hη : Measurable η) {t : ℝ} (ht : 0 ≤ t) (x : S) :
    probMass (timeRevODESolution q η hη t) x = probMass q x +
      (∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η s)) x) -
      ∫ s in Set.Icc (0 : ℝ) t, probMass (timeRevODESolution q η hη s) x := by
  let f : ℝ → ℝ := fun r ↦ probMass (fstProb (η r)) x
  have hf_m : Measurable f := ((measurable_iff_forall_probMass.mp measurable_fstProb) x).comp hη
  have hf_int : IntegrableOn f (Set.Icc 0 t) :=
    integrableOn_Icc_probMass (measurable_fstProb.comp hη) x 0 t
  let μt : Measure ℝ := volume.restrict (Set.Icc 0 t)
  let K : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ p.2 then Real.exp (p.1 - p.2) * f p.1 else 0
  have hK_int : Integrable K (μt.prod μt) := by
    have : IsFiniteMeasure μt := ⟨by simp [μt]⟩
    have hprod : μt.prod μt = volume.restrict (Set.Icc 0 t ×ˢ Set.Icc 0 t) :=
      Measure.prod_restrict _ _
    refine ⟨(Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      ((Real.continuous_exp.measurable.comp (measurable_fst.sub measurable_snd)).mul
        (hf_m.comp measurable_fst)) measurable_const).aestronglyMeasurable, ?_⟩
    rw [hprod]; refine HasFiniteIntegral.restrict_of_bounded (C := 1)
      (by simpa [hprod] using measure_lt_top (μt.prod μt) Set.univ) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p _
    dsimp [K]; split_ifs with hle
    · rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (probMass_nonneg _ x)]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (probMass_le_one _ x)).trans
        (Real.exp_le_one_iff.mpr (by linarith))
    · simp
  have hslice_s : ∀ s ∈ Set.Icc (0 : ℝ) t,
      (∫ r, K (r, s) ∂μt) = Real.exp (-s) * ∫ r in Set.Icc 0 s, Real.exp r * f r := fun s hs ↦ by
    have hc : ∫ r in Set.Icc 0 t, K (r, s) = ∫ r in Set.Icc 0 t,
        (Set.Icc 0 s).indicator (fun r ↦ Real.exp (-s) * (Real.exp r * f r)) r :=
      setIntegral_congr_fun measurableSet_Icc fun r hr ↦ by
        simp only [K, Set.indicator_apply, Set.mem_Icc, hr.1, true_and]; split_ifs
        · rw [sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp r), mul_assoc]
        · rfl
    rw [hc, integral_indicator measurableSet_Icc,
      Measure.restrict_restrict_of_subset (Set.Icc_subset_Icc_right hs.2), integral_const_mul]
  have hslice_r : ∀ r ∈ Set.Icc (0 : ℝ) t,
      (∫ s, K (r, s) ∂μt) = f r - Real.exp (-t) * (Real.exp r * f r) := fun r hr ↦ by
    have hc : ∫ s in Set.Icc 0 t, K (r, s) = ∫ s in Set.Icc 0 t,
        (Set.Icc r t).indicator (fun s ↦ Real.exp (-s) * (Real.exp r * f r)) s :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        simp only [K, Set.indicator_apply, Set.mem_Icc, hs.2, and_true]; split_ifs
        · rw [sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp r), mul_assoc]
        · rfl
    rw [hc, integral_indicator measurableSet_Icc,
      Measure.restrict_restrict_of_subset (Set.Icc_subset_Icc_left hr.1), integral_mul_const,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.2,
      show ∫ s in r..t, Real.exp (-s) = Real.exp (-r) - Real.exp (-t) by simp, sub_mul,
      ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hvol_int : ∫ s in Set.Icc (0 : ℝ) t, Real.exp (-s) * ∫ r in Set.Icc 0 s, Real.exp r * f r =
      (∫ r in Set.Icc 0 t, f r) - Real.exp (-t) * ∫ r in Set.Icc 0 t, Real.exp r * f r := by
    rw [← setIntegral_congr_fun measurableSet_Icc hslice_s,
      (integral_prod_symm K hK_int).symm.trans (integral_prod K hK_int),
      setIntegral_congr_fun measurableSet_Icc hslice_r,
      integral_sub hf_int ((integrableOn_Icc_exp_fstProb hη x 0 t).const_mul _),
      integral_const_mul]
  have hint_q : IntegrableOn (fun s ↦ Real.exp (-s) * probMass q x) (Set.Icc 0 t) :=
    ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
      (continuousOn_const (c := probMass q x))).integrableOn_Icc (μ := volume)
  have hprim := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := t)
    (by rw [Set.uIcc_of_le ht]; exact integrableOn_Icc_exp_fstProb hη x 0 t)
  rw [Set.uIcc_of_le ht] at hprim
  have hint_vol : IntegrableOn
      (fun s ↦ Real.exp (-s) * ∫ r in Set.Icc 0 s, Real.exp r * f r) (Set.Icc 0 t) :=
    (((Real.continuous_exp.comp continuous_neg).continuousOn.mul hprim).congr fun s hs ↦ by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.1]; rfl
      ).integrableOn_Icc (μ := volume)
  have hsol_int : ∫ s in Set.Icc (0 : ℝ) t, probMass (timeRevODESolution q η hη s) x =
      (1 - Real.exp (-t)) * probMass q x +
        ((∫ r in Set.Icc 0 t, f r) - Real.exp (-t) * ∫ r in Set.Icc 0 t, Real.exp r * f r) := by
    have hsplit : ∀ s ∈ Set.Icc (0 : ℝ) t, probMass (timeRevODESolution q η hη s) x =
        Real.exp (-s) * probMass q x +
          Real.exp (-s) * ∫ r in Set.Icc 0 s, Real.exp r * f r := fun s hs ↦ by
      rw [probMass_timeRevODESolution q η hη hs.1 x, mul_add]
    rw [setIntegral_congr_fun measurableSet_Icc hsplit, integral_add hint_q hint_vol,
      integral_mul_const, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      show ∫ s in (0 : ℝ)..t, Real.exp (-s) = 1 - Real.exp (-t) by simp, hvol_int]
  rw [probMass_timeRevODESolution q η hη ht x, hsol_int]; ring

/-- `timeRevODESolution q η hη` is `2`-Lipschitz in `l1Dist` on $[0, \infty)$. -/
theorem l1Dist_timeRevODESolution_le_two_mul (q : ProbabilityMeasure S)
    (η : ℝ → ProbabilityMeasure (S × S)) (hη : Measurable η) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) :
    l1Dist (timeRevODESolution q η hη t) (timeRevODESolution q η hη s) ≤ 2 * |t - s| := by
  have hle : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      l1Dist (timeRevODESolution q η hη v) (timeRevODESolution q η hη u) ≤ 2 * (v - u) := by
    intro u v hu huv
    have hηi : ∀ x, IntegrableOn (fun r ↦ probMass (fstProb (η r)) x) (Set.Icc 0 v) :=
      fun x ↦ integrableOn_Icc_probMass (measurable_fstProb.comp hη) x 0 v
    have hMi : ∀ x, IntegrableOn (fun r ↦ probMass (timeRevODESolution q η hη r) x)
        (Set.Icc 0 v) := fun x ↦
      (continuousOn_probMass_timeRevODESolution q η hη x (hu.trans huv)).integrableOn_Icc
        (μ := volume)
    have hsub_set : Set.Ioc u v ⊆ Set.Icc 0 v := fun r hr ↦ ⟨hu.trans hr.1.le, hr.2⟩
    rw [l1Dist_eq_sum]
    calc ∑ x : S, |probMass (timeRevODESolution q η hη v) x -
            probMass (timeRevODESolution q η hη u) x|
        ≤ ∑ x : S, ((∫ r in Set.Ioc u v, probMass (fstProb (η r)) x) +
            ∫ r in Set.Ioc u v, probMass (timeRevODESolution q η hη r) x) :=
          Finset.sum_le_sum fun x _ ↦ by
            rw [show probMass (timeRevODESolution q η hη v) x -
                probMass (timeRevODESolution q η hη u) x =
                (∫ r in Set.Ioc u v, probMass (fstProb (η r)) x) -
                  ∫ r in Set.Ioc u v, probMass (timeRevODESolution q η hη r) x by
              rw [timeRevODESolution_integral_eq q η hη (hu.trans huv) x,
                timeRevODESolution_integral_eq q η hη hu x]
              linarith [setIntegral_Icc_sub_Icc hu huv (hηi x),
                setIntegral_Icc_sub_Icc hu huv (hMi x)]]
            exact (abs_sub _ _).trans (by
              rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc
                    fun _ _ ↦ probMass_nonneg _ _),
                abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc
                    fun _ _ ↦ probMass_nonneg _ _)])
      _ = 2 * (v - u) := by
          rw [Finset.sum_add_distrib,
            ← integral_finset_sum_prob Finset.univ (fun x _ ↦ (hηi x).mono_set hsub_set),
            ← integral_finset_sum_prob Finset.univ (fun x _ ↦ (hMi x).mono_set hsub_set)]
          simp_rw [sum_probMass]; simp [Real.volume_real_Ioc_of_le huv]; ring
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hle s t hs hst
  · rw [l1Dist_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]; exact hle t s ht hts

/-- Integral Grönwall lemma for continuous functions $g$ on $[0, T]$. -/
theorem gronwall_integral_le {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hg_le : ∀ t ∈ Set.Icc 0 T, g t ≤ B + ∫ s in Set.Icc 0 t, g s) :
    ∀ t ∈ Set.Icc 0 T, g t ≤ B * Real.exp T := by
  let H : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hH_eq : ∀ t ∈ Set.Icc 0 T, H t = ∫ s in Set.Icc 0 t, g s := fun t ht ↦ by
    dsimp [H]; rw [intervalIntegral.integral_of_le ht.1, integral_Icc_eq_integral_Ioc]
  have hH_cont : ContinuousOn H (Set.Icc 0 T) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval (f := g) (a := (0 : ℝ)) (b := T)
      (by rw [Set.uIcc_of_le hT]; exact hg_cont.integrableOn_Icc (μ := volume))
    rwa [Set.uIcc_of_le hT] at hprim
  intro t ht
  let φ : ℝ → ℝ := fun u ↦ Real.exp (-u) * (H u + B)
  let φ' : ℝ → ℝ := fun u ↦ Real.exp (-u) * (g u - (H u + B))
  have hφ_le_0 : φ t ≤ φ 0 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact le_rfl
    · have hφ_cont : ContinuousOn φ (Set.Icc 0 t) :=
        ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
          (hH_cont.add (continuousOn_const (c := B)))).mono (Set.Icc_subset_Icc_right ht.2)
      have hφ_deriv : ∀ u ∈ Set.Ioo 0 t, HasDerivAt φ (φ' u) u := fun u hu ↦ by
        have hnhds : Set.Icc 0 T ∈ 𝓝 u := Icc_mem_nhds hu.1 (hu.2.trans_le ht.2)
        have hH_d : HasDerivAt H (g u) u := intervalIntegral.integral_hasDerivAt_right
          ((hg_cont.mono (Set.Icc_subset_Icc_right (hu.2.le.trans ht.2))).intervalIntegrable_of_Icc
            hu.1.le)
          (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
            (hg_cont.aestronglyMeasurable measurableSet_Icc) hnhds) (hg_cont.continuousAt hnhds)
        have hexp_d : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u := by
          convert (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u) using 1 <;> [rfl; ring]
        convert hexp_d.mul (hH_d.add_const B) using 1; dsimp [φ']; ring
      rcases exists_hasDerivAt_eq_slope φ φ' ht_pos hφ_cont hφ_deriv with ⟨c, hc, hslope⟩
      have hcIcc : c ∈ Set.Icc 0 T := ⟨hc.1.le, hc.2.le.trans ht.2⟩
      have hd_np : (φ t - φ 0) / (t - 0) ≤ 0 := hslope ▸ mul_nonpos_of_nonneg_of_nonpos
        (Real.exp_pos _).le (by linarith [hH_eq c hcIcc ▸ hg_le c hcIcc])
      rw [sub_zero] at hd_np
      linarith [(div_nonpos_iff.mp hd_np).elim (fun h ↦ absurd h.2 ht_pos.not_ge) (fun h ↦ h.1)]
  have hmul := mul_le_mul_of_nonneg_left (by simpa [φ, H] using hφ_le_0) (Real.exp_pos t).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact ((hH_eq t ht) ▸ hg_le t ht).trans
    ((by linarith : B + H t ≤ B * Real.exp t).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) hB))

omit [MeasurableSingletonClass S] in
/-- Grönwall comparison for probability-measure paths in `l1Dist` on $[0, T]$. -/
theorem gronwall_l1Dist_timeRevODE {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    {Y₁ Y₂ : ℝ → ProbabilityMeasure S}
    (hY₁ : ∀ x : S, ContinuousOn (fun t ↦ probMass (Y₁ t) x) (Set.Icc 0 T))
    (hY₂ : ∀ x : S, ContinuousOn (fun t ↦ probMass (Y₂ t) x) (Set.Icc 0 T))
    (hdiff : ∀ t ∈ Set.Icc 0 T,
      l1Dist (Y₁ t) (Y₂ t) ≤ B + ∫ s in Set.Icc 0 t, l1Dist (Y₁ s) (Y₂ s)) :
    ∀ t ∈ Set.Icc 0 T, l1Dist (Y₁ t) (Y₂ t) ≤ B * Real.exp T :=
  gronwall_integral_le hT hB
    (continuousOn_finset_sum_loc Finset.univ fun x _ ↦ ((hY₁ x).sub (hY₂ x)).abs) hdiff

omit [MeasurableSingletonClass S] in
/-- Grönwall $\ell^1$ stability estimate for solutions of the time-reversed integral equation
under a uniform forcing bound. -/
theorem l1Dist_timeRevODE_le_of_forcing_bound {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    {q : ProbabilityMeasure S} {η₁ η₂ : ℝ → ProbabilityMeasure (S × S)}
    {Y₁ Y₂ : ℝ → ProbabilityMeasure S}
    (hY₁_c : ∀ x, ContinuousOn (fun t ↦ probMass (Y₁ t) x) (Set.Icc 0 T))
    (hY₂_c : ∀ x, ContinuousOn (fun t ↦ probMass (Y₂ t) x) (Set.Icc 0 T))
    (hY₁_eq : ∀ t ∈ Set.Icc 0 T, ∀ x, probMass (Y₁ t) x = probMass q x +
      (∫ s in Set.Icc 0 t, probMass (fstProb (η₁ s)) x) - ∫ s in Set.Icc 0 t, probMass (Y₁ s) x)
    (hY₂_eq : ∀ t ∈ Set.Icc 0 T, ∀ x, probMass (Y₂ t) x = probMass q x +
      (∫ s in Set.Icc 0 t, probMass (fstProb (η₂ s)) x) - ∫ s in Set.Icc 0 t, probMass (Y₂ s) x)
    (hforce : ∀ t ∈ Set.Icc 0 T, ∑ x : S, |(∫ s in Set.Icc 0 t, probMass (fstProb (η₁ s)) x) -
      ∫ s in Set.Icc 0 t, probMass (fstProb (η₂ s)) x| ≤ B) :
    ∀ t ∈ Set.Icc 0 T, l1Dist (Y₁ t) (Y₂ t) ≤ B * Real.exp T :=
  gronwall_l1Dist_timeRevODE hT hB hY₁_c hY₂_c fun t ht ↦ by
    have hi₁ : ∀ x, IntegrableOn (fun s ↦ probMass (Y₁ s) x) (Set.Icc 0 t) := fun x ↦
      ((hY₁_c x).mono (Set.Icc_subset_Icc_right ht.2)).integrableOn_Icc (μ := volume)
    have hi₂ : ∀ x, IntegrableOn (fun s ↦ probMass (Y₂ s) x) (Set.Icc 0 t) := fun x ↦
      ((hY₂_c x).mono (Set.Icc_subset_Icc_right ht.2)).integrableOn_Icc (μ := volume)
    rw [l1Dist_eq_sum]
    calc ∑ x : S, |probMass (Y₁ t) x - probMass (Y₂ t) x|
        ≤ ∑ x : S, (|(∫ s in Set.Icc 0 t, probMass (fstProb (η₁ s)) x) -
              ∫ s in Set.Icc 0 t, probMass (fstProb (η₂ s)) x| +
            |∫ s in Set.Icc 0 t, (probMass (Y₂ s) x - probMass (Y₁ s) x)|) :=
          Finset.sum_le_sum fun x _ ↦ by
            rw [integral_sub (hi₂ x) (hi₁ x), hY₁_eq t ht x, hY₂_eq t ht x]
            simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using abs_add_le
              ((∫ s in Set.Icc 0 t, probMass (fstProb (η₁ s)) x) -
                ∫ s in Set.Icc 0 t, probMass (fstProb (η₂ s)) x)
              ((∫ s in Set.Icc 0 t, probMass (Y₂ s) x) - ∫ s in Set.Icc 0 t, probMass (Y₁ s) x)
      _ ≤ B + ∑ x : S, ∫ s in Set.Icc 0 t, |probMass (Y₁ s) x - probMass (Y₂ s) x| := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (hforce t ht) (Finset.sum_le_sum fun x _ ↦ by
            simpa [Real.norm_eq_abs, abs_sub_comm] using norm_integral_le_integral_norm
              (f := fun s ↦ probMass (Y₂ s) x - probMass (Y₁ s) x)
              (μ := volume.restrict (Set.Icc 0 t)))
      _ = B + ∫ s in Set.Icc 0 t, l1Dist (Y₁ s) (Y₂ s) :=
          congrArg (B + ·)
            (integral_finset_sum_prob Finset.univ fun x _ ↦ ((hi₁ x).sub (hi₂ x)).abs).symm

end TimeReversedODE

/-! ### 3. Preliminary Near-Optimality and Nondegenerate Time-Reversed Control -/

section PreliminaryAndStepOne

variable {S : Type*} [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

omit [Nonempty S] in
/-- Global continuity of `timeRevODESolution q η hη` on $\mathbb{R}$. -/
theorem continuous_timeRevODESolution (q : ProbabilityMeasure S)
    (η : ℝ → ProbabilityMeasure (S × S)) (hη : Measurable η) :
    Continuous (timeRevODESolution q η hη) := by
  have hmax : ∀ s : ℝ, timeRevODESolution q η hη s = timeRevODESolution q η hη (max s 0) :=
    fun s ↦ by rcases le_total s 0 with h | h <;> simp [h]
  rw [continuous_iff_continuousAt]; intro s; rw [ContinuousAt, tendsto_iff_l1Dist_tendsto_zero]
  refine squeeze_zero (g := fun t : ℝ ↦ 2 * |max t 0 - max s 0|) (fun _ ↦ l1Dist_nonneg _ _)
    (fun t ↦ hmax t ▸ hmax s ▸
      l1Dist_timeRevODESolution_le_two_mul q η hη (le_max_right s 0) (le_max_right t 0)) ?_
  have hlim : Tendsto (fun t : ℝ ↦ 2 * |max t 0 - max s 0|) (𝓝 s)
      (𝓝 (2 * |max s 0 - max s 0|)) :=
    (((continuous_id.max continuous_const).tendsto s).sub_const (max s 0)).abs.const_mul 2
  simpa only [sub_self, abs_zero, mul_zero] using hlim

omit [Nonempty S] in
private theorem measurable_semiDirectProb_path {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {L_G : ℝ} (hLip : HasKernelLipschitz G L_G)
    {η : ℝ → ProbabilityMeasure (S × S)} (hη : Measurable η)
    {M : ℝ → ProbabilityMeasure S} (hM : Continuous M) :
    Measurable (fun s ↦ semiDirectProb (fstProb (η s)) (G (M s)) (hG (M s))) :=
  measurable_iff_forall_probMass.mpr fun p ↦ by
    simp_rw [probMass_semiDirectProb]
    exact ((measurable_iff_forall_probMass.mp (measurable_fstProb.comp hη)) p.1).mul
      (((hLip.continuous_apply p.1 p.2).comp hM).measurable)

omit [Nonempty S] [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S] in
private theorem exists_edge_posSupport {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {A : Matrix S S ℝ}
    (hA : IsCompatibleAdjacency G A) (m : ProbabilityMeasure S) (x : S) :
    ∃ y : S, (x, y) ∈ posSupport A := by
  have hex : ∃ y : S, 0 < G m x y := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos (s := Finset.univ) fun y _ ↦ hall y, (hG m).row_sum x]
  obtain ⟨y, hy⟩ := hex
  exact ⟨y, by by_contra hnot; linarith [hA.2 x y ((hA.1.notMem_posSupport_iff).mp hnot) m]⟩

private theorem probMass_fstProb_ge_of_posSupport {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {A : Matrix S S ℝ}
    (hA : IsCompatibleAdjacency G A) {γ : ProbabilityMeasure (S × S)} {δ : ℝ}
    (hlow : ∀ p ∈ posSupport A, δ ≤ probMass γ p) (x : S) :
    δ ≤ probMass (fstProb γ) x := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  obtain ⟨y, hy⟩ := exists_edge_posSupport hG hA (diracProba x₀) x
  rw [probMass_fstProb]
  exact (hlow (x, y) hy).trans
    (Finset.single_le_sum (fun z _ ↦ probMass_nonneg γ (x, z)) (Finset.mem_univ y))

/-- Finiteness (below `⊤`) of `laplaceDual (simcRate G hG A) F` under `HasCommunicationStructure`
and `HasPositiveFixedPoint`. -/
theorem laplaceDual_simcRate_ne_top {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {A : Matrix S S ℝ}
    (hComm : HasCommunicationStructure G A) (hFix : HasPositiveFixedPoint G)
    (F : ProbabilityMeasure S → ℝ) : laplaceDual (simcRate G hG A) F ≠ ⊤ := by
  rcases hFix with ⟨πstar, _, hπ_fix⟩
  refine ne_top_of_le_ne_top (EReal.coe_ne_top (F πstar)) ?_
  rw [laplaceDual_eq_sInf_range]
  have hmem : (F πstar : EReal) + (simcRate G hG A πstar : EReal) ∈
      Set.range fun m : ProbabilityMeasure S ↦ (F m : EReal) + (simcRate G hG A m : EReal) :=
    ⟨πstar, rfl⟩
  calc sInf (Set.range fun m : ProbabilityMeasure S ↦ (F m : EReal) + (simcRate G hG A m : EReal))
      ≤ (F πstar : EReal) + (simcRate G hG A πstar : EReal) := sInf_le hmem
    _ = (F πstar : EReal) := by
        rw [simcRate_eq_zero_of_fixedPoint hG hComm.2.2.1 hπ_fix, EReal.coe_ennreal_zero, add_zero]

/-- Finiteness (above `⊥`) of `laplaceDual (simcRate G hG A) F` for any `l1Dist`-Lipschitz
function $F$. -/
theorem laplaceDual_simcRate_ne_bot {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) (A : Matrix S S ℝ)
    {F : ProbabilityMeasure S → ℝ} {L_F : ℝ} (hLF : 0 < L_F)
    (hFLip : ∀ m₁ m₂, |F m₁ - F m₂| ≤ L_F * l1Dist m₁ m₂) :
    laplaceDual (simcRate G hG A) F ≠ ⊥ := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  let m₀ : ProbabilityMeasure S := diracProba x₀
  refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (F m₀ - 2 * L_F)) ?_
  rw [laplaceDual_eq_sInf_range]; refine le_sInf ?_; rintro _ ⟨m, rfl⟩
  have hreal : F m₀ - 2 * L_F ≤ F m := by
    have hdiff := (abs_le.mp (hFLip m₀ m)).2
    have hdist := mul_le_mul_of_nonneg_left (l1Dist_le_two m₀ m) hLF.le
    linarith
  have hle1 : ((F m₀ - 2 * L_F : ℝ) : EReal) ≤ (F m : EReal) := EReal.coe_le_coe_iff.mpr hreal
  have hle2 : (F m : EReal) ≤ (F m : EReal) + (simcRate G hG A m : EReal) := by
    simpa only [add_zero] using
      add_le_add_right (EReal.coe_ennreal_nonneg (simcRate G hG A m)) (F m : EReal)
  exact hle1.trans hle2

/-- Existence of a near-optimal $(m^0, \eta^0, M^0, \mathcal{T}^0)$ within $\varepsilon$ of
$\inf_m (F(m) + I(m))$ and $I(m^0) + \varepsilon$, with $\eta^0$ globally measurable, balanced, and
supported on $A_+$ at every $s \in \mathbb{R}$. -/
theorem exists_nearOptimal_admissibleControl {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {A : Matrix S S ℝ}
    (hComm : HasCommunicationStructure G A) (hFix : HasPositiveFixedPoint G)
    {F : ProbabilityMeasure S → ℝ} {L_F : ℝ} (hLF : 0 < L_F)
    (hFLip : ∀ m₁ m₂, |F m₁ - F m₂| ≤ L_F * l1Dist m₁ m₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m0 : ProbabilityMeasure S) (η0 : ℝ → ProbabilityMeasure (S × S))
      (M0 : C(ℝ≥0, ProbabilityMeasure S)) (𝒯0 : C(ℝ≥0, ProbabilityMeasure (S × S))),
      Measurable η0 ∧ IsAdmissibleRateControl A m0 η0 ∧ SolvesRateControl m0 η0 M0 ∧
      (∀ s : ℝ, fstProb (η0 s) = sndProb (η0 s)) ∧
      (∀ s : ℝ, ∀ p ∉ posSupport A, probMass (η0 s) p = 0) ∧
      (∀ s t : ℝ≥0, l1Dist (𝒯0 t) (𝒯0 s) ≤ 2 * |(t : ℝ) - s|) ∧
      (∀ t : ℝ≥0, fstProb (𝒯0 t) = M0 t ∧ sndProb (𝒯0 t) = M0 t) ∧
      (∀ t : ℝ≥0, ∀ p ∉ posSupport A, probMass (𝒯0 t) p = 0) ∧
      rateControlCost G hG η0 M0 ≠ ∞ ∧
      F m0 + (rateControlCost G hG η0 M0).toReal ≤
        (laplaceDual (simcRate G hG A) F).toReal + 2 * ε := by
  classical
  let V : ℝ := (laplaceDual (simcRate G hG A) F).toReal
  have hlt_V : laplaceDual (simcRate G hG A) F < ((V + ε : ℝ) : EReal) := by
    rw [← EReal.coe_toReal (laplaceDual_simcRate_ne_top hG hComm hFix F)
      (laplaceDual_simcRate_ne_bot hG A hLF hFLip), EReal.coe_lt_coe_iff]; linarith
  rw [laplaceDual_eq_sInf_range] at hlt_V
  obtain ⟨_, ⟨m0, rfl⟩, hm0_lt⟩ := sInf_lt_iff.mp hlt_V; dsimp only at hm0_lt
  have hI_ne_top : simcRate G hG A m0 ≠ ∞ := fun htop ↦ by
    rw [htop, show (F m0 : EReal) + ((∞ : ℝ≥0∞) : EReal) = ⊤ by simp] at hm0_lt
    exact not_top_lt hm0_lt
  have hFm0 : F m0 + (simcRate G hG A m0).toReal ≤ V + ε := by
    rw [← EReal.coe_ennreal_toReal hI_ne_top, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hm0_lt
    exact hm0_lt.le
  have hlt_cost : simcRate G hG A m0 < simcRate G hG A m0 + ENNReal.ofReal ε :=
    ENNReal.lt_add_right hI_ne_top (ENNReal.ofReal_pos.mpr hε).ne'
  conv_lhs at hlt_cost => rw [simcRate_eq_joint_iInf]
  obtain ⟨η_raw, hlt1⟩ := iInf_lt_iff.mp hlt_cost
  obtain ⟨hadm_raw, hlt2⟩ := iInf_lt_iff.mp hlt1
  obtain ⟨M0, hlt3⟩ := iInf_lt_iff.mp hlt2
  obtain ⟨hM0_raw, hcost_lt⟩ := iInf_lt_iff.mp hlt3
  rw [← rateControlCost_eq_joint_lintegral] at hcost_lt
  rcases hadm_raw with ⟨hη_raw, hP1_raw, hP2_raw, M', 𝒯0, hM', hLip𝒯, hBal𝒯, hSupp𝒯⟩
  obtain rfl : M0 = M' := hM0_raw.unique hM'
  have hcost_ne_top : rateControlCost G hG η_raw M0 ≠ ∞ :=
    ne_top_of_lt (lt_trans hcost_lt
      (ENNReal.add_lt_top.mpr ⟨hI_ne_top.lt_top, ENNReal.ofReal_lt_top⟩))
  let η_ext : ℝ → ProbabilityMeasure (S × S) := fun s ↦ η_raw (Real.toNNReal s)
  have hη_ext : Measurable η_ext := hη_raw.measurable_comp_toNNReal
  let Good : Set ℝ :=
    {s | (∀ p ∉ posSupport A, probMass (η_ext s) p = 0) ∧ fstProb (η_ext s) = sndProb (η_ext s)}
  have hGood_meas : MeasurableSet Good := by
    have h1 : MeasurableSet {s | ∀ p ∉ posSupport A, probMass (η_ext s) p = 0} := by
      have heq : {s | ∀ p ∉ posSupport A, probMass (η_ext s) p = 0} =
          ⋂ p : S × S, ⋂ (_ : p ∉ posSupport A), (fun s ↦ probMass (η_ext s) p) ⁻¹' {0} := by
        ext s; simp
      rw [heq]
      exact MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun _ ↦
        ((measurable_iff_forall_probMass.mp hη_ext) p) (measurableSet_singleton 0)
    have h2 : MeasurableSet {s | fstProb (η_ext s) = sndProb (η_ext s)} := by
      have heq : {s | fstProb (η_ext s) = sndProb (η_ext s)} = ⋂ x : S,
          (fun s ↦ probMass (fstProb (η_ext s)) x - probMass (sndProb (η_ext s)) x) ⁻¹' {0} := by
        ext s; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
          Set.mem_singleton_iff, sub_eq_zero]
        exact ⟨fun h x ↦ congrArg (fun m ↦ probMass m x) h, ext_probMass⟩
      rw [heq]; exact MeasurableSet.iInter fun x ↦
        (((measurable_iff_forall_probMass.mp (measurable_fstProb.comp hη_ext)) x).sub
          ((measurable_iff_forall_probMass.mp (measurable_sndProb.comp hη_ext)) x))
          (measurableSet_singleton 0)
    exact h1.inter h2
  let η0 : ℝ → ProbabilityMeasure (S × S) := fun s ↦ if s ∈ Good then η_ext s else 𝒯0 0
  have hη0_meas : Measurable η0 := Measurable.ite hGood_meas hη_ext measurable_const
  have hη0_bal : ∀ s : ℝ, fstProb (η0 s) = sndProb (η0 s) := fun s ↦ by
    dsimp only [η0]; split_ifs with hs; exacts [hs.2, (hBal𝒯 0).1.trans (hBal𝒯 0).2.symm]
  have hη0_supp : ∀ s : ℝ, ∀ p ∉ posSupport A, probMass (η0 s) p = 0 := fun s p hp ↦ by
    dsimp only [η0]; split_ifs with hs; exacts [hs.1 p hp, hSupp𝒯 0 p hp]
  have hae_eq : ∀ᵐ s ∂(volume.restrict (Set.Ici (0 : ℝ))), η0 s = η_raw s := by
    filter_upwards [ae_restrict_mem measurableSet_Ici,
      (hasZeroOffSupportIntegral_iff_ae hη_raw).mp hP1_raw, hP2_raw] with s hs h1 h2
    have hext_s : η_ext s = η_raw s := by dsimp only [η_ext]; rw [Real.coe_toNNReal s hs]
    have hsG : s ∈ Good := ⟨fun p hp ↦ hext_s ▸ h1 p hp, by rw [hext_s, h2]⟩
    dsimp only [η0]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hsG h, hext_s]
  have hM0 : SolvesRateControl m0 η0 M0 := fun t x ↦ by
    rw [MeasureTheory.integral_congr_ae (by
      filter_upwards [ae_mono (Measure.restrict_mono Set.Icc_subset_Ici_self le_rfl) hae_eq]
        with s hs; rw [hs])]
    exact hM0_raw t x
  have hcost_eq : rateControlCost G hG η0 M0 = rateControlCost G hG η_raw M0 := by
    rw [rateControlCost_eq_joint_lintegral, rateControlCost_eq_joint_lintegral]
    exact MeasureTheory.lintegral_congr_ae (by filter_upwards [hae_eq] with s hs using by rw [hs])
  have hcost_real : (rateControlCost G hG η0 M0).toReal ≤ (simcRate G hG A m0).toReal + ε := by
    rw [hcost_eq]
    have hle := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hI_ne_top, ENNReal.ofReal_ne_top⟩) hcost_lt.le
    rwa [ENNReal.toReal_add hI_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at hle
  refine ⟨m0, η0, M0, 𝒯0, hη0_meas,
    ⟨hη0_meas.comp measurable_subtype_coe, fun p hp t _ ↦ by simp [hη0_supp _ p hp],
      Eventually.of_forall hη0_bal, M0, 𝒯0, hM0, hLip𝒯, hBal𝒯, hSupp𝒯⟩,
    hM0, hη0_bal, hη0_supp, hLip𝒯, hBal𝒯, hSupp𝒯, hcost_eq ▸ hcost_ne_top, by linarith⟩

private theorem step1_log_perturbation_le {δGπ ε κ₁ : ℝ} (hδ : 0 < δGπ) (hε : 0 < ε)
    (hκ_pos : 0 < κ₁) (hκ_le : κ₁ ≤ 1)
    (hκ_sq : κ₁ ≤ (ε / (2 * (8 + 2 * |Real.log δGπ|))) ^ 2) :
    (1 - (1 - κ₁) ^ 2) * |Real.log ((κ₁ / 2) * δGπ)| ≤ ε / 2 := by
  let C_log : ℝ := 8 + 2 * |Real.log δGπ|
  have hC_pos : 0 < C_log := by positivity
  have hy0 : 0 < κ₁ / 2 := by positivity
  have hsq_y : 0 < Real.sqrt (κ₁ / 2) := Real.sqrt_pos.mpr hy0
  have hmul_log : (κ₁ / 2) * |Real.log (κ₁ / 2)| ≤ 2 * Real.sqrt (κ₁ / 2) := by
    rw [abs_of_nonpos (Real.log_nonpos hy0.le (by linarith)),
      show -Real.log (κ₁ / 2) = 2 * Real.log (Real.sqrt (κ₁ / 2))⁻¹ by
        rw [Real.log_inv, Real.log_sqrt hy0.le]; ring]
    have hle' : Real.log (Real.sqrt (κ₁ / 2))⁻¹ ≤ (Real.sqrt (κ₁ / 2))⁻¹ :=
      (Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_y)).trans (by linarith)
    calc (κ₁ / 2) * (2 * Real.log (Real.sqrt (κ₁ / 2))⁻¹)
        ≤ (κ₁ / 2) * (2 * (Real.sqrt (κ₁ / 2))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle' zero_le_two) hy0.le
      _ = 2 * Real.sqrt (κ₁ / 2) := by
          have h2 := Real.mul_self_sqrt hy0.le; field_simp [hsq_y.ne']; linarith
  have hlog_split : |Real.log ((κ₁ / 2) * δGπ)| ≤ |Real.log (κ₁ / 2)| + |Real.log δGπ| :=
    (Real.log_mul hy0.ne' hδ.ne') ▸ abs_add_le _ _
  have hsq_half : Real.sqrt (κ₁ / 2) ≤ Real.sqrt κ₁ := Real.sqrt_le_sqrt (by linarith)
  have hκ_le_sq : κ₁ ≤ Real.sqrt κ₁ :=
    (Real.sqrt_sq hκ_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  have hsq_bound : Real.sqrt κ₁ ≤ ε / (2 * C_log) :=
    (Real.sqrt_le_sqrt hκ_sq).trans_eq (Real.sqrt_sq (by positivity))
  calc (1 - (1 - κ₁) ^ 2) * |Real.log ((κ₁ / 2) * δGπ)|
      ≤ (2 * κ₁) * (|Real.log (κ₁ / 2)| + |Real.log δGπ|) :=
        mul_le_mul (by nlinarith) hlog_split (abs_nonneg _) (by positivity)
    _ = 4 * ((κ₁ / 2) * |Real.log (κ₁ / 2)|) + 2 * (κ₁ * |Real.log δGπ|) := by ring
    _ ≤ C_log * Real.sqrt κ₁ := by
        have h := mul_le_mul_of_nonneg_right hκ_le_sq (abs_nonneg (Real.log δGπ))
        dsimp [C_log]; linarith
    _ ≤ C_log * (ε / (2 * C_log)) := mul_le_mul_of_nonneg_left hsq_bound hC_pos.le
    _ = ε / 2 := by field_simp [hC_pos.ne']

/-- Convex mixing with the stationary fixed point $\pi^*$ and time reversal on $[0, T]$ produces a
nondegenerate time-reversed control $(\hat\eta^1, \hat M^1)$ with uniform lower bounds $\delta$ and
$\delta_0^{M_1}$, truncated horizon cost bound, and an irreducible transition kernel $Q$ with unique
stationary distribution $q = \hat M^1(0)$. -/
theorem exists_nondegenerate_timeReversed_control {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {A : Matrix S S ℝ}
    (hAff : IsKernelAffine G) (hComm : HasCommunicationStructure G A)
    (hFix : HasPositiveFixedPoint G) {F : ProbabilityMeasure S → ℝ} {L_F : ℝ} (hLF : 0 < L_F)
    (hFLip : ∀ m₁ m₂, |F m₁ - F m₂| ≤ L_F * l1Dist m₁ m₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ₀_A T δ δ₀_M1 : ℝ) (q : ProbabilityMeasure S) (Q : Matrix S S ℝ)
      (η1Hat : ℝ → ProbabilityMeasure (S × S)) (M1Hat : ℝ → ProbabilityMeasure S),
      0 < δ₀_A ∧
      (∀ x y : S, (x, y) ∈ posSupport A → ∀ m : ProbabilityMeasure S,
        δ₀_A * minProbMass m ≤ G m x y) ∧
      1 ≤ T ∧ 0 < δ ∧ δ ≤ 1 / 4 ∧ δ * δ₀_A ≤ 1 / 2 ∧ 0 < δ₀_M1 ∧ δ₀_M1 ≤ 1 / 16 ∧
      Real.exp (-T + 1) * |Real.log (δ * δ₀_A / 8)| ≤ ε ∧
      Real.exp (-T + 1) * |Real.log δ₀_M1| ≤ ε ∧
      Measurable η1Hat ∧ Continuous M1Hat ∧
      (∀ s : ℝ, fstProb (η1Hat s) = sndProb (η1Hat s)) ∧
      (∀ s : ℝ, ∀ p ∈ posSupport A, δ ≤ probMass (η1Hat s) p) ∧
      (∀ s : ℝ, ∀ p ∉ posSupport A, probMass (η1Hat s) p = 0) ∧
      (∀ s : ℝ, ∀ x : S, δ ≤ probMass (M1Hat s) x) ∧
      M1Hat 0 = q ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : S,
        probMass (M1Hat t) x = probMass q x +
          (∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η1Hat s)) x) -
          ∫ s in Set.Icc (0 : ℝ) t, probMass (M1Hat s) x) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t → l1Dist (M1Hat s) (M1Hat t) ≤ 2 * |s - t|) ∧
      (∀ s : ℝ, klDiv (η1Hat s : Measure (S × S))
        (semiDirectProb (fstProb (η1Hat s)) (G (M1Hat s)) (hG _) : Measure (S × S)) ≤
          ENNReal.ofReal |Real.log δ₀_M1|) ∧
      F (M1Hat T) + Real.exp (-T) * ∫ s in Set.Icc (0 : ℝ) T, Real.exp s *
        (klDiv (η1Hat s : Measure (S × S))
          (semiDirectProb (fstProb (η1Hat s)) (G (M1Hat s)) (hG _) : Measure (S × S))).toReal ≤
        (laplaceDual (simcRate G hG A) F).toReal + 3 * ε ∧
      IsStochasticMatrix Q ∧ Q.IsIrreducible ∧
      (∀ x y : S, Q x y = 0 ↔ (x, y) ∉ posSupport A) ∧
      (∀ x y : S, (x, y) ∈ posSupport A → δ ≤ Q x y) ∧
      IsStationaryMeasure Q (probMass q) ∧
      (∀ μ : ProbabilityMeasure S, IsStationaryMeasure Q (probMass μ) → μ = q) := by
  classical
  rcases exists_nearOptimal_admissibleControl hG hComm hFix hLF hFLip hε with
    ⟨m0, η0, M0, 𝒯0, hη0_m, _, hM0, hη0_bal, hη0_supp, _, hBal𝒯, hSupp𝒯, hcost0_fin, hcost0_le⟩
  rcases hComm with ⟨hA, hIrr, hA_comp, δ₀_A, hδ₀A_pos, hG_low⟩
  rcases hFix with ⟨πstar, hπ_pos, hπ_fix⟩
  obtain ⟨δ₀_π, hδ₀π_def⟩ : ∃ v, v = minProbMass πstar := ⟨_, rfl⟩
  have hδ₀π_pos : 0 < δ₀_π := hδ₀π_def ▸ minProbMass_pos_iff.mpr hπ_pos
  have hδ₀π_le1 : δ₀_π ≤ 1 := hδ₀π_def ▸ minProbMass_le_one πstar
  have hδ₀π_le : ∀ x : S, δ₀_π ≤ probMass πstar x := fun x ↦ hδ₀π_def ▸ minProbMass_le πstar x
  obtain ⟨x₀⟩ := ‹Nonempty S›
  obtain ⟨y₀, hxy₀⟩ := exists_edge_posSupport hG hA_comp πstar x₀
  have hδAδπ_le1 : δ₀_A * δ₀_π ≤ 1 := by
    linarith [hδ₀π_def ▸ hG_low x₀ y₀ hxy₀ πstar, (hG πstar).row_sum x₀,
      Finset.single_le_sum (fun y _ ↦ (hG πstar).nonneg x₀ y) (Finset.mem_univ y₀)]
  obtain ⟨δGπ, hδGπ_def⟩ : ∃ v, v = δ₀_A * δ₀_π ^ 2 := ⟨_, rfl⟩
  have hδGπ_pos : 0 < δGπ := by rw [hδGπ_def]; positivity
  have hδGπ_le_π : δGπ ≤ δ₀_π := by rw [hδGπ_def]; nlinarith
  have hδGπ_le1 : δGπ ≤ 1 := hδGπ_le_π.trans hδ₀π_le1
  have hδGπ_mul_A : δGπ * δ₀_A ≤ 1 := by
    rw [hδGπ_def, show δ₀_A * δ₀_π ^ 2 * δ₀_A = (δ₀_A * δ₀_π) ^ 2 by ring]
    nlinarith [mul_pos hδ₀A_pos hδ₀π_pos]
  obtain ⟨ηstar, hηstar_def⟩ : ∃ v, v = semiDirectProb πstar (G πstar) (hG πstar) := ⟨_, rfl⟩
  have hηstar_fst : fstProb ηstar = πstar := hηstar_def ▸ fstProb_semiDirectProb _ _ _
  have hηstar_snd : sndProb ηstar = πstar := ext_probMass fun y ↦ by
    rw [hηstar_def, probMass_sndProb_semiDirectProb, hπ_fix y]
  have hηstar_low : ∀ p ∈ posSupport A, δGπ ≤ probMass ηstar p := fun p hp ↦ by
    rw [hηstar_def, probMass_semiDirectProb, hδGπ_def,
      show δ₀_A * δ₀_π ^ 2 = δ₀_π * (δ₀_A * δ₀_π) by ring]
    exact mul_le_mul (hδ₀π_le p.1) (hδ₀π_def ▸ hG_low p.1 p.2 hp πstar)
      (by positivity) (probMass_nonneg _ _)
  have hηstar_supp : ∀ p ∉ posSupport A, probMass ηstar p = 0 := fun p hp ↦ by
    rw [hηstar_def, probMass_semiDirectProb,
      hA_comp.2 p.1 p.2 ((hA.notMem_posSupport_iff).mp hp) πstar, mul_zero]
  obtain ⟨κ₁, hκ₁_def⟩ : ∃ v,
      v = min (1 / 4) (min (ε / (4 * L_F)) ((ε / (2 * (8 + 2 * |Real.log δGπ|))) ^ 2)) := ⟨_, rfl⟩
  have hκ₁_pos : 0 < κ₁ := by
    rw [hκ₁_def]
    exact lt_min (by norm_num) (lt_min (div_pos hε (by positivity)) (sq_pos_of_pos (by positivity)))
  have hκ₁_le_quarter : κ₁ ≤ 1 / 4 := hκ₁_def ▸ min_le_left _ _
  have hκ₁_le1 : κ₁ ≤ 1 := hκ₁_le_quarter.trans (by norm_num)
  have hκ₁_F : κ₁ ≤ ε / (4 * L_F) := hκ₁_def ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hκ₁_sq : κ₁ ≤ (ε / (2 * (8 + 2 * |Real.log δGπ|))) ^ 2 :=
    hκ₁_def ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨m1, hm1_def⟩ : ∃ v, v = convexCombProb κ₁ hκ₁_pos.le hκ₁_le1 πstar m0 := ⟨_, rfl⟩
  obtain ⟨η1, hη1_def⟩ : ∃ v : ℝ → ProbabilityMeasure (S × S),
      v = fun s ↦ convexCombProb κ₁ hκ₁_pos.le hκ₁_le1 ηstar (η0 s) := ⟨_, rfl⟩
  obtain ⟨M1, hM1_def⟩ : ∃ v : C(ℝ≥0, ProbabilityMeasure S),
      ∀ t, v t = convexCombProb κ₁ hκ₁_pos.le hκ₁_le1 πstar (M0 t) :=
    ⟨⟨fun t ↦ convexCombProb κ₁ hκ₁_pos.le hκ₁_le1 πstar (M0 t),
      continuous_iff_continuousAt.mpr fun t ↦ by
        rw [ContinuousAt, tendsto_iff_forall_probMass]; intro x; simp_rw [probMass_convexCombProb]
        exact tendsto_const_nhds.add (tendsto_const_nhds.mul
          (((continuous_probMass x).comp M0.continuous).continuousAt.tendsto))⟩, fun _ ↦ rfl⟩
  obtain ⟨𝒯1, h𝒯1_def⟩ : ∃ v : C(ℝ≥0, ProbabilityMeasure (S × S)),
      ∀ t, v t = convexCombProb κ₁ hκ₁_pos.le hκ₁_le1 ηstar (𝒯0 t) :=
    ⟨⟨fun t ↦ convexCombProb κ₁ hκ₁_pos.le hκ₁_le1 ηstar (𝒯0 t),
      continuous_iff_continuousAt.mpr fun t ↦ by
        rw [ContinuousAt, tendsto_iff_forall_probMass]; intro p; simp_rw [probMass_convexCombProb]
        exact tendsto_const_nhds.add (tendsto_const_nhds.mul
          (((continuous_probMass p).comp 𝒯0.continuous).continuousAt.tendsto))⟩, fun _ ↦ rfl⟩
  have hη1_m : Measurable η1 := measurable_iff_forall_probMass.mpr fun p ↦ by
    simp_rw [hη1_def, probMass_convexCombProb]
    exact measurable_const.add (measurable_const.mul ((measurable_iff_forall_probMass.mp hη0_m) p))
  have hη1_fst : ∀ s, fstProb (η1 s) =
      convexCombProb κ₁ hκ₁_pos.le hκ₁_le1 πstar (fstProb (η0 s)) := fun s ↦ by
    rw [hη1_def, fstProb_convexCombProb, hηstar_fst]
  have hη1_bal : ∀ s, fstProb (η1 s) = sndProb (η1 s) := fun s ↦ by
    rw [hη1_def, fstProb_convexCombProb, sndProb_convexCombProb, hηstar_fst, hηstar_snd, hη0_bal]
  have hη1_supp : ∀ s, ∀ p ∉ posSupport A, probMass (η1 s) p = 0 := fun s p hp ↦ by
    rw [hη1_def, probMass_convexCombProb, hηstar_supp p hp, hη0_supp s p hp]; ring
  have hM1_sol : SolvesRateControl m1 η1 M1 := fun t x ↦ by
    have hη_i := integrableOn_Icc_probMass (measurable_fstProb.comp hη0_m) x 0 t
    have hM_i : IntegrableOn (fun s ↦ probMass (M0 (Real.toNNReal s)) x) (Set.Icc (0 : ℝ) t) :=
      (((continuous_probMass x).comp (M0.continuous.comp
        continuous_real_toNNReal)).continuousOn).integrableOn_Icc (μ := volume)
    have hint : ∀ {g : ℝ → ℝ}, IntegrableOn g (Set.Icc (0 : ℝ) t) →
        ∫ s in Set.Icc (0 : ℝ) t, (κ₁ * probMass πstar x + (1 - κ₁) * g s) =
          κ₁ * (t : ℝ) * probMass πstar x + (1 - κ₁) * ∫ s in Set.Icc (0 : ℝ) t, g s := fun hg ↦ by
      rw [integral_add ((continuousOn_const (c := κ₁ * probMass πstar x)).integrableOn_Icc
          (μ := volume)) (hg.const_mul _),
        setIntegral_const, smul_eq_mul, integral_const_mul,
        show volume.real (Set.Icc (0 : ℝ) (t : ℝ)) = (t : ℝ) by
          simp [Real.volume_real_Icc_of_le (NNReal.coe_nonneg t)]]; ring
    have h1 : ∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η1 s)) x = κ₁ * (t : ℝ) *
        probMass πstar x + (1 - κ₁) * ∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η0 s)) x := by
      simp_rw [hη1_fst, probMass_convexCombProb]; exact hint hη_i
    have h2 : ∫ s in Set.Icc (0 : ℝ) t, probMass (M1 (Real.toNNReal s)) x = κ₁ * (t : ℝ) *
        probMass πstar x + (1 - κ₁) * ∫ s in Set.Icc (0 : ℝ) t, probMass (M0 (Real.toNNReal s)) x :=
      by simp_rw [hM1_def, probMass_convexCombProb]; exact hint hM_i
    rw [hM1_def, hm1_def, probMass_convexCombProb, probMass_convexCombProb, h1, h2, hM0 t x]; ring
  obtain ⟨lam, hlam_def⟩ : ∃ v, v = (1 - κ₁) ^ 2 := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := hlam_def ▸ sq_nonneg _
  have hlam1 : lam ≤ 1 := by rw [hlam_def]; nlinarith
  have hprod_le : (1 - lam) * |Real.log ((κ₁ / 2) * δGπ)| ≤ ε / 2 :=
    hlam_def ▸ step1_log_perturbation_le hδGπ_pos hε hκ₁_pos hκ₁_le1 hκ₁_sq
  have h2mk_pos : 0 < 2 - κ₁ := by linarith
  have hq1_0 : 0 ≤ (2 - κ₁)⁻¹ := inv_nonneg.mpr h2mk_pos.le
  have hq1_1 : (2 - κ₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hq2_0 : 0 ≤ κ₁ / (2 - κ₁) := div_nonneg hκ₁_pos.le h2mk_pos.le
  have hq2_1 : κ₁ / (2 - κ₁) ≤ 1 := (div_le_one h2mk_pos).mpr (by linarith)
  have hkl_step : ∀ s : ℝ,
      klDiv (η1 s : Measure (S × S))
        (semiDirectProb (fstProb (η1 s)) (G (M1 (Real.toNNReal s))) (hG _) : Measure (S × S)) ≤
      ENNReal.ofReal lam *
        klDiv (η0 s : Measure (S × S))
          (semiDirectProb (fstProb (η0 s)) (G (M0 (Real.toNNReal s))) (hG _) : Measure (S × S)) +
      ENNReal.ofReal (ε / 2) := fun s ↦ by
    let τs : ProbabilityMeasure (S × S) := convexCombProb (2 - κ₁)⁻¹ hq1_0 hq1_1 ηstar (η0 s)
    let ρ₁ := semiDirectProb (fstProb (η0 s)) (G πstar) (hG πstar)
    let ρ₂ := semiDirectProb πstar (G (M0 (Real.toNNReal s))) (hG _)
    let σs := convexCombProb (κ₁ / (2 - κ₁)) hq2_0 hq2_1 ηstar
      (convexCombProb (1 / 2) (by norm_num) (by norm_num) ρ₁ ρ₂)
    have hη_eq : η1 s = convexCombProb lam hlam0 hlam1 (η0 s) τs := ext_probMass fun p ↦ by
      rw [hη1_def]; simp only [τs, probMass_convexCombProb, hlam_def]
      field_simp [h2mk_pos.ne']; ring
    have href_eq : semiDirectProb (fstProb (η1 s)) (G (M1 (Real.toNNReal s))) (hG _) =
        convexCombProb lam hlam0 hlam1
          (semiDirectProb (fstProb (η0 s)) (G (M0 (Real.toNNReal s))) (hG _)) σs :=
      ext_probMass fun p ↦ by
        have hGM : G (M1 (Real.toNNReal s)) p.1 p.2 =
            κ₁ * G πstar p.1 p.2 + (1 - κ₁) * G (M0 (Real.toNNReal s)) p.1 p.2 := by
          rw [hM1_def, hAff]; simp
        simp only [probMass_semiDirectProb, hη1_fst, probMass_convexCombProb, hGM, σs, ρ₁, ρ₂,
          hηstar_def, hlam_def]; field_simp [h2mk_pos.ne']; ring
    have hσ_low : ∀ p ∈ posSupport A, (κ₁ / 2) * δGπ ≤ probMass σs p := fun p hp ↦ by
      have h1 : (κ₁ / 2) * δGπ ≤ (κ₁ / (2 - κ₁)) * probMass ηstar p :=
        mul_le_mul (div_le_div_of_nonneg_left hκ₁_pos.le h2mk_pos (by linarith))
          (hηstar_low p hp) hδGπ_pos.le hq2_0
      dsimp only [σs]; rw [probMass_convexCombProb]
      linarith [mul_nonneg (sub_nonneg.mpr hq2_1)
        (probMass_nonneg (convexCombProb (1 / 2) (by norm_num) (by norm_num) ρ₁ ρ₂) p)]
    have hkl_τσ : klDiv (τs : Measure (S × S)) (σs : Measure (S × S)) ≤
        ENNReal.ofReal |Real.log ((κ₁ / 2) * δGπ)| :=
      klDiv_le_ofReal_abs_log_of_lower (by positivity)
        ((mul_le_mul (by linarith : κ₁ / 2 ≤ 1 / 8) hδGπ_le1 hδGπ_pos.le (by norm_num)).trans
          (by norm_num)) (fun p hp ↦ by simp [τs, hηstar_supp p hp, hη0_supp s p hp]) hσ_low
    rw [href_eq, hη_eq]
    refine (klDiv_convexCombProb_le hlam0 hlam1 _ _ _ _).trans (add_le_add_right ?_ _)
    exact ((mul_le_mul_right hkl_τσ _).trans_eq
      (ENNReal.ofReal_mul (sub_nonneg.mpr hlam1)).symm).trans (ENNReal.ofReal_le_ofReal hprod_le)
  have hcost1_le : rateControlCost G hG η1 M1 ≤
      rateControlCost G hG η0 M0 + ENNReal.ofReal (ε / 2) := by
    rw [rateControlCost_eq_joint_lintegral, rateControlCost_eq_joint_lintegral]
    have hmeas_exp : Measurable (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-s))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp continuous_neg).measurable
    have hmeas_kl0 : Measurable (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-s)) *
        klDiv (η0 s : Measure (S × S))
          (semiDirectProb (fstProb (η0 s)) (G (M0 (Real.toNNReal s))) (hG _) : Measure (S × S))) :=
      hmeas_exp.mul (measurable_klDiv_probMeasure.comp (hη0_m.prodMk
        (measurable_semiDirectProb_path hG (hAff.hasKernelLipschitz_card hG) hη0_m
          (M0.continuous.comp continuous_real_toNNReal))))
    calc ∫⁻ s in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) * klDiv (η1 s : Measure (S × S))
            (semiDirectProb (fstProb (η1 s)) (G (M1 (Real.toNNReal s))) (hG _) : Measure (S × S))
        ≤ ∫⁻ s in Set.Ici (0 : ℝ), (ENNReal.ofReal lam * (ENNReal.ofReal (Real.exp (-s)) *
            klDiv (η0 s : Measure (S × S))
              (semiDirectProb (fstProb (η0 s)) (G (M0 (Real.toNNReal s)))
                (hG _) : Measure (S × S))) +
            ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal (ε / 2)) :=
          lintegral_mono fun s ↦
            (mul_le_mul_right (hkl_step s) _).trans_eq (by rw [mul_add, mul_left_comm])
      _ = ENNReal.ofReal lam * (∫⁻ s in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) *
            klDiv (η0 s : Measure (S × S))
              (semiDirectProb (fstProb (η0 s)) (G (M0 (Real.toNNReal s)))
                (hG _) : Measure (S × S))) +
            ENNReal.ofReal (ε / 2) := by
          rw [lintegral_add_left (hmeas_kl0.const_mul _), lintegral_const_mul _ hmeas_kl0,
            lintegral_mul_const _ hmeas_exp, lintegral_exp_neg_Ici, one_mul]
      _ ≤ _ := add_le_add_left (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hlam1)) _
  have hcost1_fin : rateControlCost G hG η1 M1 ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hcost0_fin, ENNReal.ofReal_ne_top⟩) hcost1_le
  have h358 : F m1 + (rateControlCost G hG η1 M1).toReal ≤
      (laplaceDual (simcRate G hG A) F).toReal + 3 * ε := by
    have hl1 : l1Dist m1 m0 ≤ 2 * κ₁ := by
      rw [l1Dist_eq_sum]
      calc ∑ x : S, |probMass m1 x - probMass m0 x| = κ₁ * l1Dist πstar m0 := by
            rw [l1Dist_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [hm1_def, probMass_convexCombProb,
              show κ₁ * probMass πstar x + (1 - κ₁) * probMass m0 x - probMass m0 x =
                κ₁ * (probMass πstar x - probMass m0 x) by ring, abs_mul, abs_of_pos hκ₁_pos]
        _ ≤ 2 * κ₁ := by linarith [mul_le_mul_of_nonneg_left (l1Dist_le_two πstar m0) hκ₁_pos.le]
    have hF_diff : |F m1 - F m0| ≤ ε / 2 :=
      ((hFLip m1 m0).trans (mul_le_mul_of_nonneg_left hl1 hLF.le)).trans
        ((mul_le_mul_of_nonneg_left (by linarith : 2 * κ₁ ≤ 2 * (ε / (4 * L_F))) hLF.le).trans_eq
          (by field_simp [hLF.ne']; ring))
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hcost0_fin, ENNReal.ofReal_ne_top⟩)
      hcost1_le
    rw [ENNReal.toReal_add hcost0_fin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at htr
    linarith [(abs_le.mp hF_diff).2]
  obtain ⟨δ, hδ_def⟩ : ∃ v, v = κ₁ * δGπ := ⟨_, rfl⟩
  obtain ⟨δ₀_M1, hδM_def⟩ : ∃ v, v = κ₁ ^ 2 * δGπ := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  have hδ_le : δ ≤ 1 / 4 := by
    rw [hδ_def]
    exact (mul_le_mul hκ₁_le_quarter hδGπ_le1 hδGπ_pos.le (by norm_num)).trans_eq (mul_one _)
  have hδA_le : δ * δ₀_A ≤ 1 / 2 := by
    rw [hδ_def, show κ₁ * δGπ * δ₀_A = κ₁ * (δGπ * δ₀_A) by ring]
    exact (mul_le_mul hκ₁_le_quarter hδGπ_mul_A (by positivity) (by norm_num)).trans (by norm_num)
  have hδM_pos : 0 < δ₀_M1 := by rw [hδM_def]; positivity
  have hδM_le : δ₀_M1 ≤ 1 / 16 := by
    rw [hδM_def]
    have hsq16 : κ₁ ^ 2 ≤ 1 / 16 := by
      simpa [sq] using (mul_le_mul hκ₁_le_quarter hκ₁_le_quarter hκ₁_pos.le (by norm_num)).trans_eq
        (by norm_num : (1 / 4 : ℝ) * (1 / 4) = 1 / 16)
    exact (mul_le_mul hsq16 hδGπ_le1 hδGπ_pos.le (by norm_num)).trans_eq (mul_one _)
  have hkl1_bd : ∀ s : ℝ, klDiv (η1 s : Measure (S × S))
      (semiDirectProb (fstProb (η1 s)) (G (M1 (Real.toNNReal s))) (hG _) : Measure (S × S)) ≤
      ENNReal.ofReal |Real.log δ₀_M1| := fun s ↦
    klDiv_le_ofReal_abs_log_of_lower hδM_pos (hδM_le.trans (by norm_num)) (hη1_supp s) fun p hp ↦ by
      have hGM : G (M1 (Real.toNNReal s)) p.1 p.2 =
          κ₁ * G πstar p.1 p.2 + (1 - κ₁) * G (M0 (Real.toNNReal s)) p.1 p.2 := by
        rw [hM1_def, hAff]; simp
      rw [probMass_semiDirectProb, hη1_fst, probMass_convexCombProb, hGM]
      have hlow := hηstar_low p hp; rw [hηstar_def, probMass_semiDirectProb] at hlow
      have h3 : δ₀_M1 ≤ (κ₁ * probMass πstar p.1) * (κ₁ * G πstar p.1 p.2) := by
        rw [hδM_def, show (κ₁ * probMass πstar p.1) * (κ₁ * G πstar p.1 p.2) =
          κ₁ ^ 2 * (probMass πstar p.1 * G πstar p.1 p.2) by ring]
        exact mul_le_mul_of_nonneg_left hlow (sq_nonneg κ₁)
      have ha1 := mul_nonneg (sub_nonneg.mpr hκ₁_le1) (probMass_nonneg (fstProb (η0 s)) p.1)
      have ha2 := mul_nonneg (sub_nonneg.mpr hκ₁_le1) ((hG (M0 (Real.toNNReal s))).nonneg p.1 p.2)
      exact h3.trans (mul_le_mul (by linarith) (by linarith)
        (mul_nonneg hκ₁_pos.le ((hG πstar).nonneg _ _))
        (add_nonneg (mul_nonneg hκ₁_pos.le (probMass_nonneg _ _)) ha1))
  obtain ⟨K_T, hKT_def⟩ : ∃ v, v = max |Real.log (δ * δ₀_A / 8)| |Real.log δ₀_M1| := ⟨_, rfl⟩
  have hKT_nn : 0 ≤ K_T := hKT_def ▸ le_trans (abs_nonneg _) (le_max_left _ _)
  obtain ⟨T, hT_def⟩ : ∃ v, v = max 1 (1 + Real.log ((K_T + 1) / ε)) := ⟨_, rfl⟩
  have hT_ge1 : 1 ≤ T := hT_def ▸ le_max_left _ _
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos hT_ge1
  have hT_bound : Real.exp (-T + 1) * K_T ≤ ε := by
    have hT_log : 1 + Real.log ((K_T + 1) / ε) ≤ T := by rw [hT_def]; exact le_max_right _ _
    have hexp : (K_T + 1) / ε ≤ Real.exp (T - 1) := by
      have hpos_div : 0 < (K_T + 1) / ε := div_pos (by linarith) hε
      calc (K_T + 1) / ε = Real.exp (Real.log ((K_T + 1) / ε)) := (Real.exp_log hpos_div).symm
        _ ≤ Real.exp (T - 1) := Real.exp_le_exp.mpr (by linarith)
    have hinv : Real.exp (-T + 1) ≤ ε / (K_T + 1) := by
      rw [show -T + 1 = -(T - 1) by ring, Real.exp_neg, ← one_div,
        div_le_div_iff₀ (Real.exp_pos _) (by linarith : 0 < K_T + 1), one_mul, mul_comm ε]
      exact (div_le_iff₀ hε).mp hexp
    exact ((mul_le_mul_of_nonneg_right hinv hKT_nn).trans
      (mul_le_mul_of_nonneg_left (by linarith : K_T ≤ K_T + 1) (by positivity))).trans_eq
      (div_mul_cancel₀ ε (by linarith))
  let η1Hat : ℝ → ProbabilityMeasure (S × S) := fun u ↦ η1 (Real.toNNReal (T - u))
  let M1Hat : ℝ → ProbabilityMeasure S := fun u ↦ M1 (Real.toNNReal (T - u))
  let Tnn : ℝ≥0 := ⟨T, hT_pos.le⟩
  let q : ProbabilityMeasure S := M1 Tnn
  let Q : Matrix S S ℝ := disintegrateMatrix (𝒯1 Tnn)
  have hη1Hat_m : Measurable η1Hat :=
    hη1_m.comp (measurable_subtype_coe.comp
      (continuous_real_toNNReal.comp (continuous_const.sub continuous_id)).measurable)
  have hM1Hat_cont : Continuous M1Hat :=
    M1.continuous.comp (continuous_real_toNNReal.comp (continuous_const.sub continuous_id))
  have hM1Hat_eq : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : S,
      probMass (M1Hat t) x = probMass q x +
        (∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η1Hat s)) x) -
        ∫ s in Set.Icc (0 : ℝ) t, probMass (M1Hat s) x := fun t ht x ↦ by
    have hTsub : 0 ≤ T - t := sub_nonneg.mpr ht.2
    let tsub : ℝ≥0 := ⟨T - t, hTsub⟩
    have hrev : ∀ g : ℝ → ℝ, ∫ r in Set.Ioc (T - t) T, g r =
        ∫ s in Set.Icc (0 : ℝ) t, g (T - s) := fun g ↦ by
      rw [← intervalIntegral.integral_of_le (by linarith [ht.1]),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
      simpa only [sub_zero] using
        (intervalIntegral.integral_comp_sub_left (f := g) T (a := (0 : ℝ)) (b := t)).symm
    have hη_rev : ∫ r in Set.Ioc (T - t) T, probMass (fstProb (η1 r)) x =
        ∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η1Hat s)) x :=
      (hrev _).trans <| setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        dsimp only [η1Hat]; rw [Real.coe_toNNReal _ (by linarith [hs.2, ht.2])]
    have hM_rev : ∫ r in Set.Ioc (T - t) T, probMass (M1 (Real.toNNReal r)) x =
        ∫ s in Set.Icc (0 : ℝ) t, probMass (M1Hat s) x := hrev _
    have hηi := integrableOn_Icc_probMass (measurable_fstProb.comp hη1_m) x 0 T
    have hMi : IntegrableOn (fun r ↦ probMass (M1 (Real.toNNReal r)) x) (Set.Icc 0 T) :=
      (((continuous_probMass x).comp (M1.continuous.comp
        continuous_real_toNNReal)).continuousOn).integrableOn_Icc (μ := volume)
    have hMt : probMass (M1Hat t) x = probMass (M1 tsub) x :=
      congrArg (fun m ↦ probMass m x) (congrArg M1 (Subtype.ext (Real.coe_toNNReal _ hTsub)))
    have h1 := hM1_sol Tnn x
    have h2 := hM1_sol tsub x
    have hη_sub := setIntegral_Icc_sub_Icc hTsub (by linarith [ht.1]) hηi
    have hM_sub := setIntegral_Icc_sub_Icc hTsub (by linarith [ht.1]) hMi
    have hTnn_coe : (Tnn : ℝ) = T := rfl
    have htsub_coe : (tsub : ℝ) = T - t := rfl
    rw [hTnn_coe] at h1; rw [htsub_coe] at h2; dsimp only [q]
    have hη_diff : ∫ r in Set.Ioc (T - t) T, probMass (fstProb (η1 r)) x =
        (∫ r in Set.Icc 0 T, probMass (fstProb (η1 r)) x) -
          ∫ r in Set.Icc 0 (T - t), probMass (fstProb (η1 r)) x := hη_sub.symm
    have hM_diff : ∫ r in Set.Ioc (T - t) T, probMass (M1 (Real.toNNReal r)) x =
        (∫ r in Set.Icc 0 T, probMass (M1 (Real.toNNReal r)) x) -
          ∫ r in Set.Icc 0 (T - t), probMass (M1 (Real.toNNReal r)) x := hM_sub.symm
    linarith [hMt, h1, h2, hη_rev, hM_rev, hη_diff, hM_diff]
  have hM1Hat_eq_ode : ∀ t ∈ Set.Icc (0 : ℝ) T,
      M1Hat t = timeRevODESolution q η1Hat hη1Hat_m t := fun t ht ↦ by
    have hle := l1Dist_timeRevODE_le_of_forcing_bound (S := S) hT_pos.le le_rfl (q := q)
      (η₁ := η1Hat) (η₂ := η1Hat) (Y₁ := M1Hat) (Y₂ := timeRevODESolution q η1Hat hη1Hat_m)
      (fun x ↦ ((continuous_probMass x).comp hM1Hat_cont).continuousOn)
      (fun x ↦ continuousOn_probMass_timeRevODESolution q η1Hat hη1Hat_m x hT_pos.le)
      hM1Hat_eq (fun u hu x ↦ timeRevODESolution_integral_eq q η1Hat hη1Hat_m hu.1 x)
      (fun _ _ ↦ by simp) t ht
    rw [zero_mul] at hle
    exact l1Dist_eq_zero_iff.mp (le_antisymm hle (l1Dist_nonneg _ _))
  have hM1Hat_lip : ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t →
      l1Dist (M1Hat s) (M1Hat t) ≤ 2 * |s - t| := fun s hs t ht ↦ by
    have hclamp : ∀ u : ℝ, M1Hat u = M1Hat (min u T) := fun u ↦ by
      by_cases hu : u ≤ T
      · rw [min_eq_left hu]
      · push Not at hu; rw [min_eq_right hu.le]; dsimp only [M1Hat]
        rw [Real.toNNReal_of_nonpos (by linarith), sub_self, Real.toNNReal_zero]
    have hmin_abs : |min s T - min t T| ≤ |s - t| := by
      have hsub1 : ∀ a b : ℝ, min a T - min b T ≤ |a - b| := fun a b ↦ by
        rcases le_total a T with ha | ha <;> rcases le_total b T with hb | hb
        · rw [min_eq_left ha, min_eq_left hb]; exact le_abs_self _
        · rw [min_eq_left ha, min_eq_right hb]; linarith [abs_nonneg (a - b)]
        · rw [min_eq_right ha, min_eq_left hb]; linarith [le_abs_self (a - b)]
        · rw [min_eq_right ha, min_eq_right hb, sub_self]; exact abs_nonneg _
      exact abs_le.mpr ⟨by rw [abs_sub_comm]; linarith [hsub1 t s], hsub1 s t⟩
    rw [hclamp s, hclamp t,
      hM1Hat_eq_ode (min s T) ⟨le_min hs hT_pos.le, min_le_right s T⟩,
      hM1Hat_eq_ode (min t T) ⟨le_min ht hT_pos.le, min_le_right t T⟩]
    exact (l1Dist_timeRevODESolution_le_two_mul q η1Hat hη1Hat_m
        (le_min ht hT_pos.le) (le_min hs hT_pos.le)).trans
      (mul_le_mul_of_nonneg_left hmin_abs zero_le_two)
  have hcost_rev : F (M1Hat T) + Real.exp (-T) * ∫ s in Set.Icc (0 : ℝ) T, Real.exp s *
      (klDiv (η1Hat s : Measure (S × S))
        (semiDirectProb (fstProb (η1Hat s)) (G (M1Hat s)) (hG _) : Measure (S × S))).toReal ≤
      (laplaceDual (simcRate G hG A) F).toReal + 3 * ε := by
    have hMT : M1Hat T = m1 := by
      dsimp only [M1Hat]; rw [sub_self, Real.toNNReal_zero]; exact hM1_sol.apply_zero
    rw [hMT]
    let g_fwd : ℝ → ℝ := fun r ↦ Real.exp (-r) * (klDiv (η1 r : Measure (S × S))
      (semiDirectProb (fstProb (η1 r)) (G (M1 (Real.toNNReal r))) (hG _) :
        Measure (S × S))).toReal
    have hg_meas : Measurable g_fwd :=
      (Real.continuous_exp.comp continuous_neg).measurable.mul
        (ENNReal.measurable_toReal.comp (measurable_klDiv_probMeasure.comp (hη1_m.prodMk
          (measurable_semiDirectProb_path hG (hAff.hasKernelLipschitz_card hG) hη1_m
            (M1.continuous.comp continuous_real_toNNReal)))))
    have hg_int : IntegrableOn g_fwd (Set.Icc 0 T) :=
      integrableOn_Icc_of_measurable_bounded hg_meas (C := |Real.log δ₀_M1|) fun r hr ↦ by
        dsimp only [g_fwd]
        rw [abs_mul, abs_of_pos (Real.exp_pos (-r)), abs_of_nonneg ENNReal.toReal_nonneg]
        exact (mul_le_of_le_one_left ENNReal.toReal_nonneg
          (Real.exp_le_one_iff.mpr (by linarith [hr.1]))).trans
          (by simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl1_bd r))
    have hch_eq : Real.exp (-T) * ∫ s in Set.Icc (0 : ℝ) T, Real.exp s *
        (klDiv (η1Hat s : Measure (S × S))
          (semiDirectProb (fstProb (η1Hat s)) (G (M1Hat s)) (hG _) : Measure (S × S))).toReal =
        ∫ r in Set.Icc (0 : ℝ) T, g_fwd r := by
      rw [← integral_const_mul, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hT_pos.le, ← intervalIntegral.integral_of_le hT_pos.le]
      have hch := intervalIntegral.integral_comp_sub_left (f := g_fwd) T (a := (0 : ℝ)) (b := T)
      simp only [sub_zero, sub_self] at hch; rw [← hch]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hT_pos.le] at hs; dsimp only [g_fwd, η1Hat, M1Hat]
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs.2), ← mul_assoc, ← Real.exp_add,
        show -T + s = -(T - s) by ring]
    have htrunc : (∫ r in Set.Icc (0 : ℝ) T, g_fwd r) ≤ (rateControlCost G hG η1 M1).toReal := by
      have hof : ENNReal.ofReal (∫ r in Set.Icc (0 : ℝ) T, g_fwd r) ≤
          rateControlCost G hG η1 M1 := by
        rw [ofReal_integral_eq_lintegral_ofReal hg_int
          (Eventually.of_forall fun r ↦ mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg),
          rateControlCost_eq_joint_lintegral]
        refine (lintegral_mono_set Set.Icc_subset_Ici_self).trans (lintegral_mono fun r ↦ ?_)
        dsimp only [g_fwd]
        rw [ENNReal.ofReal_mul (Real.exp_pos (-r)).le,
          ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl1_bd r))]
      have htr := ENNReal.toReal_mono hcost1_fin hof
      rwa [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
        fun r _ ↦ mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)] at htr
    linarith [hch_eq, htrunc, h358]
  have h𝒯1_fst : fstProb (𝒯1 Tnn) = q := by
    rw [h𝒯1_def, fstProb_convexCombProb, hηstar_fst, (hBal𝒯 Tnn).1, ← hM1_def]
  have h𝒯1_snd : sndProb (𝒯1 Tnn) = q := by
    rw [h𝒯1_def, sndProb_convexCombProb, hηstar_snd, (hBal𝒯 Tnn).2, ← hM1_def]
  have hq_low : ∀ x : S, δ ≤ probMass q x := fun x ↦ by
    dsimp only [q]; rw [hM1_def, probMass_convexCombProb, hδ_def]
    linarith [mul_le_mul_of_nonneg_left (hδGπ_le_π.trans (hδ₀π_le x)) hκ₁_pos.le,
      mul_nonneg (sub_nonneg.mpr hκ₁_le1) (probMass_nonneg (M0 Tnn) x)]
  have h𝒯1_low : ∀ p ∈ posSupport A, δ ≤ probMass (𝒯1 Tnn) p := fun p hp ↦ by
    rw [h𝒯1_def, probMass_convexCombProb, hδ_def]
    linarith [mul_le_mul_of_nonneg_left (hηstar_low p hp) hκ₁_pos.le,
      mul_nonneg (sub_nonneg.mpr hκ₁_le1) (probMass_nonneg (𝒯0 Tnn) p)]
  have ⟨hQIrr, hQzero⟩ := isIrreducible_disintegrateMatrix hA hIrr
    (fun p hp ↦ hδ_pos.trans_le (h𝒯1_low p hp))
    (fun p hp ↦ by rw [h𝒯1_def, probMass_convexCombProb, hηstar_supp p hp, hSupp𝒯 Tnn p hp]; ring)
    (h𝒯1_fst.symm ▸ fun x ↦ hδ_pos.trans_le (hq_low x))
  have hQstat : IsStationaryMeasure Q (probMass q) :=
    h𝒯1_fst ▸ isStationaryMeasure_disintegrateMatrix (h𝒯1_fst.trans h𝒯1_snd.symm)
  have hQlow : ∀ x y : S, (x, y) ∈ posSupport A → δ ≤ Q x y := fun x y hxy ↦ by
    have hfx : 0 < probMass (fstProb (𝒯1 Tnn)) x := h𝒯1_fst ▸ hδ_pos.trans_le (hq_low x)
    dsimp only [Q]; rw [disintegrateMatrix_apply, probMass_disintegrateRow_of_pos hfx]
    exact (le_div_iff₀ hfx).mpr
      ((mul_le_of_le_one_right hδ_pos.le (probMass_le_one _ _)).trans (h𝒯1_low (x, y) hxy))
  exact ⟨δ₀_A, T, δ, δ₀_M1, q, Q, η1Hat, M1Hat,
    hδ₀A_pos, hG_low, hT_ge1, hδ_pos, hδ_le, hδA_le, hδM_pos, hδM_le,
    (mul_le_mul_of_nonneg_left (hKT_def ▸ le_max_left _ _) (Real.exp_pos _).le).trans hT_bound,
    (mul_le_mul_of_nonneg_left (hKT_def ▸ le_max_right _ _) (Real.exp_pos _).le).trans hT_bound,
    hη1Hat_m, hM1Hat_cont, fun _ ↦ hη1_bal _,
    fun s p hp ↦ by
      dsimp only [η1Hat]; rw [hη1_def, probMass_convexCombProb, hδ_def]
      linarith [mul_le_mul_of_nonneg_left (hηstar_low p hp) hκ₁_pos.le,
        mul_nonneg (sub_nonneg.mpr hκ₁_le1) (probMass_nonneg (η0 ↑(T - s).toNNReal) p)],
    fun _ p hp ↦ hη1_supp _ p hp,
    fun s x ↦ by
      dsimp only [M1Hat]; rw [hM1_def, probMass_convexCombProb, hδ_def]
      linarith [mul_le_mul_of_nonneg_left (hδGπ_le_π.trans (hδ₀π_le x)) hκ₁_pos.le,
        mul_nonneg (sub_nonneg.mpr hκ₁_le1) (probMass_nonneg (M0 (T - s).toNNReal) x)],
    congrArg M1 (Subtype.ext (by simp [Tnn, hT_pos.le])), hM1Hat_eq, hM1Hat_lip,
    fun s ↦ by have h := hkl1_bd (Real.toNNReal (T - s)); rw [Real.toNNReal_coe] at h; exact h,
    hcost_rev, isStochasticMatrix_disintegrateMatrix _, hQIrr, hQzero, hQlow, hQstat,
    fun μ hμ ↦ eq_of_isStationaryMeasure_of_isIrreducible hQIrr
      (fun x ↦ hδ_pos.trans_le (hq_low x)) hQstat hμ⟩
end PreliminaryAndStepOne
end Papers.arxiv_2304_01384
