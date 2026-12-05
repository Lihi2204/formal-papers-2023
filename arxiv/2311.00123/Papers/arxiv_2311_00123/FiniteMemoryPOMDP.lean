module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ali Devran Kara and Serdar Yuksel, "Q-Learning for Stochastic Control under General Information
Structures and Non-Markovian Environments", arXiv:2311.00123 (2023),
https://arxiv.org/abs/2311.00123v2. Original paper copyright (c) 2023 Ali Devran Kara and Serdar
Yuksel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2311_00123.QLearningConvergence

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Integral
import Papers.arxiv_2311_00123.FilterContraction

/-!
# Finite-Window Memory POMDP Model, Approximate MDP, and Ergodic Convergence

This module formalizes the finite-window memory POMDP model from Section 3.3 of Kara and Yüksel
(`arXiv:2311.00123`): sliding observation-action windows, multi-step Bayesian window filters,
one-step prediction and Bayesian belief updates, the approximate finite-window MDP induced by a
reference prior `πstar`, initial window distributions, and almost-sure convergence of Q-learning
under finite-window ergodicity.

## Main declarations

* `Papers.arxiv_2311_00123.FiniteWindow`, `Papers.arxiv_2311_00123.BeliefWindowPolicy`,
  `Papers.arxiv_2311_00123.prefixWindow`, `Papers.arxiv_2311_00123.snocWindow`,
  `Papers.arxiv_2311_00123.windowShift`, `Papers.arxiv_2311_00123.windowShift_injective`,
  `Papers.arxiv_2311_00123.finiteWindowSuccEquiv`: finite-window history space and operations.
* `Papers.arxiv_2311_00123.normalizeOrFallback`,
  `Papers.arxiv_2311_00123.pomdpPredMeasure`, `Papers.arxiv_2311_00123.pomdpObsProb`,
  `Papers.arxiv_2311_00123.pomdpUnnormBayes`, `Papers.arxiv_2311_00123.pomdpBayesUpdate`:
  one-step POMDP prediction, observation likelihood, and Bayesian belief update.
* `Papers.arxiv_2311_00123.unnormWindowFilter`, `Papers.arxiv_2311_00123.windowLikelihood`,
  `Papers.arxiv_2311_00123.windowLikelihood_pos`, `Papers.arxiv_2311_00123.windowPosterior`,
  `Papers.arxiv_2311_00123.filterMismatch`, `Papers.arxiv_2311_00123.initWindowLaw`:
  multi-step window filter, positive observation-channel likelihood guarantee, filter discrepancy,
  and initial window distribution.
* `Papers.arxiv_2311_00123.approxWindowCost`, `Papers.arxiv_2311_00123.approxWindowKernel`,
  `Papers.arxiv_2311_00123.approxWindowBellmanOp`, `Papers.arxiv_2311_00123.approxWindowQStar`,
  `Papers.arxiv_2311_00123.approxWindowVStar`,
  `Papers.arxiv_2311_00123.approxWindowGreedyPolicy`: approximate finite-window MDP.
* `Papers.arxiv_2311_00123.IsFiniteMemoryPOMDPErgodic`,
  `Papers.arxiv_2311_00123.tendsto_qLearningIter_finiteMemory_ae`: finite-window ergodicity
  assumption and almost-sure Q-learning convergence.

## Source correspondence

* `NonMarkov_arxiv2.tex` (`arXiv:2311.00123`, Section 3.3,
  lines 668–719): `\label{POMDP_unif_erg}` (`IsFiniteMemoryPOMDPErgodic`) and
  `\label{finMemCor}` (`tendsto_qLearningIter_finiteMemory_ae`), together with the finite-window
  filter and approximate MDP constructions supporting `\label{thmFiniteMemory}`.

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2311_00123

@[expose] public section

/-- The finite-window memory space of length `N`, consisting of `N + 1` observations
`(Y_{t-N}, ..., Y_t)` and `N` actions `(U_{t-N}, ..., U_{t-1})`. -/
abbrev FiniteWindow (Y U : Type*) (N : ℕ) : Type _ := (Fin (N + 1) → Y) × (Fin N → U)

/-- A time-indexed belief-window policy choosing an action from the current belief and window. -/
abbrev BeliefWindowPolicy (X Y U : Type*) [MeasurableSpace X] (N : ℕ) : Type _ :=
  ℕ → ProbabilityMeasure X × FiniteWindow Y U N → U

section WindowOps

variable {Y U : Type*}

/-- Drop the newest observation and newest action from a window of length `N + 1`. -/
def prefixWindow {N : ℕ} (w : FiniteWindow Y U (N + 1)) : FiniteWindow Y U N :=
  (Fin.init w.1, Fin.init w.2)

/-- Definitional unfolding of `prefixWindow`. -/
lemma prefixWindow_def {N : ℕ} (w : FiniteWindow Y U (N + 1)) :
    prefixWindow w = (Fin.init w.1, Fin.init w.2) := rfl

@[simp, grind =]
lemma prefixWindow_fst {N : ℕ} (w : FiniteWindow Y U (N + 1)) (i : Fin (N + 1)) :
    (prefixWindow w).1 i = w.1 i.castSucc := rfl

@[simp, grind =]
lemma prefixWindow_snd {N : ℕ} (w : FiniteWindow Y U (N + 1)) (i : Fin N) :
    (prefixWindow w).2 i = w.2 i.castSucc := rfl

/-- Append a new action `u` and observation `y` to a window of length `N`. -/
def snocWindow {N : ℕ} (w : FiniteWindow Y U N) (u : U) (y : Y) : FiniteWindow Y U (N + 1) :=
  (Fin.snoc w.1 y, Fin.snoc w.2 u)

@[simp, grind =]
lemma prefixWindow_snocWindow {N : ℕ} (w : FiniteWindow Y U N) (u : U) (y : Y) :
    prefixWindow (snocWindow w u y) = w := by ext i <;> simp [prefixWindow, snocWindow]

@[simp, grind =]
lemma snocWindow_fst_last {N : ℕ} (w : FiniteWindow Y U N) (u : U) (y : Y) :
    (snocWindow w u y).1 (Fin.last (N + 1)) = y := by simp [snocWindow]

@[simp, grind =]
lemma snocWindow_snd_last {N : ℕ} (w : FiniteWindow Y U N) (u : U) (y : Y) :
    (snocWindow w u y).2 (Fin.last N) = u := by simp [snocWindow]

/-- Sliding-window shift: drop the oldest observation and append `y` at the end; when `N > 0`,
also drop the oldest action and append `u` at the end. -/
def windowShift {N : ℕ} (w : FiniteWindow Y U N) (u : U) (y : Y) : FiniteWindow Y U N :=
  (Fin.snoc (Fin.tail w.1) y,
    match N, w.2 with | 0, _ => Fin.elim0 | _ + 1, us => Fin.snoc (Fin.tail us) u)

/-- Definitional unfolding of `windowShift`. -/
lemma windowShift_def {N : ℕ} (w : FiniteWindow Y U N) (u : U) (y : Y) :
    windowShift w u y = (Fin.snoc (Fin.tail w.1) y,
      match N, w.2 with | 0, _ => Fin.elim0 | _ + 1, us => Fin.snoc (Fin.tail us) u) := rfl

@[simp, grind =]
lemma windowShift_fst_last {N : ℕ} (w : FiniteWindow Y U N) (u : U) (y : Y) :
    (windowShift w u y).1 (Fin.last N) = y := by simp [windowShift]

@[simp, grind =]
lemma windowShift_fst_castSucc {N : ℕ} (w : FiniteWindow Y U N) (u : U) (y : Y) (i : Fin N) :
    (windowShift w u y).1 i.castSucc = w.1 i.succ := by
  simp [windowShift, Fin.snoc_castSucc, Fin.tail]

@[simp, grind =]
lemma windowShift_snd_last {N : ℕ} (w : FiniteWindow Y U (N + 1)) (u : U) (y : Y) :
    (windowShift w u y).2 (Fin.last N) = u := by simp [windowShift]

@[simp, grind =]
lemma windowShift_snd_castSucc {N : ℕ} (w : FiniteWindow Y U (N + 1)) (u : U) (y : Y)
    (i : Fin N) : (windowShift w u y).2 i.castSucc = w.2 i.succ := by
  simp [windowShift, Fin.snoc_castSucc, Fin.tail]

/-- For fixed `w` and `u`, `y ↦ windowShift w u y` is injective. -/
theorem windowShift_injective {N : ℕ} (w : FiniteWindow Y U N) (u : U) :
    Function.Injective (fun y ↦ windowShift w u y) := fun _ _ h ↦ by
  simpa using congrArg (fun p : FiniteWindow Y U N ↦ p.1 (Fin.last N)) h

/-- Equivalence between `FiniteWindow Y U (N + 1)` and `FiniteWindow Y U N × (U × Y)`. -/
def finiteWindowSuccEquiv (Y U : Type*) (N : ℕ) :
    FiniteWindow Y U (N + 1) ≃ FiniteWindow Y U N × (U × Y) where
  toFun w := (prefixWindow w, w.2 (Fin.last N), w.1 (Fin.last (N + 1)))
  invFun p := snocWindow p.1 p.2.1 p.2.2
  left_inv w := by
    ext i
    · exact Fin.lastCases (by simp [snocWindow]) (fun _ ↦ by simp [snocWindow, prefixWindow]) i
    · exact Fin.lastCases (by simp [snocWindow]) (fun _ ↦ by simp [snocWindow, prefixWindow]) i
  right_inv := fun ⟨_, _, _⟩ ↦ by simp [prefixWindow_snocWindow]

end WindowOps

section TVHelpers

variable {X : Type*} [MeasurableSpace X]

private lemma abs_integral_le_mul_real_univ {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    {M : ℝ} (hb : ∀ x, |f x| ≤ M) : |∫ x, f x ∂μ| ≤ M * μ.real Set.univ := by
  simpa [Real.norm_eq_abs, mul_comm] using
    norm_integral_le_of_norm_le_const (C := M) (μ := μ) (f := f)
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hb x)

private lemma kernel_comp_real_eq_integral {Z : Type*} [MeasurableSpace Z]
    (κ : Kernel X Z) [IsMarkovKernel κ] (ρ : Measure X)
    {t : Set Z} (ht : MeasurableSet t) : (κ ∘ₘ ρ).real t = ∫ x, (κ x).real t ∂ρ := by
  rw [Measure.real, Measure.bind_apply ht κ.aemeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((κ.measurable_coe ht).ennreal_toReal.aestronglyMeasurable)]
  congr 1; refine lintegral_congr fun x ↦ ?_
  have hle : κ x t ≤ 1 := (measure_mono (Set.subset_univ _)).trans measure_univ.le
  rw [Measure.real, ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top))]

private lemma tvDist_prob_le_two (μ ν : ProbabilityMeasure X) :
    MeasureTheory.tvDist (μ : Measure X) (ν : Measure X) ≤ 2 :=
  MeasureTheory.tvDist_le_add.trans (by simp; norm_num)

/-- Data-processing contraction for finite-alphabet observation kernels. -/
theorem sum_abs_kernel_comp_sub_le_tvDist {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] (κ : Kernel X Y) [IsMarkovKernel κ]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∑ y : Y, |(κ ∘ₘ μ).real {y} - (κ ∘ₘ ν).real {y}| ≤ MeasureTheory.tvDist μ ν := by
  classical
  let sg : Y → ℝ := fun y ↦ if (κ ∘ₘ ν).real {y} ≤ (κ ∘ₘ μ).real {y} then 1 else -1
  let g : X → ℝ := fun x ↦ ∑ y : Y, sg y * (κ x).real {y}
  have hg_meas : Measurable g := Finset.measurable_sum Finset.univ fun y _ ↦
    measurable_const.mul ((κ.measurable_coe (MeasurableSet.singleton y)).ennreal_toReal)
  have hg_bound : ∀ x, |g x| ≤ 1 := fun x ↦ by
    calc |g x| ≤ ∑ y : Y, (κ x).real {y} := (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun y _ ↦ by
            rw [abs_mul, abs_of_nonneg measureReal_nonneg]; dsimp only [sg]; split_ifs <;> simp)
      _ = (κ x).real Set.univ := by
          rw [← measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
            (fun _ _ ↦ MeasurableSet.singleton _)]; congr 1; ext y; simp
      _ = 1 := by simp
  have hsum_eq : ∑ y : Y, |(κ ∘ₘ μ).real {y} - (κ ∘ₘ ν).real {y}| =
      ∫ x, g x ∂μ - ∫ x, g x ∂ν := by
    have hρ : ∀ (ρ : Measure X) [IsFiniteMeasure ρ],
        ∫ x, g x ∂ρ = ∑ y : Y, sg y * (κ ∘ₘ ρ).real {y} := fun ρ _ ↦ by
      rw [integral_finsetSum _ (fun y _ ↦
        (Kernel.IsMarkovKernel.integrable ρ κ (MeasurableSet.singleton y)).const_mul _)]
      exact Finset.sum_congr rfl fun y _ ↦ by
        rw [integral_const_mul, kernel_comp_real_eq_integral κ ρ (MeasurableSet.singleton y)]
    rw [hρ μ, hρ ν, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [← mul_sub]; dsimp only [sg]
    by_cases hy : (κ ∘ₘ ν).real {y} ≤ (κ ∘ₘ μ).real {y}
    · rw [ite_eq_left hy, one_mul, abs_of_nonneg (sub_nonneg.mpr hy)]
    · rw [ite_eq_right hy, abs_of_neg (sub_neg.mpr (not_le.mp hy))]; ring
  rw [hsum_eq]; simpa using (le_abs_self _).trans
    (abs_integral_sub_integral_le_mul_tvDist
      hg_meas.aestronglyMeasurable hg_meas.aestronglyMeasurable hg_bound)

/-- Total variation contraction under composition with a Markov transition kernel. -/
theorem tvDist_kernel_comp_le {Z : Type*} [MeasurableSpace Z] (κ : Kernel X Z) [IsMarkovKernel κ]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    MeasureTheory.tvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ MeasureTheory.tvDist μ ν := by
  obtain ⟨s, hHahn⟩ := MeasureTheory.exists_isHahnDecomposition (κ ∘ₘ μ) (κ ∘ₘ ν)
  have hs : MeasurableSet s := hHahn.measurableSet
  let f : X → ℝ := fun x ↦ (κ x).real sᶜ - (κ x).real s
  have hf_meas : Measurable f :=
    ((κ.measurable_coe hs.compl).ennreal_toReal).sub ((κ.measurable_coe hs).ennreal_toReal)
  have hf_bound : ∀ x, |f x| ≤ 1 := fun x ↦ by
    have hsum : (κ x).real s + (κ x).real sᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl (μ := κ x) hs
    have h0 : 0 ≤ (κ x).real s := measureReal_nonneg
    have h1 : 0 ≤ (κ x).real sᶜ := measureReal_nonneg
    rw [abs_le]; constructor <;> linarith
  have hρ : ∀ (ρ : Measure X) [IsFiniteMeasure ρ],
      ∫ x, f x ∂ρ = (κ ∘ₘ ρ).real sᶜ - (κ ∘ₘ ρ).real s := fun ρ _ ↦ by
    rw [integral_sub (Kernel.IsMarkovKernel.integrable ρ κ hs.compl)
      (Kernel.IsMarkovKernel.integrable ρ κ hs),
      kernel_comp_real_eq_integral κ ρ hs.compl, kernel_comp_real_eq_integral κ ρ hs]
  have htv : MeasureTheory.tvDist (κ ∘ₘ μ) (κ ∘ₘ ν) = ∫ x, f x ∂μ - ∫ x, f x ∂ν := by
    rw [hHahn.tvDist_eq, hρ μ, hρ ν]; ring
  rw [htv]; simpa using (le_abs_self _).trans
    (abs_integral_sub_integral_le_mul_tvDist
      hf_meas.aestronglyMeasurable hf_meas.aestronglyMeasurable hf_bound)

end TVHelpers

section POMDPBase

variable {X : Type*} [MeasurableSpace X]

/-- Normalize a finite measure `μ` to a probability measure when `μ Set.univ ≠ 0`;
otherwise fall back to `fallback`. -/
noncomputable def normalizeOrFallback (μ : Measure X) [IsFiniteMeasure μ]
    (fallback : ProbabilityMeasure X) : ProbabilityMeasure X := by
  classical
  exact if h0 : μ Set.univ = 0 then fallback else
    ⟨(μ Set.univ)⁻¹ • μ, ⟨by simp [ENNReal.inv_mul_cancel h0 (measure_ne_top μ Set.univ)]⟩⟩

/-- When `μ Set.univ ≠ 0`, `normalizeOrFallback μ fallback` equals `(μ Set.univ)⁻¹ • μ`. -/
lemma normalizeOrFallback_of_ne_zero {μ : Measure X} [IsFiniteMeasure μ]
    (fallback : ProbabilityMeasure X) (h0 : μ Set.univ ≠ 0) :
    ((normalizeOrFallback μ fallback : ProbabilityMeasure X) : Measure X) = (μ Set.univ)⁻¹ • μ := by
  classical
  simp [normalizeOrFallback, h0]

/-- When `μ Set.univ = 0`, `normalizeOrFallback μ fallback` equals `fallback`. -/
@[simp]
lemma normalizeOrFallback_of_zero {μ : Measure X} [IsFiniteMeasure μ]
    (fallback : ProbabilityMeasure X) (h0 : μ Set.univ = 0) :
    normalizeOrFallback μ fallback = fallback := by
  classical
  simp [normalizeOrFallback, h0]

/-- One-step predicted hidden-state measure `(T u) ∘ₘ z` given belief `z` and action `u`. -/
noncomputable def pomdpPredMeasure {U : Type*} (T : U → Kernel X X)
    (z : ProbabilityMeasure X) (u : U) : Measure X := T u ∘ₘ (z : Measure X)

/-- Definitional unfolding of `pomdpPredMeasure`. -/
lemma pomdpPredMeasure_def {U : Type*} (T : U → Kernel X X) (z : ProbabilityMeasure X) (u : U) :
    pomdpPredMeasure T z u = T u ∘ₘ (z : Measure X) := rfl

instance instIsProbabilityMeasure_pomdpPredMeasure {U : Type*} (T : U → Kernel X X)
    [∀ u, IsMarkovKernel (T u)] (z : ProbabilityMeasure X) (u : U) :
    IsProbabilityMeasure (pomdpPredMeasure T z u) := by rw [pomdpPredMeasure_def]; infer_instance

/-- One-step observation probability `P(Y_{t+1} = y | z, u) = (O ∘ₘ (T u ∘ₘ z)).real {y}`. -/
noncomputable def pomdpObsProb {Y U : Type*} [MeasurableSpace Y]
    (T : U → Kernel X X) (O : Kernel X Y) (z : ProbabilityMeasure X) (u : U) (y : Y) : ℝ :=
  (O ∘ₘ pomdpPredMeasure T z u).real {y}

/-- Definitional unfolding of `pomdpObsProb`. -/
lemma pomdpObsProb_def {Y U : Type*} [MeasurableSpace Y] (T : U → Kernel X X) (O : Kernel X Y)
    (z : ProbabilityMeasure X) (u : U) (y : Y) :
    pomdpObsProb T O z u y = (O ∘ₘ pomdpPredMeasure T z u).real {y} := rfl

lemma pomdpObsProb_nonneg {Y U : Type*} [MeasurableSpace Y] (T : U → Kernel X X) (O : Kernel X Y)
    (z : ProbabilityMeasure X) (u : U) (y : Y) : 0 ≤ pomdpObsProb T O z u y := measureReal_nonneg

/-- Unnormalized one-step Bayesian posterior `(pomdpPredMeasure T z u).withDensity (O · {y})`. -/
noncomputable def pomdpUnnormBayes {Y U : Type*} [MeasurableSpace Y] (T : U → Kernel X X)
    (O : Kernel X Y) (z : ProbabilityMeasure X) (u : U) (y : Y) : Measure X :=
  (pomdpPredMeasure T z u).withDensity (fun x' ↦ O x' {y})

/-- Definitional unfolding of `pomdpUnnormBayes`. -/
lemma pomdpUnnormBayes_def {Y U : Type*} [MeasurableSpace Y] (T : U → Kernel X X)
    (O : Kernel X Y) (z : ProbabilityMeasure X) (u : U) (y : Y) :
    pomdpUnnormBayes T O z u y = (pomdpPredMeasure T z u).withDensity (fun x' ↦ O x' {y}) := rfl

/-- Unnormalized multi-step Bayesian filter on finite windows of length `N`. -/
noncomputable def unnormWindowFilter {Y U : Type*} [MeasurableSpace Y] (T : U → Kernel X X)
    (O : Kernel X Y) (μ : ProbabilityMeasure X) : (N : ℕ) → FiniteWindow Y U N → Measure X
  | 0, w => (μ : Measure X).withDensity (fun x ↦ O x {w.1 0})
  | N + 1, w => (T (w.2 (Fin.last N)) ∘ₘ unnormWindowFilter T O μ N (prefixWindow w)).withDensity
      (fun x ↦ O x {w.1 (Fin.last (N + 1))})

/-- Observation-window likelihood `unnormWindowFilter T O μ N w Set.univ`. -/
noncomputable def windowLikelihood {Y U : Type*} [MeasurableSpace Y] (T : U → Kernel X X)
    (O : Kernel X Y) (μ : ProbabilityMeasure X) (N : ℕ) (w : FiniteWindow Y U N) : ℝ≥0∞ :=
  unnormWindowFilter T O μ N w Set.univ

lemma windowLikelihood_def {Y U : Type*} [MeasurableSpace Y] (T : U → Kernel X X) (O : Kernel X Y)
    (μ : ProbabilityMeasure X) (N : ℕ) (w : FiniteWindow Y U N) :
    windowLikelihood T O μ N w = unnormWindowFilter T O μ N w Set.univ := rfl

private lemma withDensity_obs_univ_le {Y : Type*} [MeasurableSpace Y] (O : Kernel X Y)
    [IsMarkovKernel O] (ρ : Measure X) (y : Y) :
    (ρ.withDensity (fun x ↦ O x {y})) Set.univ ≤ ρ Set.univ := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (lintegral_mono fun _ ↦ (measure_mono (Set.subset_univ _)).trans measure_univ.le).trans_eq
    (by simp)

/-- Total mass of `unnormWindowFilter` is at most `1` for every window `w`. -/
theorem windowLikelihood_le_one {Y U : Type*} [MeasurableSpace Y] (T : U → Kernel X X)
    [∀ u, IsMarkovKernel (T u)] (O : Kernel X Y) [IsMarkovKernel O] (μ : ProbabilityMeasure X) :
    ∀ (N : ℕ) (w : FiniteWindow Y U N), windowLikelihood T O μ N w ≤ 1
  | 0, w => by simpa [windowLikelihood_def, unnormWindowFilter] using
      withDensity_obs_univ_le O (μ : Measure X) (w.1 0)
  | N + 1, w => by
      have ih := windowLikelihood_le_one T O μ N (prefixWindow w)
      rw [windowLikelihood_def, unnormWindowFilter]
      refine (withDensity_obs_univ_le O _ _).trans ?_
      rw [Measure.bind_apply MeasurableSet.univ (T (w.2 (Fin.last N))).aemeasurable]
      simpa [windowLikelihood_def] using ih

instance instIsFiniteMeasure_unnormWindowFilter {Y U : Type*} [MeasurableSpace Y]
    (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)] (O : Kernel X Y) [IsMarkovKernel O]
    (μ : ProbabilityMeasure X) (N : ℕ) (w : FiniteWindow Y U N) :
    IsFiniteMeasure (unnormWindowFilter T O μ N w) :=
  ⟨lt_of_le_of_lt (windowLikelihood_le_one T O μ N w) ENNReal.one_lt_top⟩

/-- Normalized finite-window Bayesian posterior `P^μ(X_t ∈ · | w)` on `X`. -/
noncomputable def windowPosterior {Y U : Type*} [MeasurableSpace Y] (T : U → Kernel X X)
    [∀ u, IsMarkovKernel (T u)] (O : Kernel X Y) [IsMarkovKernel O] (μ : ProbabilityMeasure X)
    (N : ℕ) (w : FiniteWindow Y U N) : ProbabilityMeasure X :=
  normalizeOrFallback (unnormWindowFilter T O μ N w) μ

lemma windowPosterior_def {Y U : Type*} [MeasurableSpace Y] (T : U → Kernel X X)
    [∀ u, IsMarkovKernel (T u)] (O : Kernel X Y) [IsMarkovKernel O] (μ : ProbabilityMeasure X)
    (N : ℕ) (w : FiniteWindow Y U N) :
    windowPosterior T O μ N w = normalizeOrFallback (unnormWindowFilter T O μ N w) μ := rfl

/-- When a window has positive likelihood, `windowPosterior` equals the exact normalized
unnormalized filter measure. -/
theorem windowPosterior_toMeasure_of_ne_zero {Y U : Type*} [MeasurableSpace Y]
    (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)] (O : Kernel X Y) [IsMarkovKernel O]
    (μ : ProbabilityMeasure X) (N : ℕ) (w : FiniteWindow Y U N)
    (h0 : windowLikelihood T O μ N w ≠ 0) :
    (windowPosterior T O μ N w : Measure X) =
      (windowLikelihood T O μ N w)⁻¹ • unnormWindowFilter T O μ N w :=
  normalizeOrFallback_of_ne_zero μ h0

/-- Approximate one-stage cost on the finite-window space induced by reference measure `πstar`. -/
noncomputable def approxWindowCost {Y U : Type*} [MeasurableSpace Y] (T : U → Kernel X X)
    [∀ u, IsMarkovKernel (T u)] (O : Kernel X Y) [IsMarkovKernel O] (c : X → U → ℝ)
    (πstar : ProbabilityMeasure X) (N : ℕ) (w : FiniteWindow Y U N) (u : U) : ℝ :=
  ∫ x, c x u ∂(windowPosterior T O πstar N w : Measure X)

lemma approxWindowCost_def {Y U : Type*} [MeasurableSpace Y] (T : U → Kernel X X)
    [∀ u, IsMarkovKernel (T u)] (O : Kernel X Y) [IsMarkovKernel O] (c : X → U → ℝ)
    (πstar : ProbabilityMeasure X) (N : ℕ) (w : FiniteWindow Y U N) (u : U) :
    approxWindowCost T O c πstar N w u =
      ∫ x, c x u ∂(windowPosterior T O πstar N w : Measure X) := rfl

lemma abs_approxWindowCost_le {Y U : Type*} [MeasurableSpace Y] (T : U → Kernel X X)
    [∀ u, IsMarkovKernel (T u)] (O : Kernel X Y) [IsMarkovKernel O] {c : X → U → ℝ} {M_c : ℝ}
    (hc_bound : ∀ x u, |c x u| ≤ M_c) (πstar : ProbabilityMeasure X) (N : ℕ)
    (w : FiniteWindow Y U N) (u : U) : |approxWindowCost T O c πstar N w u| ≤ M_c := by
  simpa [approxWindowCost_def] using
    abs_integral_le_mul_real_univ (μ := (windowPosterior T O πstar N w : Measure X))
      (f := fun x ↦ c x u) (fun x ↦ hc_bound x u)

/-- Total-variation discrepancy between the true filter belief `p.1` and the finite-window
posterior `windowPosterior T O πstar N p.2` initialized from `πstar`. -/
noncomputable def filterMismatch {Y U : Type*} [MeasurableSpace Y] (T : U → Kernel X X)
    [∀ u, IsMarkovKernel (T u)] (O : Kernel X Y) [IsMarkovKernel O]
    (πstar : ProbabilityMeasure X) (N : ℕ) (p : ProbabilityMeasure X × FiniteWindow Y U N) : ℝ :=
  MeasureTheory.tvDist (p.1 : Measure X) (windowPosterior T O πstar N p.2 : Measure X)

lemma filterMismatch_def {Y U : Type*} [MeasurableSpace Y] (T : U → Kernel X X)
    [∀ u, IsMarkovKernel (T u)] (O : Kernel X Y) [IsMarkovKernel O]
    (πstar : ProbabilityMeasure X) (N : ℕ) (p : ProbabilityMeasure X × FiniteWindow Y U N) :
    filterMismatch T O πstar N p =
      MeasureTheory.tvDist (p.1 : Measure X) (windowPosterior T O πstar N p.2 : Measure X) := rfl

lemma filterMismatch_nonneg {Y U : Type*} [MeasurableSpace Y] (T : U → Kernel X X)
    [∀ u, IsMarkovKernel (T u)] (O : Kernel X Y) [IsMarkovKernel O] (πstar : ProbabilityMeasure X)
    (N : ℕ) (p : ProbabilityMeasure X × FiniteWindow Y U N) :
    0 ≤ filterMismatch T O πstar N p := MeasureTheory.tvDist_nonneg

lemma filterMismatch_le_two {Y U : Type*} [MeasurableSpace Y] (T : U → Kernel X X)
    [∀ u, IsMarkovKernel (T u)] (O : Kernel X Y) [IsMarkovKernel O] (πstar : ProbabilityMeasure X)
    (N : ℕ) (p : ProbabilityMeasure X × FiniteWindow Y U N) :
    filterMismatch T O πstar N p ≤ 2 := tvDist_prob_le_two p.1 (windowPosterior T O πstar N p.2)

/-- Recursive action-weight of a finite window `w` under a memoryless exploration policy. -/
noncomputable def windowActionWeight {Y U : Type*} (γExp : PMF U) :
    (N : ℕ) → FiniteWindow Y U N → ℝ≥0∞
  | 0, _ => 1
  | N + 1, w => windowActionWeight γExp N (prefixWindow w) * γExp (w.2 (Fin.last N))

end POMDPBase

section POMDPDiscreteObs

variable {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]

lemma pomdpUnnormBayes_univ (T : U → Kernel X X) (O : Kernel X Y) (z : ProbabilityMeasure X)
    (u : U) (y : Y) : pomdpUnnormBayes T O z u y Set.univ = (O ∘ₘ pomdpPredMeasure T z u) {y} := by
  rw [pomdpUnnormBayes, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.bind_apply (MeasurableSet.singleton y) O.aemeasurable]

instance instIsFiniteMeasure_pomdpUnnormBayes (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) [IsMarkovKernel O] (z : ProbabilityMeasure X) (u : U) (y : Y) :
    IsFiniteMeasure (pomdpUnnormBayes T O z u y) := by
  refine ⟨?_⟩; rw [pomdpUnnormBayes_univ]
  have : IsProbabilityMeasure (O ∘ₘ pomdpPredMeasure T z u) := by
    rw [pomdpPredMeasure_def]; infer_instance
  exact measure_lt_top _ _

/-- Normalized one-step Bayesian belief update `F(z, u, y) : ProbabilityMeasure X`. -/
noncomputable def pomdpBayesUpdate (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) [IsMarkovKernel O] (z : ProbabilityMeasure X) (u : U) (y : Y) :
    ProbabilityMeasure X :=
  normalizeOrFallback (pomdpUnnormBayes T O z u y) ⟨pomdpPredMeasure T z u, inferInstance⟩

/-- Definitional unfolding of `pomdpBayesUpdate`. -/
lemma pomdpBayesUpdate_def (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) [IsMarkovKernel O] (z : ProbabilityMeasure X) (u : U) (y : Y) :
    pomdpBayesUpdate T O z u y =
      normalizeOrFallback (pomdpUnnormBayes T O z u y) ⟨pomdpPredMeasure T z u, inferInstance⟩ :=
  rfl

private lemma withDensity_obs_univ_pos (O : Kernel X Y) (hO_pos : ∀ x y, 0 < O x {y})
    {ρ : Measure X} (hρ : 0 < ρ Set.univ) (y : Y) :
    0 < (ρ.withDensity (fun x ↦ O x {y})) Set.univ := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, pos_iff_ne_zero]; intro hzero
  have hae : (fun x ↦ O x {y}) =ᵐ[ρ] 0 :=
    (lintegral_eq_zero_iff (O.measurable_coe (MeasurableSet.singleton _))).mp hzero
  have hzero_set : ρ {x | O x {y} ≠ 0} = 0 := hae
  exact hρ.ne' (le_antisymm
    ((measure_mono (fun x _ ↦ (hO_pos x y).ne')).trans hzero_set.le) (by simp))

/-- If every observation has strictly positive conditional probability from every hidden state,
then every finite observation-action window has strictly positive likelihood. -/
theorem windowLikelihood_pos (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
    (O : Kernel X Y) (hO_pos : ∀ x y, 0 < O x {y}) (μ : ProbabilityMeasure X) :
    ∀ (N : ℕ) (w : FiniteWindow Y U N), 0 < windowLikelihood T O μ N w
  | 0, w => withDensity_obs_univ_pos O hO_pos (by simp) (w.1 0)
  | N + 1, w => by
      have ih := windowLikelihood_pos T O hO_pos μ N (prefixWindow w)
      have hρ : 0 < (T (w.2 (Fin.last N)) ∘ₘ
          unnormWindowFilter T O μ N (prefixWindow w)) Set.univ := by
        rw [Measure.bind_apply MeasurableSet.univ (T (w.2 (Fin.last N))).aemeasurable]
        simpa [windowLikelihood_def] using ih
      exact withDensity_obs_univ_pos O hO_pos hρ (w.1 (Fin.last (N + 1)))

end POMDPDiscreteObs

section POMDPFintypeObs

variable {X Y U : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
  [DiscreteMeasurableSpace Y]
variable (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)] (O : Kernel X Y) [IsMarkovKernel O]

@[simp]
lemma sum_pomdpObsProb (z : ProbabilityMeasure X) (u : U) :
    ∑ y : Y, pomdpObsProb T O z u y = 1 := by
  have : IsProbabilityMeasure (O ∘ₘ pomdpPredMeasure T z u) := by
    rw [pomdpPredMeasure_def]; infer_instance
  rw [show (∑ y : Y, pomdpObsProb T O z u y) =
      (O ∘ₘ pomdpPredMeasure T z u).real (⋃ y ∈ (Finset.univ : Finset Y), ({y} : Set Y)) by
    rw [measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ MeasurableSet.singleton _)]; rfl]
  have huniv : (⋃ y ∈ (Finset.univ : Finset Y), ({y} : Set Y)) = Set.univ := by ext y; simp
  rw [huniv]; simp

/-- One-step observation distribution as a `PMF Y`. -/
noncomputable def pomdpObsPMF (z : ProbabilityMeasure X) (u : U) : PMF Y :=
  PMF.ofFintype (fun y ↦ (O ∘ₘ pomdpPredMeasure T z u) {y}) (by
    have : IsProbabilityMeasure (O ∘ₘ pomdpPredMeasure T z u) := by
      rw [pomdpPredMeasure_def]; infer_instance
    rw [← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ MeasurableSet.singleton _)]
    have huniv : (⋃ y ∈ (Finset.univ : Finset Y), ({y} : Set Y)) = Set.univ := by ext y; simp
    rw [huniv, measure_univ])

lemma toReal_pomdpObsPMF (z : ProbabilityMeasure X) (u : U) (y : Y) :
    (pomdpObsPMF T O z u y).toReal = pomdpObsProb T O z u y := rfl

/-- Total variation distance between observation distributions under two beliefs is bounded by
the total variation distance between the beliefs. -/
theorem sum_abs_pomdpObsProb_sub_le_tvDist (z₁ z₂ : ProbabilityMeasure X) (u : U) :
    ∑ y : Y, |pomdpObsProb T O z₁ u y - pomdpObsProb T O z₂ u y| ≤
      MeasureTheory.tvDist (z₁ : Measure X) (z₂ : Measure X) :=
  (sum_abs_kernel_comp_sub_le_tvDist O).trans (tvDist_kernel_comp_le (T u))

/-- Approximate transition kernel on `FiniteWindow Y U N` pushing forward `pomdpObsPMF`. -/
noncomputable def approxWindowKernel (πstar : ProbabilityMeasure X) (N : ℕ)
    (w : FiniteWindow Y U N) (u : U) : PMF (FiniteWindow Y U N) :=
  (pomdpObsPMF T O (windowPosterior T O πstar N w) u).map (windowShift w u)

/-- Evaluating `approxWindowKernel` at `windowShift w u y` recovers `pomdpObsPMF`. -/
@[simp, grind =]
theorem approxWindowKernel_windowShift (πstar : ProbabilityMeasure X) (N : ℕ)
    (w : FiniteWindow Y U N) (u : U) (y : Y) :
    approxWindowKernel T O πstar N w u (windowShift w u y) =
      pomdpObsPMF T O (windowPosterior T O πstar N w) u y := by
  rw [approxWindowKernel, PMF.map_apply]; refine (tsum_eq_single y ?_).trans (by simp)
  intro y' hy'
  have hne : windowShift w u y ≠ windowShift w u y' := fun h ↦
    hy' (windowShift_injective w u h).symm
  simp [hne]

/-- Expectation of any real-valued function under `approxWindowKernel` equals the sum over `Y`. -/
theorem sum_approxWindowKernel_mul [Fintype U] (πstar : ProbabilityMeasure X) (N : ℕ)
    (w : FiniteWindow Y U N) (u : U) (f : FiniteWindow Y U N → ℝ) :
    ∑ w' : FiniteWindow Y U N, (approxWindowKernel T O πstar N w u w').toReal * f w' =
      ∑ y : Y, pomdpObsProb T O (windowPosterior T O πstar N w) u y * f (windowShift w u y) := by
  classical
  have hsupp : ∀ w' : FiniteWindow Y U N,
      w' ∉ Finset.univ.image (windowShift w u) → approxWindowKernel T O πstar N w u w' = 0 := by
    intro w' hw'; rw [approxWindowKernel, PMF.map_apply, tsum_eq_zero_iff]; intro y
    have hne : w' ≠ windowShift w u y := fun h ↦
      hw' (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, h.symm⟩)
    simp [hne]
  calc ∑ w' : FiniteWindow Y U N, (approxWindowKernel T O πstar N w u w').toReal * f w'
      = ∑ w' ∈ Finset.univ.image (windowShift w u),
          (approxWindowKernel T O πstar N w u w').toReal * f w' :=
        (Finset.sum_subset (Finset.subset_univ _) fun w' _ hw' ↦ by simp [hsupp w' hw']).symm
    _ = ∑ y : Y, (approxWindowKernel T O πstar N w u (windowShift w u y)).toReal *
          f (windowShift w u y) := Finset.sum_image (fun _ _ _ _ h ↦ windowShift_injective w u h)
    _ = ∑ y : Y, pomdpObsProb T O (windowPosterior T O πstar N w) u y * f (windowShift w u y) :=
        Finset.sum_congr rfl fun y _ ↦ by rw [approxWindowKernel_windowShift, toReal_pomdpObsPMF]

end POMDPFintypeObs

section InitLaw

variable {X Y U : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
  [DiscreteMeasurableSpace Y]

private lemma sum_unnormWindowFilter_obs (O : Kernel X Y) [IsMarkovKernel O] (ρ : Measure X) :
    ∑ y : Y, (ρ.withDensity (fun x ↦ O x {y})) Set.univ = ρ Set.univ := by
  have hterm : ∀ y : Y, (ρ.withDensity (fun x ↦ O x {y})) Set.univ = ∫⁻ x, O x {y} ∂ρ :=
    fun y ↦ by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [hterm]
  rw [← lintegral_finsetSum _ (fun y _ ↦ O.measurable_coe (MeasurableSet.singleton y))]
  have hsum_one : ∀ x : X, ∑ y : Y, O x {y} = 1 := fun x ↦ by
    rw [← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ MeasurableSet.singleton _)]
    have huniv : (⋃ y ∈ (Finset.univ : Finset Y), ({y} : Set Y)) = Set.univ := by ext y; simp
    rw [huniv, measure_univ]
  simp [hsum_one]

variable [Fintype U] (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)]
  (O : Kernel X Y) [IsMarkovKernel O]

/-- The window weights `windowActionWeight γExp N w * windowLikelihood T O π₀ N w` sum to `1`. -/
theorem sum_initWindowWeight_eq_one (π₀ : ProbabilityMeasure X) (γExp : PMF U) :
    ∀ N : ℕ, ∑ w : FiniteWindow Y U N,
      windowActionWeight γExp N w * windowLikelihood T O π₀ N w = 1
  | 0 => by
      let e0 : FiniteWindow Y U 0 ≃ Y :=
        { toFun := fun w ↦ w.1 0, invFun := fun y ↦ (fun _ ↦ y, Fin.elim0),
          left_inv := fun w ↦ by
            ext i
            · fin_cases i; rfl
            · exact Fin.elim0 i
          right_inv := fun _ ↦ rfl }
      rw [Fintype.sum_equiv e0 _ (fun y ↦ ((π₀ : Measure X).withDensity
        (fun x ↦ O x {y})) Set.univ) (fun w ↦ by
          simp [windowActionWeight, windowLikelihood_def, unnormWindowFilter, e0])]
      simpa using sum_unnormWindowFilter_obs O (π₀ : Measure X)
  | N + 1 => by
      have ih := sum_initWindowWeight_eq_one π₀ γExp N
      have hgamma : ∑ u : U, γExp u = 1 := by simpa [tsum_fintype] using γExp.tsum_coe
      let F : FiniteWindow Y U N → U → Y → ℝ≥0∞ := fun w u y ↦
        windowActionWeight γExp N w * γExp u *
          ((T u ∘ₘ unnormWindowFilter T O π₀ N w).withDensity (fun x ↦ O x {y})) Set.univ
      have hsum_eq : ∑ w : FiniteWindow Y U (N + 1),
          windowActionWeight γExp (N + 1) w * windowLikelihood T O π₀ (N + 1) w =
          ∑ w : FiniteWindow Y U N, ∑ u : U, ∑ y : Y, F w u y := by
        rw [Fintype.sum_equiv (finiteWindowSuccEquiv Y U N) _
          (fun p : FiniteWindow Y U N × (U × Y) ↦ F p.1 p.2.1 p.2.2) (fun w ↦ by
            simp [F, finiteWindowSuccEquiv, windowActionWeight, windowLikelihood_def,
              unnormWindowFilter]), Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
      have hinner : ∀ w : FiniteWindow Y U N, ∑ u : U, ∑ y : Y, F w u y =
          windowActionWeight γExp N w * windowLikelihood T O π₀ N w := fun w ↦ by
        have hstep : ∀ u : U, ∑ y : Y, F w u y =
            γExp u * (windowActionWeight γExp N w * windowLikelihood T O π₀ N w) := fun u ↦ by
          dsimp only [F]; rw [← Finset.mul_sum,
            sum_unnormWindowFilter_obs O (T u ∘ₘ unnormWindowFilter T O π₀ N w),
            Measure.bind_apply MeasurableSet.univ (T u).aemeasurable]
          simp only [measure_univ, lintegral_const, one_mul, windowLikelihood_def]; ring
        simp_rw [hstep]; rw [← Finset.sum_mul, hgamma, one_mul]
      rw [hsum_eq]; simpa [hinner] using ih

/-- Distribution of the initial finite window `I_0^N` under initial prior `π₀` and memoryless
exploration policy `γExp : PMF U`. -/
noncomputable def initWindowLaw (π₀ : ProbabilityMeasure X) (γExp : PMF U) (N : ℕ) :
    PMF (FiniteWindow Y U N) :=
  PMF.ofFintype (fun w ↦ windowActionWeight γExp N w * windowLikelihood T O π₀ N w)
    (sum_initWindowWeight_eq_one T O π₀ γExp N)

lemma initWindowLaw_apply (π₀ : ProbabilityMeasure X) (γExp : PMF U) (N : ℕ)
    (w : FiniteWindow Y U N) : initWindowLaw T O π₀ γExp N w =
      windowActionWeight γExp N w * windowLikelihood T O π₀ N w := rfl

end InitLaw

section FiniteMin

private lemma abs_inf'_sub_inf'_le {U : Type*} [Fintype U] [Nonempty U] (f g : U → ℝ) {B : ℝ}
    (hB : ∀ u, |f u - g u| ≤ B) :
    |Finset.univ.inf' Finset.univ_nonempty f - Finset.univ.inf' Finset.univ_nonempty g| ≤ B := by
  rw [abs_le]; constructor
  · have : Finset.univ.inf' Finset.univ_nonempty g - B ≤
        Finset.univ.inf' Finset.univ_nonempty f := by
      rw [Finset.le_inf'_iff]; intro u _
      have := Finset.inf'_le g (Finset.mem_univ u); have := (abs_le.mp (hB u)).1; linarith
    linarith
  · have : Finset.univ.inf' Finset.univ_nonempty f - B ≤
        Finset.univ.inf' Finset.univ_nonempty g := by
      rw [Finset.le_inf'_iff]; intro u _
      have := Finset.inf'_le f (Finset.mem_univ u); have := (abs_le.mp (hB u)).2; linarith
    linarith

/-- Choose a minimizer of a real-valued function on a finite nonempty type `U`. -/
noncomputable def argminFin {U : Type*} [Fintype U] [Nonempty U] (f : U → ℝ) : U :=
  Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty f)

lemma argminFin_spec {U : Type*} [Fintype U] [Nonempty U] (f : U → ℝ) :
    f (argminFin f) = Finset.univ.inf' Finset.univ_nonempty f :=
  (Classical.choose_spec (Finset.exists_mem_eq_inf' Finset.univ_nonempty f)).2.symm

end FiniteMin

section ApproxWindowMDP

variable {X Y U : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y] [Fintype U]
  [Nonempty U] (T : U → Kernel X X) [∀ u, IsMarkovKernel (T u)] (O : Kernel X Y) [IsMarkovKernel O]

/-- Bellman operator on Q-functions `(FiniteWindow Y U N × U) → ℝ` for the approximate MDP. -/
noncomputable def approxWindowBellmanOp (c : X → U → ℝ) (πstar : ProbabilityMeasure X) (β : ℝ)
    (N : ℕ) (Q : FiniteWindow Y U N × U → ℝ) : FiniteWindow Y U N × U → ℝ :=
  fun p ↦ approxWindowCost T O c πstar N p.1 p.2 +
    β * ∑ y : Y, pomdpObsProb T O (windowPosterior T O πstar N p.1) p.2 y *
      Finset.univ.inf' Finset.univ_nonempty (fun u' ↦ Q (windowShift p.1 p.2 y, u'))

lemma approxWindowBellmanOp_def (c : X → U → ℝ) (πstar : ProbabilityMeasure X) (β : ℝ) (N : ℕ)
    (Q : FiniteWindow Y U N × U → ℝ) (p : FiniteWindow Y U N × U) :
    approxWindowBellmanOp T O c πstar β N Q p = approxWindowCost T O c πstar N p.1 p.2 +
      β * ∑ y : Y, pomdpObsProb T O (windowPosterior T O πstar N p.1) p.2 y *
        Finset.univ.inf' Finset.univ_nonempty (fun u' ↦ Q (windowShift p.1 p.2 y, u')) := rfl

variable [DiscreteMeasurableSpace Y]

/-- The approximate finite-window Bellman operator is a `β`-contraction. -/
theorem approxWindowBellmanOp_contracting (c : X → U → ℝ) (πstar : ProbabilityMeasure X)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℕ) :
    ContractingWith ⟨β, hβ0⟩ (approxWindowBellmanOp T O c πstar β N) := by
  refine ⟨by exact_mod_cast hβ1, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩
  change dist (approxWindowBellmanOp T O c πstar β N Q₁)
    (approxWindowBellmanOp T O c πstar β N Q₂) ≤ β * dist Q₁ Q₂
  rw [dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)]; intro p
  rw [Real.dist_eq, approxWindowBellmanOp_def, approxWindowBellmanOp_def,
    add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hβ0]
  calc β * |∑ y : Y, (pomdpObsProb T O (windowPosterior T O πstar N p.1) p.2 y *
          Finset.univ.inf' Finset.univ_nonempty (fun u' ↦ Q₁ (windowShift p.1 p.2 y, u')) -
        pomdpObsProb T O (windowPosterior T O πstar N p.1) p.2 y *
          Finset.univ.inf' Finset.univ_nonempty (fun u' ↦ Q₂ (windowShift p.1 p.2 y, u')))|
      ≤ β * ∑ y : Y, pomdpObsProb T O (windowPosterior T O πstar N p.1) p.2 y * dist Q₁ Q₂ := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun y _ ↦ ?_)) hβ0
        rw [← mul_sub, abs_mul, abs_of_nonneg (pomdpObsProb_nonneg _ _ _ _ _)]
        refine mul_le_mul_of_nonneg_left (abs_inf'_sub_inf'_le _ _ fun u' ↦ ?_)
          (pomdpObsProb_nonneg _ _ _ _ _)
        simpa [Real.dist_eq] using dist_le_pi_dist Q₁ Q₂ (windowShift p.1 p.2 y, u')
    _ = β * dist Q₁ Q₂ := by rw [← Finset.sum_mul, sum_pomdpObsProb, one_mul]

/-- Optimal finite-window Q-function `Q_N^*`. -/
noncomputable def approxWindowQStar (c : X → U → ℝ) (πstar : ProbabilityMeasure X)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℕ) : FiniteWindow Y U N × U → ℝ :=
  (approxWindowBellmanOp_contracting T O c πstar hβ0 hβ1 N).fixedPoint
    (approxWindowBellmanOp T O c πstar β N)

/-- Bellman fixed-point equation for `approxWindowQStar`. -/
theorem approxWindowQStar_eq (c : X → U → ℝ) (πstar : ProbabilityMeasure X)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℕ) (w : FiniteWindow Y U N) (u : U) :
    approxWindowQStar T O c πstar hβ0 hβ1 N (w, u) = approxWindowCost T O c πstar N w u +
      β * ∑ y : Y, pomdpObsProb T O (windowPosterior T O πstar N w) u y *
        Finset.univ.inf' Finset.univ_nonempty
          (fun u' ↦ approxWindowQStar T O c πstar hβ0 hβ1 N (windowShift w u y, u')) :=
  (congrFun (approxWindowBellmanOp_contracting T O c πstar hβ0 hβ1 N).fixedPoint_isFixedPt
    (w, u)).symm

/-- Optimal finite-window value function `V_N^*(w) = min_u Q_N^*(w, u)`. -/
noncomputable def approxWindowVStar (c : X → U → ℝ) (πstar : ProbabilityMeasure X)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℕ) (w : FiniteWindow Y U N) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun u ↦ approxWindowQStar T O c πstar hβ0 hβ1 N (w, u))

/-- Definitional unfolding of `approxWindowVStar`. -/
lemma approxWindowVStar_def (c : X → U → ℝ) (πstar : ProbabilityMeasure X)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℕ) (w : FiniteWindow Y U N) :
    approxWindowVStar T O c πstar hβ0 hβ1 N w =
      Finset.univ.inf' Finset.univ_nonempty
        (fun u ↦ approxWindowQStar T O c πstar hβ0 hβ1 N (w, u)) := rfl

/-- Greedy finite-window policy `γ^N : FiniteWindow Y U N → U` attaining `approxWindowVStar`. -/
noncomputable def approxWindowGreedyPolicy (c : X → U → ℝ) (πstar : ProbabilityMeasure X)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℕ) (w : FiniteWindow Y U N) : U :=
  argminFin (fun u ↦ approxWindowQStar T O c πstar hβ0 hβ1 N (w, u))

/-- Definitional unfolding of `approxWindowGreedyPolicy`. -/
lemma approxWindowGreedyPolicy_def (c : X → U → ℝ) (πstar : ProbabilityMeasure X)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℕ) (w : FiniteWindow Y U N) :
    approxWindowGreedyPolicy T O c πstar hβ0 hβ1 N w =
      argminFin (fun u ↦ approxWindowQStar T O c πstar hβ0 hβ1 N (w, u)) := rfl

/-- The greedy finite-window policy attains the minimum in `approxWindowVStar`. -/
theorem approxWindowQStar_greedy (c : X → U → ℝ) (πstar : ProbabilityMeasure X)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℕ) (w : FiniteWindow Y U N) :
    approxWindowQStar T O c πstar hβ0 hβ1 N
      (w, approxWindowGreedyPolicy T O c πstar hβ0 hβ1 N w) =
        approxWindowVStar T O c πstar hβ0 hβ1 N w :=
  argminFin_spec (fun u ↦ approxWindowQStar T O c πstar hβ0 hβ1 N (w, u))

/-- Bellman optimality inequality for `approxWindowVStar`. -/
theorem approxWindowVStar_le (c : X → U → ℝ) (πstar : ProbabilityMeasure X)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℕ) (w : FiniteWindow Y U N) (u : U) :
    approxWindowVStar T O c πstar hβ0 hβ1 N w ≤ approxWindowCost T O c πstar N w u +
      β * ∑ y : Y, pomdpObsProb T O (windowPosterior T O πstar N w) u y *
        approxWindowVStar T O c πstar hβ0 hβ1 N (windowShift w u y) :=
  (Finset.inf'_le _ (Finset.mem_univ u)).trans_eq (approxWindowQStar_eq T O c πstar hβ0 hβ1 N w u)

/-- Bellman equation for `approxWindowVStar` evaluated at the greedy finite-window policy `γ^N`. -/
theorem approxWindowVStar_eq_greedy (c : X → U → ℝ) (πstar : ProbabilityMeasure X)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℕ) (w : FiniteWindow Y U N) :
    approxWindowVStar T O c πstar hβ0 hβ1 N w =
      approxWindowCost T O c πstar N w (approxWindowGreedyPolicy T O c πstar hβ0 hβ1 N w) +
        β * ∑ y : Y, pomdpObsProb T O (windowPosterior T O πstar N w)
            (approxWindowGreedyPolicy T O c πstar hβ0 hβ1 N w) y *
          approxWindowVStar T O c πstar hβ0 hβ1 N
            (windowShift w (approxWindowGreedyPolicy T O c πstar hβ0 hβ1 N w) y) := by
  rw [← approxWindowQStar_greedy T O c πstar hβ0 hβ1 N w]
  exact approxWindowQStar_eq T O c πstar hβ0 hβ1 N w _

/-- Uniform bound on `approxWindowQStar`: `|Q_N^*(w, u)| ≤ M_c / (1 - β)`. -/
theorem abs_approxWindowQStar_le {c : X → U → ℝ} {M_c : ℝ} (hM_c : 0 ≤ M_c)
    (hc_bound : ∀ x u, |c x u| ≤ M_c) (πstar : ProbabilityMeasure X)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℕ) (w : FiniteWindow Y U N) (u : U) :
    |approxWindowQStar T O c πstar hβ0 hβ1 N (w, u)| ≤ M_c / (1 - β) := by
  let Q0 : FiniteWindow Y U N × U → ℝ := 0
  have hcontr := approxWindowBellmanOp_contracting T O c πstar hβ0 hβ1 N
  have hdist0 : dist Q0 (approxWindowBellmanOp T O c πstar β N Q0) ≤ M_c := by
    rw [dist_pi_le_iff hM_c]; intro p
    rw [Real.dist_eq, show Q0 p = 0 from rfl, zero_sub, abs_neg, approxWindowBellmanOp_def]
    have hinf0 : ∀ y : Y, Finset.univ.inf' Finset.univ_nonempty
        (fun u' ↦ Q0 (windowShift p.1 p.2 y, u')) = 0 := fun _ ↦ by simp [Q0]
    simp only [hinf0, mul_zero, Finset.sum_const_zero, add_zero]
    exact abs_approxWindowCost_le T O hc_bound πstar N p.1 p.2
  have hle : dist Q0 (approxWindowQStar T O c πstar hβ0 hβ1 N) ≤
      dist Q0 (approxWindowBellmanOp T O c πstar β N Q0) / (1 - β) := hcontr.dist_fixedPoint_le Q0
  calc |approxWindowQStar T O c πstar hβ0 hβ1 N (w, u)|
      = dist (Q0 (w, u)) (approxWindowQStar T O c πstar hβ0 hβ1 N (w, u)) := by
        rw [Real.dist_eq, show Q0 (w, u) = 0 from rfl, zero_sub, abs_neg]
    _ ≤ dist Q0 (approxWindowQStar T O c πstar hβ0 hβ1 N) :=
        dist_le_pi_dist Q0 (approxWindowQStar T O c πstar hβ0 hβ1 N) (w, u)
    _ ≤ M_c / (1 - β) := hle.trans (div_le_div_of_nonneg_right hdist0 (sub_pos.mpr hβ1).le)

/-- Uniform bound on `approxWindowVStar`: `|V_N^*(w)| ≤ M_c / (1 - β)`. -/
theorem abs_approxWindowVStar_le {c : X → U → ℝ} {M_c : ℝ} (hM_c : 0 ≤ M_c)
    (hc_bound : ∀ x u, |c x u| ≤ M_c) (πstar : ProbabilityMeasure X)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℕ) (w : FiniteWindow Y U N) :
    |approxWindowVStar T O c πstar hβ0 hβ1 N w| ≤ M_c / (1 - β) := by
  rw [← approxWindowQStar_greedy T O c πstar hβ0 hβ1 N w]
  exact abs_approxWindowQStar_le T O hM_c hc_bound πstar hβ0 hβ1 N w _

end ApproxWindowMDP

section FiniteMemoryConvergence

variable {Ω X Y U : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
  [Fintype U] [MeasurableSpace U] [DiscreteMeasurableSpace U]

/-- **Finite-window POMDP uniform ergodicity assumption** (`\label{POMDP_unif_erg}`, Section 3.3):
under the exploration policy, the observation kernel `O` has strictly positive conditional
likelihoods `O(y | x) > 0`, and the finite-window joint process `(S_{t+1}, S_t, U_t, C_t)` with
`S_t = (Y_{[t-N, t]}, U_{[t-N, t-1]})` and `C_t = c(X_t, U_t)` is asymptotically ergodic with
strictly positive limiting probability for every window-action pair `(w, u)`. -/
def IsFiniteMemoryPOMDPErgodic (P : Measure Ω) [IsProbabilityMeasure P]
    (O : Kernel X Y) (c : X → U → ℝ) {N : ℕ}
    (Xseq : ℕ → Ω → X) (Sseq : ℕ → Ω → FiniteWindow Y U N) (Useq : ℕ → Ω → U)
    (π : Measure (FiniteWindow Y U N × (FiniteWindow Y U N × (U × ℝ))))
    [IsProbabilityMeasure π] : Prop :=
  (∀ x y, 0 < O x {y}) ∧
  IsAsymptoticallyErgodic P Sseq Useq (fun t ω ↦ c (Xseq t ω) (Useq t ω)) π ∧
  ∀ w u, 0 < π (Set.univ ×ˢ ({w} ×ˢ ({u} ×ˢ Set.univ)))

/-- **Finite-window Q-learning convergence corollary** (`\label{finMemCor}`, Section 3.3):
under `IsFiniteMemoryPOMDPErgodic`, the asynchronous Q-learning iterates with finite-window state
`S_t = (Y_{[t-N, t]}, U_{[t-N, t-1]})` and stage cost `C_t = c(X_t, U_t)` converge almost surely
to the optimal Q-values `qStar (ergodicLimitCost π) (ergodicLimitKernel π)` of the induced
finite-window MDP. -/
theorem tendsto_qLearningIter_finiteMemory_ae {N : ℕ}
    [Nonempty (FiniteWindow Y U N)] [Nonempty U]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (O : Kernel X Y) (c : X → U → ℝ)
    (Xseq : ℕ → Ω → X) (Sseq : ℕ → Ω → FiniteWindow Y U N) (Useq : ℕ → Ω → U)
    (π : Measure (FiniteWindow Y U N × (FiniteWindow Y U N × (U × ℝ))))
    [IsProbabilityMeasure π]
    (hErg : IsFiniteMemoryPOMDPErgodic P O c Xseq Sseq Useq π)
    (Q₀ : FiniteWindow Y U N → U → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ∀ᵐ ω ∂P, ∀ w u,
      Filter.Tendsto
        (fun t ↦ qLearningIter (fun k ↦ Sseq k ω) (fun k ↦ Useq k ω)
          (fun k ↦ c (Xseq k ω) (Useq k ω)) β
          (fun t w' u' ↦ qLearningRate (fun k ↦ Sseq k ω) (fun k ↦ Useq k ω) w' u' t) Q₀ t w u)
        Filter.atTop
        (nhds (qStar (ergodicLimitCost π) (ergodicLimitKernel π hErg.2.1.pos_marginal)
          hβ₀ hβ₁ w u)) :=
  tendsto_qLearningIter_ae_of_isAsymptoticallyErgodic P Sseq Useq
    (fun t ω ↦ c (Xseq t ω) (Useq t ω)) π hβ₀ hβ₁ Q₀ hErg.2.1

end FiniteMemoryConvergence

end

end Papers.arxiv_2311_00123
