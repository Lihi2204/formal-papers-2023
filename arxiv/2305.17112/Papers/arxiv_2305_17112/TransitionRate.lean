module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Yuan, Amar Shah, Channing Bentz,
   Maria Cameron, "Optimal control for sampling the transition path process and estimating
   rates", arXiv:2305.17112v1, https://arxiv.org/abs/2305.17112v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17112.Defs

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Transition Rate Identities, One-Dimensional Exact Committor, and Variational Ansatz

Formalization under standard Lean axioms of the transition-rate derivation, escape-time
identities, the Legoll–Lelièvre parabolic arclength and exact one-dimensional committor, and the
variational boundary-enforcing ansatz with importance-sampling reweighting from Yuan, Shah, Bentz,
and Cameron, *Optimal control for sampling the transition path process and estimating rates*
(`arXiv:2305.17112v1`).

## Main declarations

* Trajectory time decompositions and rate identities: `lastVisitedASet`, `lastVisitedBSet`,
  `nonReactiveASet`, `reactiveSet`, `totalTime`, `totalTime_lastVisitedA_eq_add`,
  `probA_eq_probAA_add_probAB`, `volume_real_iUnion_Ioo_eq_sum`,
  `transitionRate_eq_reactiveProb_div_expectedCrossoverTime`,
  `expectedCrossoverTime_eq_reactiveProb_div_transitionRate`,
  `escapeRate_eq_transitionRate_div_probA`, `expectedEscapeTime_eq_crossoverTime_mul_ratio`.
* Parabolic collective variable and one-dimensional exact committor: `parabolaArcLength`,
  `hasDerivAt_parabolaArcLength`, `integral_sqrt_one_add_four_sq_eq_parabolaArcLength`,
  `strictMono_parabolaArcLength`, `bijective_parabolaArcLength`, `exactCommittor1D`,
  `exactCommittor1D_solves_ode`, `itoGenerator_exactCommittor1D_eq_zero`.
* Boundary-enforcing neural-network ansatz and importance sampling: `boundaryAnsatz`,
  `boundaryAnsatz_of_chiA_eq_one`, `boundaryAnsatz_of_chiA_zero_chiB_one`,
  `boundaryAnsatz_mem_Icc`, `importance_sampling_reweight`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_17112

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Gradient Matrix RealInnerProductSpace

/-! ### Trajectory time decomposition, transition rate, and escape time -/

/-- Set of times in `[0, T]` at which the trajectory last visited `A` rather than `B`. -/
def lastVisitedASet (τA_minus τB_minus : ℝ → ℝ≥0∞) (T : ℝ) : Set ℝ :=
  {t ∈ Set.Icc (0 : ℝ) T | τA_minus t < τB_minus t}

theorem lastVisitedASet_def (τA_minus τB_minus : ℝ → ℝ≥0∞) (T : ℝ) :
    lastVisitedASet τA_minus τB_minus T =
      {t ∈ Set.Icc (0 : ℝ) T | τA_minus t < τB_minus t} := by
  rw [lastVisitedASet]

@[simp, grind =]
theorem mem_lastVisitedASet_iff (τA_minus τB_minus : ℝ → ℝ≥0∞) (T t : ℝ) :
    t ∈ lastVisitedASet τA_minus τB_minus T ↔
      t ∈ Set.Icc (0 : ℝ) T ∧ τA_minus t < τB_minus t := by
  rw [lastVisitedASet_def]; rfl

/-- Set of times in `[0, T]` at which the trajectory last visited `B` rather than `A`. -/
def lastVisitedBSet (τA_minus τB_minus : ℝ → ℝ≥0∞) (T : ℝ) : Set ℝ :=
  {t ∈ Set.Icc (0 : ℝ) T | τB_minus t < τA_minus t}

theorem lastVisitedBSet_def (τA_minus τB_minus : ℝ → ℝ≥0∞) (T : ℝ) :
    lastVisitedBSet τA_minus τB_minus T =
      {t ∈ Set.Icc (0 : ℝ) T | τB_minus t < τA_minus t} := by
  rw [lastVisitedBSet]

@[simp, grind =]
theorem mem_lastVisitedBSet_iff (τA_minus τB_minus : ℝ → ℝ≥0∞) (T t : ℝ) :
    t ∈ lastVisitedBSet τA_minus τB_minus T ↔
      t ∈ Set.Icc (0 : ℝ) T ∧ τB_minus t < τA_minus t := by
  rw [lastVisitedBSet_def]; rfl

/-- Set of times in `[0, T]` at which the trajectory last visited `A` and next hits `A`. -/
def nonReactiveASet (τA_minus τB_minus τA_plus τB_plus : ℝ → ℝ≥0∞) (T : ℝ) : Set ℝ :=
  {t ∈ Set.Icc (0 : ℝ) T | τA_minus t < τB_minus t ∧ τA_plus t < τB_plus t}

theorem nonReactiveASet_def (τA_minus τB_minus τA_plus τB_plus : ℝ → ℝ≥0∞) (T : ℝ) :
    nonReactiveASet τA_minus τB_minus τA_plus τB_plus T =
      {t ∈ Set.Icc (0 : ℝ) T | τA_minus t < τB_minus t ∧ τA_plus t < τB_plus t} := by
  rw [nonReactiveASet]

@[simp, grind =]
theorem mem_nonReactiveASet_iff (τA_minus τB_minus τA_plus τB_plus : ℝ → ℝ≥0∞) (T t : ℝ) :
    t ∈ nonReactiveASet τA_minus τB_minus τA_plus τB_plus T ↔
      t ∈ Set.Icc (0 : ℝ) T ∧ τA_minus t < τB_minus t ∧ τA_plus t < τB_plus t := by
  rw [nonReactiveASet_def]; rfl

/-- Set of reactive times in `[0, T]` at which the trajectory last visited `A` and next hits `B`. -/
def reactiveSet (τA_minus τB_minus τA_plus τB_plus : ℝ → ℝ≥0∞) (T : ℝ) : Set ℝ :=
  {t ∈ Set.Icc (0 : ℝ) T | τA_minus t < τB_minus t ∧ τB_plus t < τA_plus t}

theorem reactiveSet_def (τA_minus τB_minus τA_plus τB_plus : ℝ → ℝ≥0∞) (T : ℝ) :
    reactiveSet τA_minus τB_minus τA_plus τB_plus T =
      {t ∈ Set.Icc (0 : ℝ) T | τA_minus t < τB_minus t ∧ τB_plus t < τA_plus t} := by
  rw [reactiveSet]

@[simp, grind =]
theorem mem_reactiveSet_iff (τA_minus τB_minus τA_plus τB_plus : ℝ → ℝ≥0∞) (T t : ℝ) :
    t ∈ reactiveSet τA_minus τB_minus τA_plus τB_plus T ↔
      t ∈ Set.Icc (0 : ℝ) T ∧ τA_minus t < τB_minus t ∧ τB_plus t < τA_plus t := by
  rw [reactiveSet_def]; rfl

/-- The sets of times having last visited `A` versus last visited `B` are disjoint. -/
theorem disjoint_lastVisitedASet_lastVisitedBSet (τA_minus τB_minus : ℝ → ℝ≥0∞) (T : ℝ) :
    Disjoint (lastVisitedASet τA_minus τB_minus T) (lastVisitedBSet τA_minus τB_minus T) := by
  refine Set.disjoint_left.mpr fun t htA htB ↦ ?_
  exact lt_asymm (mem_lastVisitedASet_iff .. |>.mp htA).2 (mem_lastVisitedBSet_iff .. |>.mp htB).2

/-- The non-reactive and reactive subsets of times having last visited `A` are disjoint. -/
theorem disjoint_nonReactiveASet_reactiveSet
    (τA_minus τB_minus τA_plus τB_plus : ℝ → ℝ≥0∞) (T : ℝ) :
    Disjoint (nonReactiveASet τA_minus τB_minus τA_plus τB_plus T)
      (reactiveSet τA_minus τB_minus τA_plus τB_plus T) := by
  refine Set.disjoint_left.mpr fun t htAA htAB ↦ ?_
  exact lt_asymm (mem_nonReactiveASet_iff .. |>.mp htAA).2.2
    (mem_reactiveSet_iff .. |>.mp htAB).2.2

/-- Both `nonReactiveASet` and `reactiveSet` are contained in `lastVisitedASet`. -/
theorem union_nonReactiveASet_reactiveSet_subset
    (τA_minus τB_minus τA_plus τB_plus : ℝ → ℝ≥0∞) (T : ℝ) :
    nonReactiveASet τA_minus τB_minus τA_plus τB_plus T ∪
      reactiveSet τA_minus τB_minus τA_plus τB_plus T ⊆
      lastVisitedASet τA_minus τB_minus T := by
  rintro t (ht | ht)
  · rw [mem_nonReactiveASet_iff] at ht
    exact (mem_lastVisitedASet_iff ..).mpr ⟨ht.1, ht.2.1⟩
  · rw [mem_reactiveSet_iff] at ht
    exact (mem_lastVisitedASet_iff ..).mpr ⟨ht.1, ht.2.1⟩

/-- Both `lastVisitedASet` and `lastVisitedBSet` are contained in `[0, T]`. -/
theorem union_lastVisitedASet_lastVisitedBSet_subset (τA_minus τB_minus : ℝ → ℝ≥0∞) (T : ℝ) :
    lastVisitedASet τA_minus τB_minus T ∪ lastVisitedBSet τA_minus τB_minus T ⊆
      Set.Icc (0 : ℝ) T := by
  rintro t (ht | ht)
  · exact ((mem_lastVisitedASet_iff ..).mp ht).1
  · exact ((mem_lastVisitedBSet_iff ..).mp ht).1

/-- Total Lebesgue duration spent in a time subset `S ⊆ ℝ`. -/
def totalTime (S : Set ℝ) : ℝ :=
  volume.real S

theorem totalTime_def : totalTime = fun S : Set ℝ ↦ volume.real S := by
  ext S; rw [totalTime]

@[simp, grind =]
theorem totalTime_apply (S : Set ℝ) : totalTime S = volume.real S := by
  rw [totalTime]

theorem totalTime_nonneg (S : Set ℝ) : 0 ≤ totalTime S := by
  rw [totalTime_apply]; exact ENNReal.toReal_nonneg

private theorem volume_ne_top_of_subset_Icc {S : Set ℝ} {T : ℝ} (hS : S ⊆ Set.Icc (0 : ℝ) T) :
    volume S ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hS)

/-- Additive decomposition of `[0, T]` into times having last visited `A` and `B`, up to a
Lebesgue-null set where last-visit times coincide. -/
theorem totalTime_Icc_eq_add {τA_minus τB_minus : ℝ → ℝ≥0∞} {T : ℝ} (hT : 0 ≤ T)
    (hB : MeasurableSet (lastVisitedBSet τA_minus τB_minus T))
    (hne : ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) T → τA_minus t ≠ τB_minus t) :
    totalTime (lastVisitedASet τA_minus τB_minus T) +
      totalTime (lastVisitedBSet τA_minus τB_minus T) = T := by
  have hae : (Set.Icc (0 : ℝ) T : Set ℝ) =ᵐ[volume]
      (lastVisitedASet τA_minus τB_minus T ∪ lastVisitedBSet τA_minus τB_minus T : Set ℝ) := by
    filter_upwards [hne] with t ht
    constructor
    · intro hmem
      rcases lt_or_gt_of_ne (ht hmem) with hlt | hgt
      · exact Or.inl ((mem_lastVisitedASet_iff ..).mpr ⟨hmem, hlt⟩)
      · exact Or.inr ((mem_lastVisitedBSet_iff ..).mpr ⟨hmem, hgt⟩)
    · exact fun hmem ↦ union_lastVisitedASet_lastVisitedBSet_subset τA_minus τB_minus T hmem
  have hfinA : volume (lastVisitedASet τA_minus τB_minus T) ≠ ∞ :=
    volume_ne_top_of_subset_Icc fun _ ht ↦ ((mem_lastVisitedASet_iff ..).mp ht).1
  have hfinB : volume (lastVisitedBSet τA_minus τB_minus T) ≠ ∞ :=
    volume_ne_top_of_subset_Icc fun _ ht ↦ ((mem_lastVisitedBSet_iff ..).mp ht).1
  rw [totalTime_apply, totalTime_apply,
    ← measureReal_union (disjoint_lastVisitedASet_lastVisitedBSet τA_minus τB_minus T) hB
      hfinA hfinB,
    ← measureReal_congr hae, measureReal_def, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hT]

/-- Additive decomposition `T_A = T_AA + T_AB` of total time having last visited `A` into
non-reactive and reactive sub-durations, up to a Lebesgue-null tie set. -/
theorem totalTime_lastVisitedA_eq_add {τA_minus τB_minus τA_plus τB_plus : ℝ → ℝ≥0∞} {T : ℝ}
    (hAB : MeasurableSet (reactiveSet τA_minus τB_minus τA_plus τB_plus T))
    (hne : ∀ᵐ t ∂volume,
      t ∈ lastVisitedASet τA_minus τB_minus T → τA_plus t ≠ τB_plus t) :
    totalTime (lastVisitedASet τA_minus τB_minus T) =
      totalTime (nonReactiveASet τA_minus τB_minus τA_plus τB_plus T) +
        totalTime (reactiveSet τA_minus τB_minus τA_plus τB_plus T) := by
  have hae : (lastVisitedASet τA_minus τB_minus T : Set ℝ) =ᵐ[volume]
      (nonReactiveASet τA_minus τB_minus τA_plus τB_plus T ∪
        reactiveSet τA_minus τB_minus τA_plus τB_plus T : Set ℝ) := by
    filter_upwards [hne] with t ht
    constructor
    · intro hmem
      have hmem' := (mem_lastVisitedASet_iff ..).mp hmem
      rcases lt_or_gt_of_ne (ht hmem) with hlt | hgt
      · exact Or.inl ((mem_nonReactiveASet_iff ..).mpr ⟨hmem'.1, hmem'.2, hlt⟩)
      · exact Or.inr ((mem_reactiveSet_iff ..).mpr ⟨hmem'.1, hmem'.2, hgt⟩)
    · exact fun hmem ↦
        union_nonReactiveASet_reactiveSet_subset τA_minus τB_minus τA_plus τB_plus T hmem
  have hfinAA : volume (nonReactiveASet τA_minus τB_minus τA_plus τB_plus T) ≠ ∞ :=
    volume_ne_top_of_subset_Icc fun _ ht ↦ ((mem_nonReactiveASet_iff ..).mp ht).1
  have hfinAB : volume (reactiveSet τA_minus τB_minus τA_plus τB_plus T) ≠ ∞ :=
    volume_ne_top_of_subset_Icc fun _ ht ↦ ((mem_reactiveSet_iff ..).mp ht).1
  rw [totalTime_apply, totalTime_apply, totalTime_apply, measureReal_congr hae,
    measureReal_union (disjoint_nonReactiveASet_reactiveSet τA_minus τB_minus τA_plus τB_plus T)
      hAB hfinAA hfinAB]

/-- Long-time limit version of the partition `ρ_A = ρ_AA + ρ_AB`: if `T_AA / T → ρ_AA` and
`T_AB / T → ρ_AB`, then `T_A / T → ρ_AA + ρ_AB`. -/
theorem tendsto_totalTime_lastVisitedA_div {τA_minus τB_minus τA_plus τB_plus : ℝ → ℝ≥0∞}
    {ρAA ρAB : ℝ}
    (hAB : ∀ᶠ T in atTop, MeasurableSet (reactiveSet τA_minus τB_minus τA_plus τB_plus T))
    (hne : ∀ᶠ T in atTop, ∀ᵐ t ∂volume,
      t ∈ lastVisitedASet τA_minus τB_minus T → τA_plus t ≠ τB_plus t)
    (hρAA : Tendsto (fun T ↦
      totalTime (nonReactiveASet τA_minus τB_minus τA_plus τB_plus T) / T) atTop (𝓝 ρAA))
    (hρAB : Tendsto (fun T ↦
      totalTime (reactiveSet τA_minus τB_minus τA_plus τB_plus T) / T) atTop (𝓝 ρAB)) :
    Tendsto (fun T ↦ totalTime (lastVisitedASet τA_minus τB_minus T) / T) atTop
      (𝓝 (ρAA + ρAB)) := by
  refine (hρAA.add hρAB).congr' ?_
  filter_upwards [hAB, hne] with T hT_meas hT_ne
  rw [← add_div, ← totalTime_lastVisitedA_eq_add hT_meas hT_ne]

/-- Uniqueness form of the asymptotic partition `ρ_A = ρ_AA + ρ_AB`. -/
theorem probA_eq_probAA_add_probAB {τA_minus τB_minus τA_plus τB_plus : ℝ → ℝ≥0∞}
    {ρA ρAA ρAB : ℝ}
    (hAB : ∀ᶠ T in atTop, MeasurableSet (reactiveSet τA_minus τB_minus τA_plus τB_plus T))
    (hne : ∀ᶠ T in atTop, ∀ᵐ t ∂volume,
      t ∈ lastVisitedASet τA_minus τB_minus T → τA_plus t ≠ τB_plus t)
    (hρA : Tendsto (fun T ↦ totalTime (lastVisitedASet τA_minus τB_minus T) / T) atTop (𝓝 ρA))
    (hρAA : Tendsto (fun T ↦
      totalTime (nonReactiveASet τA_minus τB_minus τA_plus τB_plus T) / T) atTop (𝓝 ρAA))
    (hρAB : Tendsto (fun T ↦
      totalTime (reactiveSet τA_minus τB_minus τA_plus τB_plus T) / T) atTop (𝓝 ρAB)) :
    ρA = ρAA + ρAB :=
  tendsto_nhds_unique hρA (tendsto_totalTime_lastVisitedA_div hAB hne hρAA hρAB)

/-- Asymptotic probability partition `ρ_A + ρ_B = 1` for times having last visited `A` vs `B`. -/
theorem probA_add_probB_eq_one {τA_minus τB_minus : ℝ → ℝ≥0∞} {ρA ρB : ℝ}
    (hB : ∀ᶠ T in atTop, MeasurableSet (lastVisitedBSet τA_minus τB_minus T))
    (hne : ∀ᶠ T in atTop, ∀ᵐ t ∂volume,
      t ∈ Set.Icc (0 : ℝ) T → τA_minus t ≠ τB_minus t)
    (hρA : Tendsto (fun T ↦ totalTime (lastVisitedASet τA_minus τB_minus T) / T) atTop (𝓝 ρA))
    (hρB : Tendsto (fun T ↦ totalTime (lastVisitedBSet τA_minus τB_minus T) / T) atTop (𝓝 ρB)) :
    ρA + ρB = 1 := by
  have h1 : Tendsto (fun T : ℝ ↦
      totalTime (lastVisitedASet τA_minus τB_minus T) / T +
        totalTime (lastVisitedBSet τA_minus τB_minus T) / T) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hB, hne] with T hT hT_meas hT_ne
    rw [← add_div, totalTime_Icc_eq_add hT.le hT_meas hT_ne, div_self hT.ne']
  exact tendsto_nhds_unique (hρA.add hρB) h1

/-- Total Lebesgue measure of a finite disjoint union of open excursion intervals `(a_k, b_k)`
equals the sum of their individual durations `∑ k, (b_k - a_k)`. -/
theorem volume_real_iUnion_Ioo_eq_sum {N : ℕ} {a b : Fin N → ℝ}
    (hdisj : Pairwise (Function.onFun Disjoint fun k : Fin N ↦ Set.Ioo (a k) (b k)))
    (hle : ∀ k : Fin N, a k ≤ b k) :
    volume.real (⋃ k : Fin N, Set.Ioo (a k) (b k)) = ∑ k : Fin N, (b k - a k) := by
  rw [measureReal_iUnion_fintype hdisj (fun _ ↦ measurableSet_Ioo)
    (fun k ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (hle k))]

/-- Equivalent `totalTime` form of the disjoint reactive excursion sum identity. -/
theorem totalTime_iUnion_Ioo_eq_sum {N : ℕ} {a b : Fin N → ℝ}
    (hdisj : Pairwise (Function.onFun Disjoint fun k : Fin N ↦ Set.Ioo (a k) (b k)))
    (hle : ∀ k : Fin N, a k ≤ b k) :
    totalTime (⋃ k : Fin N, Set.Ioo (a k) (b k)) = ∑ k : Fin N, (b k - a k) :=
  volume_real_iUnion_Ioo_eq_sum hdisj hle

/-- Fundamental transition-rate identity `ν_AB = ρ_AB / E[τ_AB]`: if the reactive time fraction
`T_AB(T) / T → ρ_AB` and the empirical crossover time `T_AB(T) / N_AB(T) → E_τAB ≠ 0`, then the
empirical transition rate `N_AB(T) / T → ρ_AB / E_τAB`. -/
theorem transitionRate_eq_reactiveProb_div_expectedCrossoverTime
    {T_AB N_AB : ℝ → ℝ} {ρ_AB E_τAB : ℝ}
    (hρ : Tendsto (fun T ↦ T_AB T / T) atTop (𝓝 ρ_AB))
    (hE : Tendsto (fun T ↦ T_AB T / N_AB T) atTop (𝓝 E_τAB))
    (hE_ne : E_τAB ≠ 0) :
    Tendsto (fun T ↦ N_AB T / T) atTop (𝓝 (ρ_AB / E_τAB)) := by
  have hratio_ne : ∀ᶠ T in atTop, T_AB T / N_AB T ≠ 0 :=
    hE.eventually_ne hE_ne
  refine (hρ.div hE hE_ne).congr' ?_
  filter_upwards [hratio_ne, eventually_gt_atTop (0 : ℝ)] with T hT_ratio hT_pos
  have hTAB_ne : T_AB T ≠ 0 := left_ne_zero_of_mul (by rwa [← div_eq_mul_inv])
  have hNAB_ne : N_AB T ≠ 0 := by
    intro h0
    apply hT_ratio
    rw [h0, div_zero]
  dsimp only [Pi.div_apply]
  field_simp [hTAB_ne, hNAB_ne, hT_pos.ne']

/-- Converse expected crossover time identity `E[τ_AB] = ρ_AB / ν_AB`: if `N_AB(T) / T → ν_AB ≠ 0`
and `T_AB(T) / T → ρ_AB`, then `T_AB(T) / N_AB(T) → ρ_AB / ν_AB`. -/
theorem expectedCrossoverTime_eq_reactiveProb_div_transitionRate
    {T_AB N_AB : ℝ → ℝ} {ρ_AB ν_AB : ℝ}
    (hν : Tendsto (fun T ↦ N_AB T / T) atTop (𝓝 ν_AB))
    (hρ : Tendsto (fun T ↦ T_AB T / T) atTop (𝓝 ρ_AB))
    (hν_ne : ν_AB ≠ 0) :
    Tendsto (fun T ↦ T_AB T / N_AB T) atTop (𝓝 (ρ_AB / ν_AB)) := by
  refine (hρ.div hν hν_ne).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT_pos
  exact div_div_div_cancel_right₀ hT_pos.ne' (T_AB T) (N_AB T)

/-- Escape rate identity `k_AB = ν_AB / ρ_A`: if `N_AB(T) / T → ν_AB` and `T_A(T) / T → ρ_A ≠ 0`,
then `N_AB(T) / T_A(T) → ν_AB / ρ_A`. -/
theorem escapeRate_eq_transitionRate_div_probA
    {T_A N_AB : ℝ → ℝ} {ν_AB ρ_A : ℝ}
    (hν : Tendsto (fun T ↦ N_AB T / T) atTop (𝓝 ν_AB))
    (hρA : Tendsto (fun T ↦ T_A T / T) atTop (𝓝 ρ_A))
    (hρA_ne : ρ_A ≠ 0) :
    Tendsto (fun T ↦ N_AB T / T_A T) atTop (𝓝 (ν_AB / ρ_A)) := by
  refine (hν.div hρA hρA_ne).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT_pos
  exact div_div_div_cancel_right₀ hT_pos.ne' (N_AB T) (T_A T)

/-- Expected escape time identity `E[τ_A] = E[τ_AB] * (ρ_A / ρ_AB)`: if `T_A(T) / T → ρ_A`,
`T_AB(T) / T → ρ_AB ≠ 0`, `T_AB(T) / N_AB(T) → E_τAB`, and eventually `N_AB(T) ≠ 0`, then
`T_A(T) / N_AB(T) → E_τAB * (ρ_A / ρ_AB)`. -/
theorem expectedEscapeTime_eq_crossoverTime_mul_ratio
    {T_A T_AB N_AB : ℝ → ℝ} {ρ_A ρ_AB E_τAB : ℝ}
    (hρA : Tendsto (fun T ↦ T_A T / T) atTop (𝓝 ρ_A))
    (hρAB : Tendsto (fun T ↦ T_AB T / T) atTop (𝓝 ρ_AB))
    (hρAB_ne : ρ_AB ≠ 0)
    (hE : Tendsto (fun T ↦ T_AB T / N_AB T) atTop (𝓝 E_τAB))
    (hNAB : ∀ᶠ T in atTop, N_AB T ≠ 0) :
    Tendsto (fun T ↦ T_A T / N_AB T) atTop (𝓝 (E_τAB * (ρ_A / ρ_AB))) := by
  have hTAB_div_ne : ∀ᶠ T in atTop, T_AB T / T ≠ 0 := hρAB.eventually_ne hρAB_ne
  refine (hE.mul (hρA.div hρAB hρAB_ne)).congr' ?_
  filter_upwards [hTAB_div_ne, hNAB, eventually_gt_atTop (0 : ℝ)]
    with T hT_ratio hNAB_ne hT_pos
  have hTAB_ne : T_AB T ≠ 0 := left_ne_zero_of_mul (by rwa [← div_eq_mul_inv])
  dsimp only [Pi.mul_apply, Pi.div_apply]
  rw [div_div_div_cancel_right₀ hT_pos.ne' (T_A T) (T_AB T)]
  field_simp [hTAB_ne, hNAB_ne]

/-! ### Legoll–Lelièvre parabolic arclength and exact one-dimensional committor -/

/-- Signed arclength parameter along the parabola `y = 1 - x²`:
`s(x) = (1 / 2) x √(1 + 4 x²) + (1 / 4) log(2 x + √(1 + 4 x²))`. -/
def parabolaArcLength (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x * Real.sqrt (1 + 4 * x ^ 2) +
    (1 / 4 : ℝ) * Real.log (2 * x + Real.sqrt (1 + 4 * x ^ 2))

theorem parabolaArcLength_def :
    parabolaArcLength = fun x : ℝ ↦
      (1 / 2 : ℝ) * x * Real.sqrt (1 + 4 * x ^ 2) +
        (1 / 4 : ℝ) * Real.log (2 * x + Real.sqrt (1 + 4 * x ^ 2)) := by
  ext x; rw [parabolaArcLength]

@[simp, grind =]
theorem parabolaArcLength_apply (x : ℝ) :
    parabolaArcLength x =
      (1 / 2 : ℝ) * x * Real.sqrt (1 + 4 * x ^ 2) +
        (1 / 4 : ℝ) * Real.log (2 * x + Real.sqrt (1 + 4 * x ^ 2)) := by
  rw [parabolaArcLength]

theorem parabolaArcLength_zero : parabolaArcLength 0 = 0 := by
  simp [parabolaArcLength_apply]

/-- The argument `2 x + √(1 + 4 x²)` of the logarithm in `parabolaArcLength` is strictly
positive for every real `x`. -/
theorem parabolaArcLength_arg_pos (x : ℝ) : 0 < 2 * x + Real.sqrt (1 + 4 * x ^ 2) := by
  have hsq : (2 * x) ^ 2 < 1 + 4 * x ^ 2 := by nlinarith
  have habs : |2 * x| < Real.sqrt (1 + 4 * x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hneg : -(2 * x) ≤ |2 * x| := neg_le_abs (2 * x)
  linarith

/-- Odd symmetry `s(-x) = -s(x)` of the signed parabolic arclength. -/
theorem parabolaArcLength_neg (x : ℝ) : parabolaArcLength (-x) = -parabolaArcLength x := by
  rw [parabolaArcLength_apply, parabolaArcLength_apply]
  have hsq : (-x) ^ 2 = x ^ 2 := neg_sq x
  rw [hsq]
  set s := Real.sqrt (1 + 4 * x ^ 2)
  have hpos : 0 < 2 * x + s := parabolaArcLength_arg_pos x
  have hprod : (2 * (-x) + s) * (2 * x + s) = 1 := by
    have hs2 : s ^ 2 = 1 + 4 * x ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have hinv : 2 * (-x) + s = (2 * x + s)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left hprod
  rw [hinv, Real.log_inv]
  ring

/-- Derivative of the signed parabolic arclength: `s'(x) = √(1 + 4 x²)`. -/
theorem hasDerivAt_parabolaArcLength (x : ℝ) :
    HasDerivAt parabolaArcLength (Real.sqrt (1 + 4 * x ^ 2)) x := by
  rw [parabolaArcLength_def]
  have hrad_pos : 0 < 1 + 4 * x ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (1 + 4 * x ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hs_ne : Real.sqrt (1 + 4 * x ^ 2) ≠ 0 := hs_pos.ne'
  have harg_ne : 2 * x + Real.sqrt (1 + 4 * x ^ 2) ≠ 0 := (parabolaArcLength_arg_pos x).ne'
  have hpoly : HasDerivAt (fun y : ℝ ↦ 1 + 4 * y ^ 2) (8 * x) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have h2 : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 2) (4 * (2 * x)) x := h1.const_mul 4
    simpa [show (4 : ℝ) * (2 * x) = 8 * x by ring] using h2.const_add 1
  have hsqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + 4 * y ^ 2))
      ((1 / (2 * Real.sqrt (1 + 4 * x ^ 2))) * (8 * x)) x :=
    (Real.hasDerivAt_sqrt hrad_pos.ne').comp x hpoly
  have hterm1 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y * Real.sqrt (1 + 4 * y ^ 2))
      ((1 / 2 : ℝ) * Real.sqrt (1 + 4 * x ^ 2) +
        (1 / 2 : ℝ) * x * ((1 / (2 * Real.sqrt (1 + 4 * x ^ 2))) * (8 * x))) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y) (1 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
    exact hlin.mul hsqrt
  have harg : HasDerivAt (fun y : ℝ ↦ 2 * y + Real.sqrt (1 + 4 * y ^ 2))
      (2 + (1 / (2 * Real.sqrt (1 + 4 * x ^ 2))) * (8 * x)) x := by
    have h2x : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact h2x.add hsqrt
  have hlog : HasDerivAt (fun y : ℝ ↦ (1 / 4 : ℝ) * Real.log (2 * y + Real.sqrt (1 + 4 * y ^ 2)))
      ((1 / 4 : ℝ) * ((2 * x + Real.sqrt (1 + 4 * x ^ 2))⁻¹ *
        (2 + (1 / (2 * Real.sqrt (1 + 4 * x ^ 2))) * (8 * x)))) x :=
    ((Real.hasDerivAt_log harg_ne).comp x harg).const_mul (1 / 4 : ℝ)
  convert hterm1.add hlog using 1
  set s := Real.sqrt (1 + 4 * x ^ 2)
  have hs2 : s ^ 2 = 1 + 4 * x ^ 2 := Real.sq_sqrt hrad_pos.le
  field_simp [hs_ne, harg_ne]
  rw [← sub_eq_zero]
  calc s ^ 2 * 2 ^ 2 * 4 * (2 * x + s) -
        ((s ^ 2 * 2 + x ^ 2 * 8) * 4 * (2 * x + s) + 2 * (s * 2 ^ 2 + x * 8))
      = 8 * (s ^ 2 - (1 + 4 * x ^ 2)) * (2 * x + s) := by ring
    _ = 0 := by rw [hs2]; ring

theorem continuous_parabolaArcLength : Continuous parabolaArcLength :=
  Differentiable.continuous fun x ↦ (hasDerivAt_parabolaArcLength x).differentiableAt

/-- Fundamental theorem of calculus identity `∫₀ˣ √(1 + 4 z²) dz = s(x)`. -/
theorem integral_sqrt_one_add_four_sq_eq_parabolaArcLength (x : ℝ) :
    ∫ z in (0 : ℝ)..x, Real.sqrt (1 + 4 * z ^ 2) = parabolaArcLength x := by
  have hint : IntervalIntegrable (fun z : ℝ ↦ Real.sqrt (1 + 4 * z ^ 2)) volume 0 x :=
    (by fun_prop : Continuous fun z : ℝ ↦ Real.sqrt (1 + 4 * z ^ 2)).intervalIntegrable 0 x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ ↦ hasDerivAt_parabolaArcLength z) hint
  simpa [parabolaArcLength_zero] using hftc

/-- The signed parabolic arclength `s(x)` is strictly increasing on `ℝ`. -/
theorem strictMono_parabolaArcLength : StrictMono parabolaArcLength := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_parabolaArcLength x).deriv]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Lower bound `x ≤ s(x)` for `x ≥ 0`. -/
theorem le_parabolaArcLength_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ parabolaArcLength x := by
  rw [← integral_sqrt_one_add_four_sq_eq_parabolaArcLength]
  calc x = ∫ _ in (0 : ℝ)..x, (1 : ℝ) := by simp
    _ ≤ ∫ z in (0 : ℝ)..x, Real.sqrt (1 + 4 * z ^ 2) := by
      refine intervalIntegral.integral_mono_on hx (intervalIntegrable_const (μ := volume))
        ((by fun_prop : Continuous fun z : ℝ ↦ Real.sqrt (1 + 4 * z ^ 2)).intervalIntegrable 0 x)
        fun z _ ↦ ?_
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + 4 * z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)

theorem tendsto_parabolaArcLength_atTop : Tendsto parabolaArcLength atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact le_parabolaArcLength_of_nonneg hx

theorem tendsto_parabolaArcLength_atBot : Tendsto parabolaArcLength atBot atBot := by
  have hneg : Tendsto (fun x : ℝ ↦ -parabolaArcLength (-x)) atBot atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_parabolaArcLength_atTop.comp tendsto_neg_atBot_atTop)
  refine hneg.congr fun x ↦ ?_
  rw [parabolaArcLength_neg, neg_neg]

/-- The signed parabolic arclength `s : ℝ → ℝ` is surjective (hence globally invertible). -/
theorem surjective_parabolaArcLength : Function.Surjective parabolaArcLength := by
  intro y
  obtain ⟨a, ha⟩ := (tendsto_atBot.mp tendsto_parabolaArcLength_atBot y).exists
  obtain ⟨b, hb⟩ := (tendsto_atTop.mp tendsto_parabolaArcLength_atTop y).exists
  exact intermediate_value_univ a b continuous_parabolaArcLength ⟨ha, hb⟩

/-- The signed parabolic arclength `s : ℝ → ℝ` is bijective on `ℝ`. -/
theorem bijective_parabolaArcLength : Function.Bijective parabolaArcLength :=
  ⟨strictMono_parabolaArcLength.injective, surjective_parabolaArcLength⟩

/-- Exact one-dimensional overdamped Langevin committor between `a` and `b` for potential `V₀`
and inverse temperature `β`:
`q(x) = (∫_a^x exp(β V₀(t)) dt) / (∫_a^b exp(β V₀(t)) dt)`. -/
def exactCommittor1D (V₀ : ℝ → ℝ) (β a b x : ℝ) : ℝ :=
  (∫ t in a..x, Real.exp (β * V₀ t)) / (∫ t in a..b, Real.exp (β * V₀ t))

theorem exactCommittor1D_def (V₀ : ℝ → ℝ) (β a b : ℝ) :
    exactCommittor1D V₀ β a b = fun x ↦
      (∫ t in a..x, Real.exp (β * V₀ t)) / (∫ t in a..b, Real.exp (β * V₀ t)) := by
  ext x; rw [exactCommittor1D]

@[simp, grind =]
theorem exactCommittor1D_apply (V₀ : ℝ → ℝ) (β a b x : ℝ) :
    exactCommittor1D V₀ β a b x =
      (∫ t in a..x, Real.exp (β * V₀ t)) / (∫ t in a..b, Real.exp (β * V₀ t)) := by
  rw [exactCommittor1D]

/-- The normalizing denominator `∫_a^b exp(β V₀(t)) dt` is strictly positive whenever `a < b` and
`V₀` is continuous on `[a, b]`. -/
theorem exactCommittor1D_denom_pos {V₀ : ℝ → ℝ} {β a b : ℝ}
    (hV : ContinuousOn V₀ (Set.Icc a b)) (hab : a < b) :
    0 < ∫ t in a..b, Real.exp (β * V₀ t) := by
  refine intervalIntegral.integral_pos hab
    ((continuousOn_const.mul hV).rexp)
    (fun t _ ↦ (Real.exp_pos _).le)
    ⟨a, Set.left_mem_Icc.mpr hab.le, Real.exp_pos _⟩

/-- The normalizing denominator `∫_a^b exp(β V₀(t)) dt` is nonzero whenever `a ≠ b` and
`V₀` is continuous. -/
theorem exactCommittor1D_denom_ne_zero {V₀ : ℝ → ℝ} {β a b : ℝ}
    (hV : Continuous V₀) (hab : a ≠ b) :
    ∫ t in a..b, Real.exp (β * V₀ t) ≠ 0 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact (exactCommittor1D_denom_pos hV.continuousOn hlt).ne'
  · rw [intervalIntegral.integral_symm]
    exact neg_ne_zero.mpr (exactCommittor1D_denom_pos hV.continuousOn hgt).ne'

/-- Left Dirichlet boundary condition `q(a) = 0` when `a < b` and `V₀` is continuous on
`[a, b]`. -/
theorem exactCommittor1D_left {V₀ : ℝ → ℝ} {β a b : ℝ}
    (hV : ContinuousOn V₀ (Set.Icc a b)) (hab : a < b) :
    exactCommittor1D V₀ β a b a = 0 := by
  rw [exactCommittor1D_apply, div_eq_iff (exactCommittor1D_denom_pos hV hab).ne',
    intervalIntegral.integral_same, zero_mul]

/-- Right Dirichlet boundary condition `q(b) = 1` when `a < b` and `V₀` is continuous on
`[a, b]`. -/
theorem exactCommittor1D_right {V₀ : ℝ → ℝ} {β a b : ℝ}
    (hV : ContinuousOn V₀ (Set.Icc a b)) (hab : a < b) :
    exactCommittor1D V₀ β a b b = 1 := by
  rw [exactCommittor1D_apply, div_self (exactCommittor1D_denom_pos hV hab).ne']

/-- Strictly interior values `0 < q(x) < 1` for `x ∈ (a, b)`. -/
theorem exactCommittor1D_mem_Ioo {V₀ : ℝ → ℝ} {β a b x : ℝ}
    (hV : ContinuousOn V₀ (Set.Icc a b)) (hx : x ∈ Set.Ioo a b) :
    0 < exactCommittor1D V₀ β a b x ∧ exactCommittor1D V₀ β a b x < 1 := by
  have hab : a < b := hx.1.trans hx.2
  have hV_ax : ContinuousOn V₀ (Set.Icc a x) := hV.mono (Set.Icc_subset_Icc_right hx.2.le)
  have hV_xb : ContinuousOn V₀ (Set.Icc x b) := hV.mono (Set.Icc_subset_Icc_left hx.1.le)
  have hnum : 0 < ∫ t in a..x, Real.exp (β * V₀ t) := exactCommittor1D_denom_pos hV_ax hx.1
  have htail : 0 < ∫ t in x..b, Real.exp (β * V₀ t) := exactCommittor1D_denom_pos hV_xb hx.2
  have hden : 0 < ∫ t in a..b, Real.exp (β * V₀ t) := exactCommittor1D_denom_pos hV hab
  have hsplit : (∫ t in a..x, Real.exp (β * V₀ t)) + (∫ t in x..b, Real.exp (β * V₀ t)) =
      ∫ t in a..b, Real.exp (β * V₀ t) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((continuousOn_const.mul hV_ax).rexp.intervalIntegrable_of_Icc hx.1.le)
      ((continuousOn_const.mul hV_xb).rexp.intervalIntegrable_of_Icc hx.2.le)
  rw [exactCommittor1D_apply]
  refine ⟨div_pos hnum hden, (div_lt_one hden).mpr ?_⟩
  linarith

/-- First derivative of `exactCommittor1D`. -/
theorem hasDerivAt_exactCommittor1D {V₀ : ℝ → ℝ} {β a b : ℝ}
    (hV : Continuous V₀) (hab : a ≠ b) (x : ℝ) :
    HasDerivAt (exactCommittor1D V₀ β a b)
      (Real.exp (β * V₀ x) / (∫ t in a..b, Real.exp (β * V₀ t))) x := by
  rw [exactCommittor1D_def]
  have hcont : Continuous fun t : ℝ ↦ Real.exp (β * V₀ t) := (continuous_const.mul hV).rexp
  have hnum : HasDerivAt (fun u : ℝ ↦ ∫ t in a..u, Real.exp (β * V₀ t))
      (Real.exp (β * V₀ x)) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable a x)
      (hcont.stronglyMeasurable.stronglyMeasurableAtFilter) hcont.continuousAt
  have hden : (∫ t in a..b, Real.exp (β * V₀ t)) ≠ 0 :=
    exactCommittor1D_denom_ne_zero hV hab
  convert hnum.div (hasDerivAt_const x (∫ t in a..b, Real.exp (β * V₀ t))) hden using 1
  simp only [mul_zero, sub_zero, sq, mul_div_mul_right _ _ hden]

/-- Explicit formula for `deriv (exactCommittor1D V₀ β a b)`. -/
theorem deriv_exactCommittor1D {V₀ : ℝ → ℝ} {β a b : ℝ} (hV : Continuous V₀) (hab : a ≠ b) :
    deriv (exactCommittor1D V₀ β a b) =
      fun x ↦ Real.exp (β * V₀ x) / (∫ t in a..b, Real.exp (β * V₀ t)) := by
  ext x
  exact (hasDerivAt_exactCommittor1D hV hab x).deriv

/-- Second derivative of `exactCommittor1D` at any point where `V₀` is differentiable. -/
theorem hasDerivAt_deriv_exactCommittor1D {V₀ : ℝ → ℝ} {β a b x : ℝ}
    (hV_cont : Continuous V₀) (hab : a ≠ b) (hV_diff : DifferentiableAt ℝ V₀ x) :
    HasDerivAt (deriv (exactCommittor1D V₀ β a b))
      ((Real.exp (β * V₀ x) * (β * deriv V₀ x)) / (∫ t in a..b, Real.exp (β * V₀ t))) x := by
  rw [deriv_exactCommittor1D hV_cont hab]
  have hmul : HasDerivAt (fun u : ℝ ↦ β * V₀ u) (β * deriv V₀ x) x :=
    hV_diff.hasDerivAt.const_mul β
  exact (hmul.exp).div_const _

/-- The exact one-dimensional committor solves the backward Kolmogorov ODE
`β⁻¹ q''(x) - V₀'(x) q'(x) = 0` for any nonzero inverse temperature `β`. -/
theorem exactCommittor1D_solves_ode {V₀ : ℝ → ℝ} {β a b x : ℝ}
    (hV_cont : Continuous V₀) (hab : a ≠ b) (hV_diff : DifferentiableAt ℝ V₀ x) (hβ : β ≠ 0) :
    β⁻¹ * deriv (deriv (exactCommittor1D V₀ β a b)) x -
      deriv V₀ x * deriv (exactCommittor1D V₀ β a b) x = 0 := by
  rw [(hasDerivAt_deriv_exactCommittor1D hV_cont hab hV_diff).deriv,
    (hasDerivAt_exactCommittor1D hV_cont hab x).deriv]
  have hden : (∫ t in a..b, Real.exp (β * V₀ t)) ≠ 0 :=
    exactCommittor1D_denom_ne_zero hV_cont hab
  field_simp [hβ, hden]
  ring

private lemma innerSL_e0_apply (y : EuclideanSpace ℝ (Fin 1)) :
    innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) y = y 0 := by
  rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  simp

private lemma hasFDerivAt_lift1D {g : ℝ → ℝ} {g' : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hg : HasDerivAt g g' (x 0)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0))
      (g' • innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) x := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (innerSL ℝ e0) x := by
    have hclm := (innerSL ℝ e0).hasFDerivAt (x := x)
    exact hclm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (innerSL_e0_apply y).symm)
  exact hg.comp_hasFDerivAt x hcoord

private lemma gradient_lift1D {g : ℝ → ℝ} {g' : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hg : HasDerivAt g g' (x 0)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) x =
      EuclideanSpace.single (0 : Fin 1) g' := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) (g' • e0) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hasFDerivAt_lift1D hg using 1
    ext v
    rw [toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, inner_smul_left]
    simp [e0]
  rw [hgrad.gradient]
  ext i
  fin_cases i
  simp [e0]

private lemma hessianMatrix_lift1D_zero {g g' : ℝ → ℝ} {g'' : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)}
    (hg : ∀ u : ℝ, HasDerivAt g (g' u) u) (hg' : HasDerivAt g' g'' (x 0)) :
    hessianMatrix (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) x 0 0 = g'' := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hfderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) =
      fun y ↦ g' (y 0) • innerSL ℝ e0 := by
    ext y v
    rw [(hasFDerivAt_lift1D (hg (y 0))).fderiv]
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g' (y 0) • innerSL ℝ e0)
      ((g'' • innerSL ℝ e0).smulRight (innerSL ℝ e0)) x :=
    (hasFDerivAt_lift1D hg').smul_const (innerSL ℝ e0)
  rw [hessianMatrix_apply, hfderiv, h2.fderiv]
  change ((g'' • innerSL ℝ e0) e0) • (innerSL ℝ e0 e0) = g''
  simp [e0, innerSL_e0_apply]

/-- Bridge to the multidimensional generator `itoGenerator` in dimension `d = 1`: lifting
`exactCommittor1D V₀ β a b` to `EuclideanSpace ℝ (Fin 1)` yields a solution of
`ℒ q = 0` for the one-dimensional overdamped Langevin SDE `ds = -V₀'(s) dt + √(2 β⁻¹) dW`. -/
theorem itoGenerator_exactCommittor1D_eq_zero {V₀ : ℝ → ℝ} {β a b : ℝ}
    (hV_cont : Continuous V₀) (hab : a ≠ b) (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin 1)} (hV_diff : DifferentiableAt ℝ V₀ (x 0)) :
    itoGenerator (fun y : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single 0 (-deriv V₀ (y 0)))
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ Matrix.of fun (_ _ : Fin 1) ↦ Real.sqrt (2 * β⁻¹))
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ exactCommittor1D V₀ β a b (y 0)) x = 0 := by
  let q := exactCommittor1D V₀ β a b
  have hq1 : ∀ u : ℝ, HasDerivAt q (deriv q u) u := fun u ↦ by
    have h := hasDerivAt_exactCommittor1D (V₀ := V₀) (β := β) (a := a) (b := b) hV_cont hab u
    rwa [h.deriv]
  have hq2 : HasDerivAt (deriv q) (deriv (deriv q) (x 0)) (x 0) := by
    have h := hasDerivAt_deriv_exactCommittor1D (V₀ := V₀) (β := β) (a := a) (b := b)
      hV_cont hab hV_diff
    rwa [h.deriv]
  have hsingle : (EuclideanSpace.single (0 : Fin 1) (deriv q (x 0))) 0 = deriv q (x 0) := by simp
  rw [itoGenerator_apply, gradient_lift1D (hq1 (x 0)), EuclideanSpace.inner_single_left, hsingle]
  simp only [starRingEnd_apply, star_trivial]
  rw [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_one,
    diffTensor_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
    Matrix.of_apply, hessianMatrix_lift1D_zero hq1 hq2]
  have hsq : Real.sqrt (2 * β⁻¹) * Real.sqrt (2 * β⁻¹) = 2 * β⁻¹ :=
    Real.mul_self_sqrt (by positivity)
  rw [hsq]
  have hode := exactCommittor1D_solves_ode (a := a) (b := b) hV_cont hab hV_diff hβ.ne'
  linarith

/-- Non-vacuity instantiation on the Legoll–Lelièvre double-well potential `V₀(x) = (x² - 1)²`
at `β = 3` on `[-1/2, 1/2]`: the exact one-dimensional committor satisfies both Dirichlet boundary
conditions and solves `ℒ q = 0` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem legollLelievre_exactCommittor1D_spec (x : EuclideanSpace ℝ (Fin 1)) :
    let V₀ : ℝ → ℝ := fun z ↦ (z ^ 2 - 1) ^ 2
    exactCommittor1D V₀ 3 (-1 / 2) (1 / 2) (-1 / 2) = 0 ∧
      exactCommittor1D V₀ 3 (-1 / 2) (1 / 2) (1 / 2) = 1 ∧
      itoGenerator (fun y : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single 0 (-deriv V₀ (y 0)))
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦
          Matrix.of fun (_ _ : Fin 1) ↦ Real.sqrt (2 * (3 : ℝ)⁻¹))
        (fun y : EuclideanSpace ℝ (Fin 1) ↦
          exactCommittor1D V₀ 3 (-1 / 2) (1 / 2) (y 0)) x = 0 := by
  intro V₀
  have hV_cont : Continuous V₀ := by fun_prop
  have hV_diff : DifferentiableAt ℝ V₀ (x 0) := by fun_prop
  refine ⟨exactCommittor1D_left hV_cont.continuousOn (by norm_num),
    exactCommittor1D_right hV_cont.continuousOn (by norm_num),
    itoGenerator_exactCommittor1D_eq_zero hV_cont (by norm_num) (by norm_num) hV_diff⟩

/-! ### Boundary-enforcing neural-network ansatz and importance sampling -/

/-- Boundary-enforcing committor solution model
`q(x) = (1 - χ_A(x)) ((1 - χ_B(x)) net(x) + χ_B(x))`. -/
def boundaryAnsatz {E : Type*} (χA χB net : E → ℝ) (x : E) : ℝ :=
  (1 - χA x) * ((1 - χB x) * net x + χB x)

theorem boundaryAnsatz_def {E : Type*} (χA χB net : E → ℝ) :
    boundaryAnsatz χA χB net = fun x ↦ (1 - χA x) * ((1 - χB x) * net x + χB x) := by
  ext x; rw [boundaryAnsatz]

@[simp, grind =]
theorem boundaryAnsatz_apply {E : Type*} (χA χB net : E → ℝ) (x : E) :
    boundaryAnsatz χA χB net x = (1 - χA x) * ((1 - χB x) * net x + χB x) := by
  rw [boundaryAnsatz]

/-- Where `χ_A(x) = 1` (reactant boundary `∂A`), the ansatz vanishes identically. -/
theorem boundaryAnsatz_of_chiA_eq_one {E : Type*} {χA χB net : E → ℝ} {x : E}
    (hA : χA x = 1) : boundaryAnsatz χA χB net x = 0 := by
  simp [boundaryAnsatz_apply, hA]

/-- Where `χ_A(x) = 0` and `χ_B(x) = 1` (product boundary `∂B`), the ansatz equals `1`. -/
theorem boundaryAnsatz_of_chiA_zero_chiB_one {E : Type*} {χA χB net : E → ℝ} {x : E}
    (hA : χA x = 0) (hB : χB x = 1) : boundaryAnsatz χA χB net x = 1 := by
  simp [boundaryAnsatz_apply, hA, hB]

/-- Where both indicator approximations vanish, the ansatz reduces to `net(x)`. -/
theorem boundaryAnsatz_of_chiA_zero_chiB_zero {E : Type*} {χA χB net : E → ℝ} {x : E}
    (hA : χA x = 0) (hB : χB x = 0) : boundaryAnsatz χA χB net x = net x := by
  simp [boundaryAnsatz_apply, hA, hB]

/-- If `χ_A(x)`, `χ_B(x)`, and `net(x)` all lie in `[0, 1]`, then `boundaryAnsatz` takes values
in `[0, 1]`. -/
theorem boundaryAnsatz_mem_Icc {E : Type*} {χA χB net : E → ℝ} {x : E}
    (hA : χA x ∈ Set.Icc (0 : ℝ) 1) (hB : χB x ∈ Set.Icc (0 : ℝ) 1)
    (hnet : net x ∈ Set.Icc (0 : ℝ) 1) :
    boundaryAnsatz χA χB net x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [boundaryAnsatz_apply]
  have hu0 : 0 ≤ (1 - χB x) * net x + χB x := by nlinarith [hB.1, hB.2, hnet.1]
  have hu1 : (1 - χB x) * net x + χB x ≤ 1 := by nlinarith [hB.1, hB.2, hnet.2]
  exact ⟨by nlinarith [hA.1, hA.2, hu0], by nlinarith [hA.1, hA.2, hu0, hu1]⟩

/-- Almost-everywhere importance-sampling reweighting identity on a region `s`: changing reference
weight `w` to sampling density `ρ` that is `μ`-almost everywhere nonzero on `s` preserves the
expectation integral. -/
theorem importance_sampling_reweight_ae {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (s : Set E) (h w ρ : E → ℝ) (hρ : ∀ᵐ x ∂(μ.restrict s), ρ x ≠ 0) :
    ∫ x in s, h x * w x ∂μ = ∫ x in s, (h x * (w x / ρ x)) * ρ x ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [hρ] with x hx
  rw [mul_assoc, div_mul_cancel₀ _ hx]

/-- Importance-sampling reweighting identity on a measurable region `s` where the sampling density
`ρ` is pointwise nonzero on `s`. -/
theorem importance_sampling_reweight {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {s : Set E} (hs : MeasurableSet s) (h w ρ : E → ℝ) (hρ : ∀ x ∈ s, ρ x ≠ 0) :
    ∫ x in s, h x * w x ∂μ = ∫ x in s, (h x * (w x / ρ x)) * ρ x ∂μ :=
  importance_sampling_reweight_ae μ s h w ρ
    ((ae_restrict_mem hs).mono fun x hx ↦ hρ x hx)

end Papers.arxiv_2305_17112

end
end
