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

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Self-Interacting Markov Chains: Finite Probability Simplex, Canonical Law, and Model Assumptions

This module formalizes the finite-state probability measure and $\ell^1$ metric API, discrete-time
self-interacting Markov chain (SIMC) model, canonical path-space law, finite-prefix law uniqueness,
and model assumptions from Sections 1.2 and 2 of Amarjit Budhiraja, Adam Waterbury, and Pavlos
Zoubouloglou, *Large deviations for empirical measures of self-interacting Markov chains*
(`arXiv:2304.01384`). All results hold under standard Lean axioms.

## Main declarations and source correspondence

- `main.tex`, Section 1.2 (`\label{sec:not}`, lines 190–207):
  `probMass`, `probOfWeights`, `convexCombProb`, `probVec`, `probSimplex`, `probSimplexHomeomorph`,
  `isClosedEmbedding_probVec`, `borel_probabilityMeasure_eq`, `IsStrictlyPositiveProb`,
  `minProbMass`, `l1Norm`, `l1Dist`, `tendsto_iff_l1Dist_tendsto_zero`,
  `levyProkhorovDist_le_l1Dist`, `abs_sub_le_mul_l1Dist_of_lipschitz_levyProkhorov`, `fstProb`,
  `sndProb`, `marginal1Prob`–`marginal23Prob`, `kernelRowProb`, `semiDirectProb`.
- Section 2.1 (`\label{sec:modeldescription}`, `\eqref{eq:occmzr}`, lines 211–224):
  `IsSelfInteractingChain`, `simcPrefixPMF`, `simcCanonicalLaw`, `isSelfInteractingChain_canonical`,
  `map_prefix_eq_simcPrefixPMF_of_isSelfInteractingChain`,
  `map_empiricalMeasure_eq_of_isSelfInteractingChain`.
- Section 2.2, Assumptions `\label{assu:lip}` and `\label{ass1}` and Remark `\ref{rem:conditions1}`
  item 1 (lines 229–284): `HasKernelLipschitz`, `IsKernelLipschitz`, `IsAdjacencyMatrix`,
  `posSupport`, `IsCompatibleAdjacency`, `isCompatibleAdjacency_of_ones`, `IsKernelAffine`,
  `HasCommunicationStructure`, `HasPositiveFixedPoint`, `HasEmpiricalNondegeneracy`,
  `IsRegularSelfInteractingModel`, `IsKernelAffine.apply_eq_sum_dirac`,
  `IsKernelAffine.hasKernelLipschitz_card`, `IsKernelAffine.isKernelLipschitz`.

## Formalization Notes

- In `arXiv:2304.01384` (`main.tex`, Remark `\ref{rem:conditions1}`
  item 1, lines 283–284), affine linearity of $G : \mathcal{P}(\Delta^o) \to \mathcal{K}(\Delta^o)$
  (Assumption `\ref{ass1}`(1)) is stated to imply Assumption `\ref{assu:lip}` with $L_G = 1$. Since
  `\eqref{eq:246aaa}` sums $|G(m)_{x,y} - G(\tilde m)_{x,y}|$ over both $x, y \in \Delta^o$, each
  row $x$ contributes up to $\|m - \tilde m\|$, giving the sharp universal bound $L_G = |\Delta^o|$
  (`IsKernelAffine.hasKernelLipschitz_card`), hence `IsKernelLipschitz G`. On `Fin 2`,
  `counterexampleKernel` satisfies Assumption `\ref{ass1}` while $\sum_{x,y} |G(\delta_0)_{x,y} -
  G(\delta_1)_{x,y}| = 3 > 1 \cdot \|\delta_0 - \delta_1\| = 2$
  (`not_hasKernelLipschitz_one_counterexampleKernel`).
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2304_01384

/-! ### 1. Finite Probability Measures, Simplex Homeomorphism, and Borel Equality -/

section ProbMass

private theorem tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem continuous_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

section BasicProbMass

variable {S : Type*} [MeasurableSpace S]

/-- Singleton probability mass $m(\{x\}) \in [0, 1]$ assigned to a state $x \in S$. -/
noncomputable def probMass (m : ProbabilityMeasure S) (x : S) : ℝ := (m : Measure S).real {x}

theorem probMass_def (m : ProbabilityMeasure S) : probMass m = fun x ↦ (m : Measure S).real {x} :=
  rfl
@[simp] theorem probMass_nonneg (m : ProbabilityMeasure S) (x : S) : 0 ≤ probMass m x :=
  measureReal_nonneg
theorem probMass_le_one (m : ProbabilityMeasure S) (x : S) : probMass m x ≤ 1 :=
  (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
theorem ofReal_probMass (m : ProbabilityMeasure S) (x : S) :
    ENNReal.ofReal (probMass m x) = (m : Measure S) {x} :=
  ENNReal.ofReal_toReal (measure_ne_top (m : Measure S) {x})
theorem probMass_eq_zero_iff (m : ProbabilityMeasure S) (x : S) :
    probMass m x = 0 ↔ (m : Measure S) {x} = 0 :=
  (ENNReal.toReal_eq_zero_iff _).trans ⟨fun h ↦ h.resolve_right (measure_ne_top _ _), Or.inl⟩
theorem probMass_pos_iff (m : ProbabilityMeasure S) (x : S) :
    0 < probMass m x ↔ (m : Measure S) {x} ≠ 0 := by
  rw [(probMass_nonneg m x).lt_iff_ne', Ne, probMass_eq_zero_iff]

@[simp] theorem probMass_dirac [MeasurableSingletonClass S] (x y : S) :
    probMass (diracProba x) y = ({x} : Set S).indicator 1 y := by
  have hcoe : ((diracProba x : ProbabilityMeasure S) : Measure S) = Measure.dirac x := rfl
  rw [probMass, Measure.real, hcoe, Measure.dirac_apply' x (measurableSet_singleton y)]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [Set.mem_singleton_iff, hxy, Ne.symm hxy]

theorem probMass_dirac_self [MeasurableSingletonClass S] (x : S) :
    probMass (diracProba x) x = 1 := by simp
theorem probMass_dirac_of_ne [MeasurableSingletonClass S] {x y : S} (h : y ≠ x) :
    probMass (diracProba x) y = 0 := by simp [h]

theorem measure_eq_sum_ofReal_probMass [Finite S] [MeasurableSingletonClass S]
    (m : ProbabilityMeasure S) (A : Set S) :
    (m : Measure S) A = ∑ x ∈ A.toFinite.toFinset, ENNReal.ofReal (probMass m x) := by
  conv_lhs => rw [← A.toFinite.coe_toFinset, ← sum_measure_singleton (μ := (m : Measure S))]
  exact Finset.sum_congr rfl fun x _ ↦ (ofReal_probMass m x).symm

theorem measureReal_eq_sum_probMass [Finite S] [MeasurableSingletonClass S]
    (m : ProbabilityMeasure S) (A : Set S) :
    (m : Measure S).real A = ∑ x ∈ A.toFinite.toFinset, probMass m x := by
  rw [Measure.real, measure_eq_sum_ofReal_probMass,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_ofReal (probMass_nonneg m x)

@[simp] theorem sum_probMass [Fintype S] [MeasurableSingletonClass S]
    (m : ProbabilityMeasure S) : ∑ x : S, probMass m x = 1 := by
  simpa using (measureReal_eq_sum_probMass m Set.univ).symm.trans probReal_univ

/-- Two probability measures on a finite measurable-singleton space are equal when they assign the
same singleton mass to every state. -/
theorem ext_probMass [Finite S] [MeasurableSingletonClass S] {m₁ m₂ : ProbabilityMeasure S}
    (h : ∀ x : S, probMass m₁ x = probMass m₂ x) : m₁ = m₂ :=
  ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq m₁ m₂ fun A _ ↦ by
    simp_rw [measure_eq_sum_ofReal_probMass, h]

theorem integral_probMeasure_eq_sum [Fintype S] [MeasurableSingletonClass S]
    (m : ProbabilityMeasure S) (f : S → ℝ) :
    ∫ x, f x ∂(m : Measure S) = ∑ x : S, probMass m x * f x := by
  rw [integral_fintype Integrable.of_finite]; rfl

/-- Measurability into `ProbabilityMeasure S` on a finite measurable-singleton space is equivalent
to coordinatewise measurability of all singleton masses. -/
theorem measurable_iff_forall_probMass [Finite S] [MeasurableSingletonClass S] {α : Type*}
    [MeasurableSpace α] {f : α → ProbabilityMeasure S} :
    Measurable f ↔ ∀ x : S, Measurable (fun a ↦ probMass (f a) x) := by
  refine ⟨fun hf x ↦ ENNReal.measurable_toReal.comp
    ((Measure.measurable_coe (measurableSet_singleton x)).comp (measurable_subtype_coe.comp hf)),
    fun hf ↦ ?_⟩
  have hg : Measurable (fun a ↦ (f a : Measure S)) :=
    Measure.measurable_of_measurable_coe _ fun A _ ↦ by
      simp_rw [measure_eq_sum_ofReal_probMass]
      exact Finset.measurable_sum _ fun x _ ↦ ENNReal.measurable_ofReal.comp (hf x)
  exact Measurable.subtype_mk hg

/-- Probability measure on a finite measurable space constructed from nonnegative real weights
summing to $1$. -/
noncomputable def probOfWeights [Fintype S] (w : S → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hw1 : ∑ x, w x = 1) : ProbabilityMeasure S :=
  ⟨(PMF.ofFintype (fun x ↦ ENNReal.ofReal (w x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hw0 x), hw1, ENNReal.ofReal_one])).toMeasure,
    inferInstance⟩

@[simp] theorem probMass_probOfWeights [Fintype S] [MeasurableSingletonClass S] (w : S → ℝ)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) (x : S) :
    probMass (probOfWeights w hw0 hw1) x = w x := by
  rw [probMass, Measure.real, probOfWeights, ProbabilityMeasure.coe_mk,
    PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (hw0 x)]

@[simp] theorem probOfWeights_probMass [Fintype S] [MeasurableSingletonClass S]
    (m : ProbabilityMeasure S) :
    probOfWeights (probMass m) (probMass_nonneg m) (sum_probMass m) = m :=
  ext_probMass fun x ↦ probMass_probOfWeights _ _ _ x

/-- Convex combination $\kappa m_1 + (1 - \kappa) m_2$ of two probability measures for
$\kappa \in [0, 1]$. -/
noncomputable def convexCombProb (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (m₁ m₂ : ProbabilityMeasure S) : ProbabilityMeasure S :=
  ⟨ENNReal.ofReal κ • (m₁ : Measure S) + ENNReal.ofReal (1 - κ) • (m₂ : Measure S), ⟨by
    rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
      Pi.smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add hκ0 (sub_nonneg.mpr hκ1), add_sub_cancel, ENNReal.ofReal_one]⟩⟩

@[simp] theorem probMass_convexCombProb (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (m₁ m₂ : ProbabilityMeasure S) (x : S) :
    probMass (convexCombProb κ hκ0 hκ1 m₁ m₂) x =
      κ * probMass m₁ x + (1 - κ) * probMass m₂ x := by
  have hne₁ : (ENNReal.ofReal κ • (m₁ : Measure S)) {x} ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hne₂ : (ENNReal.ofReal (1 - κ) • (m₂ : Measure S)) {x} ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [probMass, Measure.real, convexCombProb, ProbabilityMeasure.coe_mk, FunLike.coe_add,
    Pi.add_apply, ENNReal.toReal_add hne₁ hne₂, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ0, ENNReal.toReal_ofReal (sub_nonneg.mpr hκ1)]
  rfl

@[simp] theorem convexCombProb_zero (m₁ m₂ : ProbabilityMeasure S) :
    convexCombProb 0 le_rfl zero_le_one m₁ m₂ = m₂ :=
  ProbabilityMeasure.toMeasure_injective (by simp [convexCombProb])
@[simp] theorem convexCombProb_one (m₁ m₂ : ProbabilityMeasure S) :
    convexCombProb 1 zero_le_one le_rfl m₁ m₂ = m₁ :=
  ProbabilityMeasure.toMeasure_injective (by simp [convexCombProb])
@[simp] theorem convexCombProb_self (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (m : ProbabilityMeasure S) : convexCombProb κ hκ0 hκ1 m m = m :=
  ProbabilityMeasure.toMeasure_injective (by
    rw [convexCombProb, ProbabilityMeasure.coe_mk, ← add_smul,
      ← ENNReal.ofReal_add hκ0 (sub_nonneg.mpr hκ1), add_sub_cancel, ENNReal.ofReal_one, one_smul])

/-- Coordinate vector embedding $m \mapsto (m(\{x\}))_{x \in S}$ into $\mathbb{R}^S$. -/
noncomputable def probVec (m : ProbabilityMeasure S) : S → ℝ := probMass m
theorem probVec_def (m : ProbabilityMeasure S) : probVec m = probMass m := rfl
@[simp] theorem probVec_apply (m : ProbabilityMeasure S) (x : S) : probVec m x = probMass m x := rfl
theorem probVec_injective [Finite S] [MeasurableSingletonClass S] :
    Function.Injective (probVec (S := S)) := fun _ _ h ↦ ext_probMass (congrFun h)

theorem empiricalMeasure_eq_empiricalMeasureOfFintype (ω : ℕ → S) (n : ℕ) :
    empiricalMeasure ω n = empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ ω i) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [empiricalMeasure_toMeasure, empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range
    (fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (ω i)) (n + 1)).symm

/-- Empirical probability mass at state $x$ for the first $n + 1$ observations of a path. -/
theorem probMass_empiricalMeasure [MeasurableSingletonClass S] (ω : ℕ → S) (n : ℕ) (x : S) :
    probMass (empiricalMeasure ω n) x =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), ({x} : Set S).indicator 1 (ω i) :=
  empiricalMeasure_apply_toReal (measurableSet_singleton x)

/-- Strictly positive probability measures $\mathcal{P}_+(S) = \{m \in \mathcal{P}(S) :
\forall x \in S,\; m(x) > 0\}$. -/
def IsStrictlyPositiveProb (m : ProbabilityMeasure S) : Prop := ∀ x : S, 0 < probMass m x
@[simp] theorem isStrictlyPositiveProb_iff (m : ProbabilityMeasure S) :
    IsStrictlyPositiveProb m ↔ ∀ x : S, 0 < probMass m x := Iff.rfl

/-- Minimum singleton probability mass $\min_{x \in S} m(\{x\})$ on a nonempty finite state space.
-/
noncomputable def minProbMass [Fintype S] [Nonempty S] (m : ProbabilityMeasure S) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (probMass m)
theorem minProbMass_def [Fintype S] [Nonempty S] (m : ProbabilityMeasure S) :
    minProbMass m = Finset.univ.inf' Finset.univ_nonempty (probMass m) := rfl
theorem minProbMass_le [Fintype S] [Nonempty S] (m : ProbabilityMeasure S) (x : S) :
    minProbMass m ≤ probMass m x := Finset.inf'_le _ (Finset.mem_univ x)
@[simp] theorem le_minProbMass_iff [Fintype S] [Nonempty S] {m : ProbabilityMeasure S} {c : ℝ} :
    c ≤ minProbMass m ↔ ∀ x : S, c ≤ probMass m x := by simp [minProbMass]
theorem minProbMass_nonneg [Fintype S] [Nonempty S] (m : ProbabilityMeasure S) :
    0 ≤ minProbMass m := le_minProbMass_iff.mpr (probMass_nonneg m)
theorem minProbMass_le_one [Fintype S] [Nonempty S] (m : ProbabilityMeasure S) :
    minProbMass m ≤ 1 :=
  let ⟨x⟩ := ‹Nonempty S›; (minProbMass_le m x).trans (probMass_le_one m x)
@[simp] theorem minProbMass_pos_iff [Fintype S] [Nonempty S] {m : ProbabilityMeasure S} :
    0 < minProbMass m ↔ IsStrictlyPositiveProb m := by simp [minProbMass, IsStrictlyPositiveProb]

end BasicProbMass

/-- Evaluation of singleton probability mass at a state in a discrete topological space is
continuous with respect to weak convergence of probability measures. -/
theorem continuous_probMass {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (x : S) :
    Continuous (fun m : ProbabilityMeasure S ↦ probMass m x) := by
  classical
  let ind : S →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨({x} : Set S).indicator 1, continuous_of_discreteTopology⟩
      1 (fun a b ↦ by by_cases ha : a = x <;> by_cases hb : b = x <;> simp [ha, hb])
  have heq : (fun m : ProbabilityMeasure S ↦ probMass m x) =
      fun m : ProbabilityMeasure S ↦ ∫ y, ind y ∂(m : Measure S) := funext fun m ↦ by
    change (m : Measure S).real {x} = ∫ y, ({x} : Set S).indicator (1 : S → ℝ) y ∂(m : Measure S)
    rw [integral_indicator_one (isOpen_discrete ({x} : Set S)).measurableSet]
  rw [heq]; exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction ind

/-- On a finite discrete Borel space, weak convergence of probability measures is equivalent to
pointwise convergence of singleton masses at every state. -/
theorem tendsto_iff_forall_probMass {S : Type*} [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure S} {μ : ProbabilityMeasure S} :
    Tendsto μs l (𝓝 μ) ↔
      ∀ x : S, Tendsto (fun i ↦ probMass (μs i) x) l (𝓝 (probMass μ x)) := by
  cases nonempty_fintype S
  refine ⟨fun h x ↦ (continuous_probMass x).continuousAt.tendsto.comp h, fun h ↦ ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f; simp_rw [integral_probMeasure_eq_sum]
  exact tendsto_sum_finset Finset.univ fun x _ ↦ (h x).mul_const (f x)

theorem continuous_probVec {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S] : Continuous (probVec (S := S)) :=
  continuous_pi continuous_probMass

/-- Coordinate probability simplex $\{w \in \mathbb{R}^S : (\forall x, 0 \le w_x) \wedge
\sum_x w_x = 1\}$. -/
def probSimplex (S : Type*) [Fintype S] : Set (S → ℝ) := {w | (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1}

theorem isClosed_probSimplex (S : Type*) [Fintype S] : IsClosed (probSimplex S) := by
  have heq : probSimplex S = (⋂ x : S, {w : S → ℝ | 0 ≤ w x}) ∩ {w : S → ℝ | ∑ x, w x = 1} := by
    ext w; simp [probSimplex]
  rw [heq]
  exact (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
    (isClosed_eq (continuous_sum_finset Finset.univ fun x _ ↦ continuous_apply x) continuous_const)

theorem isCompact_probSimplex (S : Type*) [Fintype S] : IsCompact (probSimplex S) :=
  (isCompact_univ_pi fun _ : S ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_probSimplex S) fun w hw x _ ↦
      ⟨hw.1 x, (Finset.single_le_sum (f := w) (fun y _ ↦ hw.1 y) (Finset.mem_univ x)).trans_eq hw.2⟩

theorem convex_probSimplex (S : Type*) [Fintype S] : Convex ℝ (probSimplex S) :=
  fun _ hu _ hv _ _ ha hb hab ↦
    ⟨fun x ↦ add_nonneg (mul_nonneg ha (hu.1 x)) (mul_nonneg hb (hv.1 x)), by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, hu.2, hv.2, hab]⟩

theorem probVec_mem_probSimplex {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (m : ProbabilityMeasure S) : probVec m ∈ probSimplex S :=
  ⟨probMass_nonneg m, sum_probMass m⟩

/-- The image of `ProbabilityMeasure S` under `probVec` is `probSimplex S`. -/
theorem range_probVec (S : Type*) [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] :
    Set.range (probVec (S := S)) = probSimplex S :=
  Set.ext fun w ↦ ⟨fun ⟨m, hm⟩ ↦ hm ▸ probVec_mem_probSimplex m,
    fun hw ↦ ⟨probOfWeights w hw.1 hw.2, funext (probMass_probOfWeights w hw.1 hw.2)⟩⟩

/-- Homeomorphism between `ProbabilityMeasure S` on a finite discrete Borel space and the
coordinate probability simplex `probSimplex S`. -/
noncomputable def probSimplexHomeomorph (S : Type*) [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] :
    ProbabilityMeasure S ≃ₜ probSimplex S where
  toFun m := ⟨probVec m, probVec_mem_probSimplex m⟩
  invFun w := probOfWeights w.1 w.2.1 w.2.2
  left_inv m := probOfWeights_probMass m
  right_inv w := Subtype.ext (funext (probMass_probOfWeights w.1 w.2.1 w.2.2))
  continuous_toFun := continuous_probVec.subtype_mk _
  continuous_invFun := ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr fun f ↦ by
    have heq : (fun w : probSimplex S ↦ ∫ x, f x ∂(probOfWeights w.1 w.2.1 w.2.2 : Measure S)) =
        fun w : probSimplex S ↦ ∑ x : S, w.1 x * f x := funext fun w ↦ by
      simp [integral_probMeasure_eq_sum]
    rw [heq]
    exact continuous_sum_finset Finset.univ fun x _ ↦
      ((continuous_apply x).comp continuous_subtype_val).mul continuous_const

/-- On a finite discrete Borel space, `probVec` is a closed topological embedding. -/
theorem isClosedEmbedding_probVec {S : Type*} [Finite S] [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [BorelSpace S] : Topology.IsClosedEmbedding (probVec (S := S)) := by
  cases nonempty_fintype S
  exact (isClosed_probSimplex S).isClosedEmbedding_subtypeVal.comp
    (probSimplexHomeomorph S).isClosedEmbedding

/-- On a finite discrete Borel space, `ProbabilityMeasure S` is compact. -/
theorem isCompact_univ_probabilityMeasure (S : Type*) [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] :
    IsCompact (Set.univ : Set (ProbabilityMeasure S)) := by
  cases nonempty_fintype S
  have : CompactSpace (probSimplex S) := isCompact_iff_compactSpace.mp (isCompact_probSimplex S)
  have : CompactSpace (ProbabilityMeasure S) := (probSimplexHomeomorph S).symm.compactSpace
  exact isCompact_univ

/-- Any continuous map from an opens-measurable space into `ProbabilityMeasure S` on a finite
discrete Borel space is measurable. -/
theorem Continuous.measurable_probabilityMeasure {S α : Type*} [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {f : α → ProbabilityMeasure S}
    (hf : Continuous f) : Measurable f :=
  measurable_iff_forall_probMass.mpr fun x ↦ ((continuous_probMass x).comp hf).measurable

/-- On a finite discrete Borel space, the Giry measurable space on `ProbabilityMeasure S`
coincides with the Borel $\sigma$-algebra of weak convergence. -/
theorem borel_probabilityMeasure_eq (S : Type*) [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] :
    borel (ProbabilityMeasure S) = (inferInstance : MeasurableSpace (ProbabilityMeasure S)) := by
  cases nonempty_fintype S
  refine le_antisymm (MeasurableSpace.generateFrom_le fun U hU ↦ ?_) fun A hA ↦ ?_
  · obtain ⟨V, hV, rfl⟩ := (probSimplexHomeomorph S).isInducing.isOpen_iff.mp hU
    exact (Measurable.subtype_mk (measurable_pi_iff.mpr fun x ↦
      (measurable_iff_forall_probMass.mp measurable_id) x)) hV.measurableSet
  · let mBorel : MeasurableSpace (ProbabilityMeasure S) := borel (ProbabilityMeasure S)
    exact (@Continuous.measurable_probabilityMeasure S (ProbabilityMeasure S) _ _ _ _ _ _ mBorel
      ⟨le_rfl⟩ id continuous_id) hA

end ProbMass

/-! ### 2. $\ell^1$ Norm, $\ell^1$ Distance on Probability Measures, and Metric Comparisons -/

section L1Metric

variable {S : Type*} [Fintype S]

/-- Finite $\ell^1$ norm $\|v\| = \sum_{x \in S} |v_x|$ on $\mathbb{R}^S$. -/
def l1Norm (v : S → ℝ) : ℝ := ∑ x : S, |v x|

theorem l1Norm_def (v : S → ℝ) : l1Norm v = ∑ x : S, |v x| := rfl
@[simp] theorem l1Norm_zero : l1Norm (0 : S → ℝ) = 0 := by simp [l1Norm]
theorem l1Norm_nonneg (v : S → ℝ) : 0 ≤ l1Norm v := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
@[simp] theorem l1Norm_neg (v : S → ℝ) : l1Norm (-v) = l1Norm v := by simp [l1Norm]

theorem l1Norm_add_le (u v : S → ℝ) : l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  rw [l1Norm, l1Norm, l1Norm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ ↦ abs_add_le (u x) (v x)

theorem l1Norm_smul (c : ℝ) (v : S → ℝ) : l1Norm (c • v) = |c| * l1Norm v := by
  simp [l1Norm, abs_mul, Finset.mul_sum]

theorem abs_apply_le_l1Norm (v : S → ℝ) (x : S) : |v x| ≤ l1Norm v :=
  Finset.single_le_sum (f := fun z ↦ |v z|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)

theorem norm_le_l1Norm (v : S → ℝ) : ‖v‖ ≤ l1Norm v :=
  (pi_norm_le_iff_of_nonneg (l1Norm_nonneg v)).mpr fun x ↦ abs_apply_le_l1Norm v x

theorem l1Norm_le_card_mul_norm (v : S → ℝ) : l1Norm v ≤ (Fintype.card S : ℝ) * ‖v‖ :=
  (Finset.sum_le_sum fun x _ ↦ norm_le_pi_norm v x).trans_eq (by simp)

@[simp] theorem l1Norm_eq_zero_iff {v : S → ℝ} : l1Norm v = 0 ↔ v = 0 := by
  rw [l1Norm, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]; simp [funext_iff]

/-- Total-variation $\ell^1$ distance $\|m_1 - m_2\| = \sum_{x \in S} |m_1(x) - m_2(x)|$ between
probability measures on a finite state space $S$. -/
noncomputable def l1Dist [MeasurableSpace S] (m₁ m₂ : ProbabilityMeasure S) : ℝ :=
  l1Norm (probVec m₁ - probVec m₂)

theorem l1Dist_def [MeasurableSpace S] (m₁ m₂ : ProbabilityMeasure S) :
    l1Dist m₁ m₂ = l1Norm (probVec m₁ - probVec m₂) := rfl

theorem l1Dist_eq_sum [MeasurableSpace S] (m₁ m₂ : ProbabilityMeasure S) :
    l1Dist m₁ m₂ = ∑ x : S, |probMass m₁ x - probMass m₂ x| := rfl

@[simp] theorem l1Dist_self [MeasurableSpace S] (m : ProbabilityMeasure S) : l1Dist m m = 0 := by
  simp [l1Dist]

theorem l1Dist_comm [MeasurableSpace S] (m₁ m₂ : ProbabilityMeasure S) :
    l1Dist m₁ m₂ = l1Dist m₂ m₁ := by simp_rw [l1Dist_eq_sum, abs_sub_comm]

@[simp] theorem l1Dist_nonneg [MeasurableSpace S] (m₁ m₂ : ProbabilityMeasure S) :
    0 ≤ l1Dist m₁ m₂ := l1Norm_nonneg _

theorem l1Dist_triangle [MeasurableSpace S] (m₁ m₂ m₃ : ProbabilityMeasure S) :
    l1Dist m₁ m₃ ≤ l1Dist m₁ m₂ + l1Dist m₂ m₃ := by
  rw [l1Dist, ← sub_add_sub_cancel (probVec m₁) (probVec m₂) (probVec m₃)]
  exact l1Norm_add_le _ _

@[simp] theorem l1Dist_eq_zero_iff [MeasurableSpace S] [MeasurableSingletonClass S]
    {m₁ m₂ : ProbabilityMeasure S} : l1Dist m₁ m₂ = 0 ↔ m₁ = m₂ := by
  rw [l1Dist, l1Norm_eq_zero_iff, sub_eq_zero, probVec_injective.eq_iff]

theorem abs_probMass_sub_le_l1Dist [MeasurableSpace S] (m₁ m₂ : ProbabilityMeasure S) (x : S) :
    |probMass m₁ x - probMass m₂ x| ≤ l1Dist m₁ m₂ :=
  abs_apply_le_l1Norm (probVec m₁ - probVec m₂) x

theorem l1Dist_le_two [MeasurableSpace S] [MeasurableSingletonClass S]
    (m₁ m₂ : ProbabilityMeasure S) : l1Dist m₁ m₂ ≤ 2 := by
  rw [l1Dist_eq_sum]
  exact (Finset.sum_le_sum fun x _ ↦ (abs_sub _ _).trans
    (by rw [abs_of_nonneg (probMass_nonneg m₁ x), abs_of_nonneg (probMass_nonneg m₂ x)])).trans_eq
    (by rw [Finset.sum_add_distrib, sum_probMass, sum_probMass]; norm_num)

/-- Weak convergence on `ProbabilityMeasure S` for a finite discrete Borel space is equivalent to
convergence to zero in `l1Dist`. -/
theorem tendsto_iff_l1Dist_tendsto_zero [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [BorelSpace S] {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure S}
    {μ : ProbabilityMeasure S} :
    Tendsto μs l (𝓝 μ) ↔ Tendsto (fun i ↦ l1Dist (μs i) μ) l (𝓝 0) := by
  rw [tendsto_iff_forall_probMass]
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · rw [show (0 : ℝ) = ∑ _x : S, (0 : ℝ) by simp]
    exact tendsto_sum_finset Finset.univ fun x _ ↦
      by simpa using ((h x).sub_const (probMass μ x)).abs
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun i ↦ abs_probMass_sub_le_l1Dist (μs i) μ x) h

/-- Any real-valued function on `ProbabilityMeasure S` that is Lipschitz with respect to `l1Dist`
is continuous in the weak topology. -/
theorem continuous_of_l1Dist_lipschitz [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [BorelSpace S] {F : ProbabilityMeasure S → ℝ} {L : ℝ}
    (hL : ∀ m₁ m₂ : ProbabilityMeasure S, |F m₁ - F m₂| ≤ L * l1Dist m₁ m₂) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro μ; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun m ↦ (hL m μ).trans
    (mul_le_mul_of_nonneg_right (le_max_left L 0) (l1Dist_nonneg m μ))) ?_
  simpa using (tendsto_iff_l1Dist_tendsto_zero.mp tendsto_id).const_mul (max L 0)

theorem dist_probSimplexHomeomorph_le_l1Dist [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [BorelSpace S] (m₁ m₂ : ProbabilityMeasure S) :
    dist (probSimplexHomeomorph S m₁) (probSimplexHomeomorph S m₂) ≤ l1Dist m₁ m₂ :=
  norm_le_l1Norm (probVec m₁ - probVec m₂)

theorem l1Dist_le_card_mul_dist_probSimplexHomeomorph [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [BorelSpace S] (m₁ m₂ : ProbabilityMeasure S) :
    l1Dist m₁ m₂ ≤
      (Fintype.card S : ℝ) * dist (probSimplexHomeomorph S m₁) (probSimplexHomeomorph S m₂) :=
  l1Norm_le_card_mul_norm (probVec m₁ - probVec m₂)

/-- On any finite pseudo-emetric opens-measurable singleton space, the Lévy–Prokhorov distance
between two probability measures is bounded above by their $\ell^1$ distance. -/
theorem levyProkhorovDist_le_l1Dist [PseudoEMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] [MeasurableSingletonClass S] (μ ν : ProbabilityMeasure S) :
    levyProkhorovDist (μ : Measure S) (ν : Measure S) ≤ l1Dist μ ν := by
  refine levyProkhorovDist_le_of_forall_le (μ : Measure S) (ν : Measure S) (l1Dist_nonneg μ ν)
    fun ε B hε _ ↦ ?_
  have hε_pos : 0 < ε := (l1Dist_nonneg μ ν).trans_lt hε
  have hdiff : (μ : Measure S).real B ≤ (ν : Measure S).real B + ε := by
    have hsub : (μ : Measure S).real B - (ν : Measure S).real B ≤ l1Dist μ ν := by
      rw [measureReal_eq_sum_probMass μ B, measureReal_eq_sum_probMass ν B,
        ← Finset.sum_sub_distrib]
      exact (Finset.sum_le_sum fun x _ ↦ le_abs_self _).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
    linarith
  calc (μ : Measure S) B = ENNReal.ofReal ((μ : Measure S).real B) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal ((ν : Measure S).real B + ε) := ENNReal.ofReal_le_ofReal hdiff
    _ = (ν : Measure S) B + ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_add measureReal_nonneg hε_pos.le, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ (ν : Measure S) (Metric.thickening ε B) + ENNReal.ofReal ε :=
        add_le_add_left (measure_mono (Metric.self_subset_thickening hε_pos B)) _

/-- Any function on `LevyProkhorov (ProbabilityMeasure S)` that is $K$-Lipschitz with respect to
the Lévy–Prokhorov distance is $K$-Lipschitz on `ProbabilityMeasure S` with respect to `l1Dist`. -/
theorem abs_sub_le_mul_l1Dist_of_lipschitz_levyProkhorov [PseudoEMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableSingletonClass S]
    {F : LevyProkhorov (ProbabilityMeasure S) → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    (m₁ m₂ : ProbabilityMeasure S) :
    |F (LevyProkhorov.ofMeasure m₁) - F (LevyProkhorov.ofMeasure m₂)| ≤
      (K : ℝ) * l1Dist m₁ m₂ := by
  have hdist := lipschitzWith_iff_dist_le_mul.mp hF
    (LevyProkhorov.ofMeasure m₁) (LevyProkhorov.ofMeasure m₂)
  rw [Real.dist_eq, LevyProkhorov.dist_probabilityMeasure_def] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_left (levyProkhorovDist_le_l1Dist m₁ m₂) K.2)

end L1Metric

/-! ### 3. Product Marginals, Kernel Row Measures, and Semidirect Products -/

section MarginalsAndKernels

section PairMarginals

variable {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]

/-- First marginal $\gamma_{(1)} \in \mathcal{P}(S_1)$ of a probability measure on
$S_1 \times S_2$. -/
noncomputable def fstProb (γ : ProbabilityMeasure (S₁ × S₂)) : ProbabilityMeasure S₁ :=
  ⟨(γ : Measure (S₁ × S₂)).map Prod.fst,
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance⟩

/-- Second marginal $\gamma_{(2)} \in \mathcal{P}(S_2)$ of a probability measure on
$S_1 \times S_2$. -/
noncomputable def sndProb (γ : ProbabilityMeasure (S₁ × S₂)) : ProbabilityMeasure S₂ :=
  ⟨(γ : Measure (S₁ × S₂)).map Prod.snd,
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance⟩

@[simp] theorem probMass_fstProb [Finite S₁] [Fintype S₂] [MeasurableSingletonClass S₁]
    [MeasurableSingletonClass S₂] (γ : ProbabilityMeasure (S₁ × S₂)) (x : S₁) :
    probMass (fstProb γ) x = ∑ y : S₂, probMass γ (x, y) := by
  rw [probMass, fstProb, ProbabilityMeasure.coe_mk,
    map_measureReal_apply measurable_fst (measurableSet_singleton x), measureReal_eq_sum_probMass]
  have hfin : (Prod.fst ⁻¹' ({x} : Set S₁) : Set (S₁ × S₂)).toFinite.toFinset =
      Finset.univ.map ⟨fun y : S₂ ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨a, b⟩; refine ⟨fun h ↦ Finset.mem_map.mpr ⟨b, Finset.mem_univ b,
      Prod.ext (by simpa using h : a = x).symm rfl⟩, fun h ↦ ?_⟩
    rcases Finset.mem_map.mp h with ⟨_, _, hc⟩; simp [(Prod.mk.inj hc).1]
  rw [hfin, Finset.sum_map]; rfl

@[simp] theorem probMass_sndProb [Fintype S₁] [Finite S₂] [MeasurableSingletonClass S₁]
    [MeasurableSingletonClass S₂] (γ : ProbabilityMeasure (S₁ × S₂)) (y : S₂) :
    probMass (sndProb γ) y = ∑ x : S₁, probMass γ (x, y) := by
  rw [probMass, sndProb, ProbabilityMeasure.coe_mk,
    map_measureReal_apply measurable_snd (measurableSet_singleton y), measureReal_eq_sum_probMass]
  have hfin : (Prod.snd ⁻¹' ({y} : Set S₂) : Set (S₁ × S₂)).toFinite.toFinset =
      Finset.univ.map ⟨fun x : S₁ ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
    ext ⟨a, b⟩; refine ⟨fun h ↦ Finset.mem_map.mpr ⟨a, Finset.mem_univ a,
      Prod.ext rfl (by simpa using h : b = y).symm⟩, fun h ↦ ?_⟩
    rcases Finset.mem_map.mp h with ⟨_, _, hc⟩; simp [(Prod.mk.inj hc).2]
  rw [hfin, Finset.sum_map]; rfl

theorem measurable_fstProb : Measurable (fstProb (S₁ := S₁) (S₂ := S₂)) :=
  Measurable.subtype_mk ((Measure.measurable_map Prod.fst measurable_fst).comp
    measurable_subtype_coe)

theorem measurable_sndProb : Measurable (sndProb (S₁ := S₁) (S₂ := S₂)) :=
  Measurable.subtype_mk ((Measure.measurable_map Prod.snd measurable_snd).comp
    measurable_subtype_coe)

theorem l1Dist_fstProb_le [Fintype S₁] [Fintype S₂] [MeasurableSingletonClass S₁]
    [MeasurableSingletonClass S₂] (γ₁ γ₂ : ProbabilityMeasure (S₁ × S₂)) :
    l1Dist (fstProb γ₁) (fstProb γ₂) ≤ l1Dist γ₁ γ₂ := by
  simp only [l1Dist_eq_sum, probMass_fstProb, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _

theorem l1Dist_sndProb_le [Fintype S₁] [Fintype S₂] [MeasurableSingletonClass S₁]
    [MeasurableSingletonClass S₂] (γ₁ γ₂ : ProbabilityMeasure (S₁ × S₂)) :
    l1Dist (sndProb γ₁) (sndProb γ₂) ≤ l1Dist γ₁ γ₂ := by
  simp only [l1Dist_eq_sum, probMass_sndProb, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  exact (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans_eq Finset.sum_comm

end PairMarginals

theorem continuous_fstProb {S₁ S₂ : Type*} [TopologicalSpace S₁] [TopologicalSpace S₂]
    [MeasurableSpace S₁] [BorelSpace S₁] [MeasurableSpace S₂] [OpensMeasurableSpace (S₁ × S₂)] :
    Continuous (fstProb (S₁ := S₁) (S₂ := S₂)) := ProbabilityMeasure.continuous_map continuous_fst

theorem continuous_sndProb {S₁ S₂ : Type*} [TopologicalSpace S₁] [TopologicalSpace S₂]
    [MeasurableSpace S₁] [MeasurableSpace S₂] [BorelSpace S₂] [OpensMeasurableSpace (S₁ × S₂)] :
    Continuous (sndProb (S₁ := S₁) (S₂ := S₂)) := ProbabilityMeasure.continuous_map continuous_snd

section TripleMarginals

variable {S₁ S₂ S₃ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂] [MeasurableSpace S₃]

/-- First coordinate marginal $\eta_{(1)}$ of a probability measure on $S_1 \times S_2 \times S_3$.
-/
noncomputable def marginal1Prob (η : ProbabilityMeasure (S₁ × S₂ × S₃)) : ProbabilityMeasure S₁ :=
  fstProb η

/-- Second coordinate marginal $\eta_{(2)}$ of a probability measure on
$S_1 \times S_2 \times S_3$. -/
noncomputable def marginal2Prob (η : ProbabilityMeasure (S₁ × S₂ × S₃)) : ProbabilityMeasure S₂ :=
  fstProb (sndProb η)

/-- Third coordinate marginal $\eta_{(3)}$ of a probability measure on
$S_1 \times S_2 \times S_3$. -/
noncomputable def marginal3Prob (η : ProbabilityMeasure (S₁ × S₂ × S₃)) : ProbabilityMeasure S₃ :=
  sndProb (sndProb η)

/-- Joint $(1, 2)$-marginal $\eta_{(1, 2)}$ of a probability measure on
$S_1 \times S_2 \times S_3$. -/
noncomputable def marginal12Prob (η : ProbabilityMeasure (S₁ × S₂ × S₃)) :
    ProbabilityMeasure (S₁ × S₂) :=
  ⟨(η : Measure (S₁ × S₂ × S₃)).map (fun p ↦ (p.1, p.2.1)),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).aemeasurable).mpr inferInstance⟩

/-- Joint $(1, 3)$-marginal $\eta_{(1, 3)}$ of a probability measure on
$S_1 \times S_2 \times S_3$. -/
noncomputable def marginal13Prob (η : ProbabilityMeasure (S₁ × S₂ × S₃)) :
    ProbabilityMeasure (S₁ × S₃) :=
  ⟨(η : Measure (S₁ × S₂ × S₃)).map (fun p ↦ (p.1, p.2.2)),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).aemeasurable).mpr inferInstance⟩

/-- Joint $(2, 3)$-marginal $\eta_{(2, 3)}$ of a probability measure on
$S_1 \times S_2 \times S_3$. -/
noncomputable def marginal23Prob (η : ProbabilityMeasure (S₁ × S₂ × S₃)) :
    ProbabilityMeasure (S₂ × S₃) := sndProb η

@[simp] theorem probMass_marginal12Prob [Finite S₁] [Finite S₂] [Fintype S₃]
    [MeasurableSingletonClass S₁] [MeasurableSingletonClass S₂] [MeasurableSingletonClass S₃]
    (η : ProbabilityMeasure (S₁ × S₂ × S₃)) (p : S₁ × S₂) :
    probMass (marginal12Prob η) p = ∑ z : S₃, probMass η (p.1, p.2, z) := by
  have hm : Measurable (fun q : S₁ × S₂ × S₃ ↦ (q.1, q.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  rw [probMass, marginal12Prob, ProbabilityMeasure.coe_mk,
    map_measureReal_apply hm (measurableSet_singleton p), measureReal_eq_sum_probMass]
  have hfin : ((fun q : S₁ × S₂ × S₃ ↦ (q.1, q.2.1)) ⁻¹' {p}).toFinite.toFinset =
      Finset.univ.map ⟨fun z : S₃ ↦ (p.1, p.2, z),
        fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2⟩ := by
    ext ⟨a, b, c⟩; refine ⟨fun h ↦ Finset.mem_map.mpr ⟨c, Finset.mem_univ c,
      Prod.ext (congrArg Prod.fst (by simpa using h : (a, b) = p)).symm
        (Prod.ext (congrArg Prod.snd (by simpa using h : (a, b) = p)).symm rfl)⟩, fun h ↦ ?_⟩
    rcases Finset.mem_map.mp h with ⟨_, _, hd⟩; rcases p with ⟨x, y⟩
    simp [((Prod.mk.inj hd).1).symm, ((Prod.mk.inj (Prod.mk.inj hd).2).1).symm]
  rw [hfin, Finset.sum_map]; rfl

@[simp] theorem probMass_marginal13Prob [Finite S₁] [Fintype S₂] [Finite S₃]
    [MeasurableSingletonClass S₁] [MeasurableSingletonClass S₂] [MeasurableSingletonClass S₃]
    (η : ProbabilityMeasure (S₁ × S₂ × S₃)) (p : S₁ × S₃) :
    probMass (marginal13Prob η) p = ∑ y : S₂, probMass η (p.1, y, p.2) := by
  have hm : Measurable (fun q : S₁ × S₂ × S₃ ↦ (q.1, q.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  rw [probMass, marginal13Prob, ProbabilityMeasure.coe_mk,
    map_measureReal_apply hm (measurableSet_singleton p), measureReal_eq_sum_probMass]
  have hfin : ((fun q : S₁ × S₂ × S₃ ↦ (q.1, q.2.2)) ⁻¹' {p}).toFinite.toFinset =
      Finset.univ.map ⟨fun y : S₂ ↦ (p.1, y, p.2),
        fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1⟩ := by
    ext ⟨a, b, c⟩; refine ⟨fun h ↦ Finset.mem_map.mpr ⟨b, Finset.mem_univ b,
      Prod.ext (congrArg Prod.fst (by simpa using h : (a, c) = p)).symm
        (Prod.ext rfl (congrArg Prod.snd (by simpa using h : (a, c) = p)).symm)⟩, fun h ↦ ?_⟩
    rcases Finset.mem_map.mp h with ⟨_, _, hd⟩; rcases p with ⟨x, z⟩
    simp [((Prod.mk.inj hd).1).symm, ((Prod.mk.inj (Prod.mk.inj hd).2).2).symm]
  rw [hfin, Finset.sum_map]; rfl

end TripleMarginals

section KernelMeasures

variable {S : Type*} [Fintype S] [MeasurableSpace S]

/-- Row probability distribution $K(x, \cdot) \in \mathcal{P}(S)$ associated with a row-stochastic
transition matrix $K$ at state $x \in S$. -/
noncomputable def kernelRowProb (K : Matrix S S ℝ) (hK : IsStochasticMatrix K) (x : S) :
    ProbabilityMeasure S := probOfWeights (K x) (hK.nonneg x) (hK.row_sum x)

@[simp] theorem probMass_kernelRowProb [MeasurableSingletonClass S] (K : Matrix S S ℝ)
    (hK : IsStochasticMatrix K) (x y : S) : probMass (kernelRowProb K hK x) y = K x y :=
  probMass_probOfWeights (K x) (hK.nonneg x) (hK.row_sum x) y

/-- Semidirect product probability measure $m \otimes K \in \mathcal{P}(S \times S)$ assigning mass
$m(x) K(x, y)$ to each pair $(x, y) \in S \times S$. -/
noncomputable def semiDirectProb [MeasurableSingletonClass S] (m : ProbabilityMeasure S)
    (K : Matrix S S ℝ) (hK : IsStochasticMatrix K) : ProbabilityMeasure (S × S) :=
  probOfWeights (fun p : S × S ↦ probMass m p.1 * K p.1 p.2)
    (fun p ↦ mul_nonneg (probMass_nonneg m p.1) (hK.nonneg p.1 p.2))
    (by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hK.row_sum, mul_one, sum_probMass])

@[simp] theorem probMass_semiDirectProb [MeasurableSingletonClass S] (m : ProbabilityMeasure S)
    (K : Matrix S S ℝ) (hK : IsStochasticMatrix K) (p : S × S) :
    probMass (semiDirectProb m K hK) p = probMass m p.1 * K p.1 p.2 :=
  probMass_probOfWeights _ _ _ p

@[simp] theorem fstProb_semiDirectProb [MeasurableSingletonClass S] (m : ProbabilityMeasure S)
    (K : Matrix S S ℝ) (hK : IsStochasticMatrix K) : fstProb (semiDirectProb m K hK) = m :=
  ext_probMass fun x ↦ by
    rw [probMass_fstProb]; simp_rw [probMass_semiDirectProb, ← Finset.mul_sum, hK.row_sum, mul_one]

theorem probMass_sndProb_semiDirectProb [MeasurableSingletonClass S]
    (m : ProbabilityMeasure S) (K : Matrix S S ℝ) (hK : IsStochasticMatrix K) (y : S) :
    probMass (sndProb (semiDirectProb m K hK)) y = ∑ x : S, probMass m x * K x y := by simp

end KernelMeasures
end MarginalsAndKernels

/-! ### 4. Self-Interacting Markov Chain Model, Canonical Law, and Prefix Uniqueness -/

section ChainAndCanonicalLaw

/-- A discrete-time stochastic process $(X_n)_{n \in \mathbb{N}}$ on $(\Omega, \mathcal{F}, P)$ is
a self-interacting Markov chain started at $x_0 \in S$ with transition operator
$G : \mathcal{P}(S) \to \mathbb{R}^{S \times S}$ if $X_0 = x_0$ $P$-a.s., each $X_n$ is
measurable, and for every $n \in \mathbb{N}$, $y \in S$, and $\sigma(X_0, \ldots, X_n)$-measurable
event $B$, $P(B \cap \{X_{n+1} = y\}) = \int_B G(L^{n+1})(X_n, y)\,dP$. -/
structure IsSelfInteractingChain {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (x₀ : S) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → S) : Prop where
  /-- Every coordinate $X_n$ is measurable. -/
  measurable_step : ∀ n : ℕ, Measurable (X n)
  /-- Almost-sure deterministic initial state $X_0 = x_0$. -/
  init_ae : ∀ᵐ ω ∂P, X 0 ω = x₀
  /-- One-step conditional transition law given $\sigma(X_0, \ldots, X_n)$. -/
  condProb_step : ∀ (n : ℕ) (y : S) (B : Set Ω),
    MeasurableSet[MeasurableSpace.comap (fun ω (i : Fin (n + 1)) ↦ X i ω) inferInstance] B →
    P.real (B ∩ {ω | X (n + 1) ω = y}) =
      ∫ ω in B, G (empiricalMeasure (fun i ↦ X i ω) n) (X n ω) y ∂P

theorem isSelfInteractingChain_iff {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (x₀ : S) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → S) :
    IsSelfInteractingChain G x₀ P X ↔
      (∀ n : ℕ, Measurable (X n)) ∧ (∀ᵐ ω ∂P, X 0 ω = x₀) ∧
      ∀ (n : ℕ) (y : S) (B : Set Ω),
        MeasurableSet[MeasurableSpace.comap (fun ω (i : Fin (n + 1)) ↦ X i ω) inferInstance] B →
        P.real (B ∩ {ω | X (n + 1) ω = y}) =
          ∫ ω in B, G (empiricalMeasure (fun i ↦ X i ω) n) (X n ω) y ∂P :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

section PrefixPMF
variable {S : Type*} [Fintype S] [MeasurableSpace S]

/-- Explicit finite-prefix probability mass function on $S^{n+1}$ generated recursively by
$(G, x_0)$. -/
noncomputable def simcPrefixPMF (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) : ∀ n : ℕ, PMF (Fin (n + 1) → S)
  | 0 => PMF.pure (fun _ : Fin 1 ↦ x₀)
  | n + 1 => (simcPrefixPMF G hG x₀ n).bind fun u ↦
      (PMF.ofFintype (fun y ↦ ENNReal.ofReal (G (empiricalMeasureOfFintype u) (u (Fin.last n)) y))
        (by rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ (hG _).nonneg _ y),
              (hG _).row_sum, ENNReal.ofReal_one])).map (Fin.snoc (α := fun _ ↦ S) u)

@[simp] theorem simcPrefixPMF_zero (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) :
    simcPrefixPMF G hG x₀ 0 = PMF.pure (fun _ : Fin 1 ↦ x₀) := rfl

theorem simcPrefixPMF_succ_apply_snoc (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) (n : ℕ) (u : Fin (n + 1) → S) (y : S) :
    simcPrefixPMF G hG x₀ (n + 1) (Fin.snoc (α := fun _ ↦ S) u y) =
      simcPrefixPMF G hG x₀ n u *
        ENNReal.ofReal (G (empiricalMeasureOfFintype u) (u (Fin.last n)) y) := by
  classical
  rw [simcPrefixPMF, PMF.bind_apply, tsum_fintype]
  have hterm : ∀ v : Fin (n + 1) → S,
      simcPrefixPMF G hG x₀ n v *
        ((PMF.ofFintype
          (fun z ↦ ENNReal.ofReal (G (empiricalMeasureOfFintype v) (v (Fin.last n)) z))
          (by rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ (hG _).nonneg _ z),
                (hG _).row_sum, ENNReal.ofReal_one])).map
          (Fin.snoc (α := fun _ ↦ S) v)) (Fin.snoc (α := fun _ ↦ S) u y) =
      if v = u then simcPrefixPMF G hG x₀ n u *
        ENNReal.ofReal (G (empiricalMeasureOfFintype u) (u (Fin.last n)) y) else 0 := fun v ↦ by
    rw [PMF.map_apply, tsum_fintype]; simp only [PMF.ofFintype_apply]
    by_cases hvu : v = u
    · subst hvu
      have hsnoc : ∀ z : S,
          (Fin.snoc (α := fun _ ↦ S) v y = Fin.snoc (α := fun _ ↦ S) v z) ↔ y = z := fun z ↦
        ⟨fun h ↦ by simpa [Fin.snoc_last] using congrFun h (Fin.last (n + 1)), fun h ↦ h ▸ rfl⟩
      simp [hsnoc]
    · have hne : ∀ z : S, Fin.snoc (α := fun _ ↦ S) u y ≠ Fin.snoc (α := fun _ ↦ S) v z :=
        fun z h ↦ hvu (by ext i; simpa [Fin.snoc_castSucc] using (congrFun h i.castSucc).symm)
      simp [hvu, hne]
  simp_rw [hterm]; simp

theorem simcPrefixPMF_succ_apply (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) (n : ℕ) (w : Fin (n + 2) → S) :
    simcPrefixPMF G hG x₀ (n + 1) w =
      simcPrefixPMF G hG x₀ n (Fin.init w) *
        ENNReal.ofReal (G (empiricalMeasureOfFintype (Fin.init w))
          (w (Fin.castSucc (Fin.last n))) (w (Fin.last (n + 1)))) := by
  conv_lhs => rw [← Fin.snoc_init_self w]
  exact simcPrefixPMF_succ_apply_snoc G hG x₀ n (Fin.init w) (w (Fin.last (n + 1)))

@[simp] theorem simcPrefixPMF_map_init (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) (n : ℕ) :
    (simcPrefixPMF G hG x₀ (n + 1)).map (fun w : Fin (n + 2) → S ↦ Fin.init w) =
      simcPrefixPMF G hG x₀ n := by
  change (PMF.bind (simcPrefixPMF G hG x₀ n) _).map (fun w : Fin (n + 2) → S ↦ Fin.init w) = _
  rw [PMF.map_bind]
  have hcomp : ∀ u : Fin (n + 1) → S,
      (fun w : Fin (n + 2) → S ↦ Fin.init w) ∘ Fin.snoc (α := fun _ ↦ S) u =
        Function.const S u := fun u ↦ by ext y i; simp [Fin.init]
  simp_rw [PMF.map_comp, hcomp, PMF.map_const, PMF.bind_pure]

private theorem simcPrefixPMF_map_castLE (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) {n m : ℕ} (hnm : n ≤ m) :
    (simcPrefixPMF G hG x₀ m).map (fun (w : Fin (m + 1) → S) (i : Fin (n + 1)) ↦
      w (Fin.castLE (Nat.add_le_add_right hnm 1) i)) = simcPrefixPMF G hG x₀ n := by
  induction m, hnm using Nat.le_induction with
  | base => exact PMF.map_id _
  | succ k _ ih => rw [← ih, ← simcPrefixPMF_map_init G hG x₀ k, PMF.map_comp]; rfl

/-- Finite-dimensional marginal PMF on $S^J$ induced by `simcPrefixPMF` at horizon $\sup J$. -/
noncomputable def simcFinsetPMF (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) (J : Finset ℕ) : PMF (∀ _ : J, S) :=
  (simcPrefixPMF G hG x₀ (J.sup id)).map fun u j ↦
    u ⟨j.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) j.2)⟩

private theorem simcFinsetPMF_eq_of_le (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) (J : Finset ℕ) {n : ℕ} (hn : J.sup id ≤ n) :
    simcFinsetPMF G hG x₀ J =
      (simcPrefixPMF G hG x₀ n).map fun u j ↦
        u ⟨j.1, Nat.lt_succ_of_le ((Finset.le_sup (f := id) j.2).trans hn)⟩ := by
  rw [simcFinsetPMF, ← simcPrefixPMF_map_castLE G hG x₀ hn, PMF.map_comp]; rfl

end PrefixPMF

variable {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S]
  [BorelSpace S]

/-- The finite-dimensional marginals `simcFinsetPMF` form a projective measure family on
$S^{\mathbb{N}}$. -/
theorem isProjectiveMeasureFamily_simc (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) :
    IsProjectiveMeasureFamily (α := fun _ : ℕ ↦ S)
      (fun J : Finset ℕ ↦ (simcFinsetPMF G hG x₀ J).toMeasure) := by
  intro I J hJI; dsimp only
  have hsup : J.sup id ≤ I.sup id := Finset.sup_mono hJI
  have hmeas : Measurable (Finset.restrict₂ (π := fun _ : ℕ ↦ S) hJI) := Measurable.of_discrete
  refine (congrArg PMF.toMeasure ?_).trans
    ((PMF.toMeasure_map (Finset.restrict₂ (π := fun _ : ℕ ↦ S) hJI)
      (simcFinsetPMF G hG x₀ I) hmeas).symm)
  rw [simcFinsetPMF_eq_of_le G hG x₀ J hsup, simcFinsetPMF, PMF.map_comp]; rfl

/-- Canonical path-space probability law on $S^{\mathbb{N}}$ of the self-interacting Markov chain
started at $x_0$ with transition operator $G$. -/
noncomputable def simcCanonicalLaw (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) : Measure (ℕ → S) :=
  projectiveLimitExtension (α := fun _ : ℕ ↦ S)
    (fun J : Finset ℕ ↦ (simcFinsetPMF G hG x₀ J).toMeasure)
    (isProjectiveMeasureFamily_simc G hG x₀)

/-- `simcCanonicalLaw` is a probability measure on $S^{\mathbb{N}}$. -/
instance instIsProbabilityMeasureSimcCanonicalLaw (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) :
    IsProbabilityMeasure (simcCanonicalLaw G hG x₀) := by dsimp [simcCanonicalLaw]; infer_instance

@[simp] theorem map_prefix_simcCanonicalLaw (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) (n : ℕ) :
    (simcCanonicalLaw G hG x₀).map (fun (ω : ℕ → S) (i : Fin (n + 1)) ↦ ω i) =
      (simcPrefixPMF G hG x₀ n).toMeasure := by
  let J : Finset ℕ := Finset.range (n + 1)
  have hsup : J.sup id ≤ n := Finset.sup_le fun k hk ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  let e : (∀ _ : J, S) → (Fin (n + 1) → S) := fun f i ↦ f ⟨i.1, Finset.mem_range.mpr i.2⟩
  have he_meas : Measurable e := Measurable.of_discrete
  rw [show (fun (ω : ℕ → S) (i : Fin (n + 1)) ↦ ω i) = e ∘ J.restrict from rfl,
    ← Measure.map_map he_meas (Finset.measurable_restrict J), simcCanonicalLaw,
    map_restrict_projectiveLimit]
  refine (PMF.toMeasure_map e (simcFinsetPMF G hG x₀ J) he_meas).trans (congrArg PMF.toMeasure ?_)
  rw [simcFinsetPMF_eq_of_le G hG x₀ J hsup, PMF.map_comp]; exact PMF.map_id _

/-- The canonical coordinate process $\omega \mapsto \omega_n$ under `simcCanonicalLaw` is a
valid self-interacting Markov chain, establishing non-vacuity of `IsSelfInteractingChain`. -/
theorem isSelfInteractingChain_canonical (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) :
    IsSelfInteractingChain G x₀ (simcCanonicalLaw G hG x₀) (fun n ω ↦ ω n) where
  measurable_step n := measurable_pi_apply n
  init_ae := by
    classical
    let π₀ : (ℕ → S) → (Fin 1 → S) := fun ω i ↦ ω i
    have hπ₀ : Measurable π₀ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    rw [ae_iff, show {ω : ℕ → S | ω 0 ≠ x₀} = π₀ ⁻¹' ({fun _ : Fin 1 ↦ x₀} : Set (Fin 1 → S))ᶜ by
      ext ω; simp [π₀, funext_iff], ← Measure.map_apply hπ₀ MeasurableSet.of_discrete,
      map_prefix_simcCanonicalLaw, simcPrefixPMF_zero, PMF.toMeasure_pure,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp
  condProb_step n y B hB := by
    classical
    obtain ⟨A, hA, rfl⟩ := hB
    let πn : (ℕ → S) → (Fin (n + 1) → S) := fun ω i ↦ ω i
    let πn1 : (ℕ → S) → (Fin (n + 2) → S) := fun ω i ↦ ω i
    have hπn : Measurable πn := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hπn1 : Measurable πn1 := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    let A' : Set (Fin (n + 2) → S) := {w | Fin.init w ∈ A ∧ w (Fin.last (n + 1)) = y}
    let K : (Fin (n + 1) → S) → S → ℝ :=
      fun u z ↦ G (empiricalMeasureOfFintype u) (u (Fin.last n)) z
    have hpre : πn ⁻¹' A ∩ {ω : ℕ → S | ω (n + 1) = y} = πn1 ⁻¹' A' := by
      ext ω; have hinit : Fin.init (πn1 ω) = πn ω := rfl; simp [A', hinit, πn1]
    change (simcCanonicalLaw G hG x₀).real (πn ⁻¹' A ∩ {ω | ω (n + 1) = y}) =
      ∫ ω in πn ⁻¹' A, G (empiricalMeasure ω n) (ω n) y ∂simcCanonicalLaw G hG x₀
    rw [hpre, ← map_measureReal_apply hπn1 MeasurableSet.of_discrete, map_prefix_simcCanonicalLaw]
    have hlhs : ((simcPrefixPMF G hG x₀ (n + 1)).toMeasure).real A' =
        ∑ u : Fin (n + 1) → S, if u ∈ A then
          (simcPrefixPMF G hG x₀ n u).toReal * K u y else 0 := by
      rw [Measure.real, PMF.toMeasure_apply_fintype,
        ENNReal.toReal_sum (fun w _ ↦ ne_of_lt (lt_of_le_of_lt
          (Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le)) (PMF.apply_lt_top _ w))),
        ← (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ S)).sum_comp
          (fun w ↦ (A'.indicator (simcPrefixPMF G hG x₀ (n + 1)) w).toReal),
        Fintype.sum_prod_type_right _]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hrow : ∀ z : S,
          (A'.indicator (simcPrefixPMF G hG x₀ (n + 1)) (Fin.snoc (α := fun _ ↦ S) u z)).toReal =
            if u ∈ A ∧ z = y then (simcPrefixPMF G hG x₀ n u).toReal * K u z else 0 := fun z ↦ by
        have hmem : Fin.snoc (α := fun _ ↦ S) u z ∈ A' ↔ u ∈ A ∧ z = y := by
          simp [A', Fin.init_snoc, Fin.snoc_last]
        by_cases hz : u ∈ A ∧ z = y
        · rw [Set.indicator_of_mem (hmem.mpr hz), simcPrefixPMF_succ_apply_snoc,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal ((hG _).nonneg _ _),
            ite_eq_left_iff.mpr fun h ↦ absurd hz h]
        · rw [Set.indicator_of_notMem (mt hmem.mp hz), ENNReal.toReal_zero,
            ite_eq_right_iff.mpr fun h ↦ absurd h hz]
      exact (Finset.sum_congr rfl fun z _ ↦ hrow z).trans (by by_cases hu : u ∈ A <;> simp [hu])
    rw [hlhs]
    let g : (Fin (n + 1) → S) → ℝ := fun u ↦ K u y
    have hint : (fun ω : ℕ → S ↦ G (empiricalMeasure ω n) (ω n) y) = fun ω ↦ g (πn ω) := by
      ext ω; change G (empiricalMeasure ω n) (ω n) y = G (empiricalMeasureOfFintype (πn ω)) _ y
      rw [empiricalMeasure_eq_empiricalMeasureOfFintype (S := S)]; rfl
    rw [hint, ← setIntegral_map hA (Measurable.of_discrete (f := g)).aestronglyMeasurable
      hπn.aemeasurable, map_prefix_simcCanonicalLaw, ← integral_indicator hA,
      integral_fintype (Integrable.of_finite (f := A.indicator g)
        (μ := (simcPrefixPMF G hG x₀ n).toMeasure))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Measure.real, (simcPrefixPMF G hG x₀ n).toMeasure_apply_singleton u
      MeasurableSet.of_discrete, smul_eq_mul]
    by_cases hu : u ∈ A <;> simp [hu, g]

/-- **Finite-prefix law uniqueness**: every self-interacting Markov chain $(X_n)$ started at $x_0$
with stochastic transition map $G$ has $(n + 1)$-prefix distribution equal to
`(simcPrefixPMF G hG x₀ n).toMeasure`. -/
theorem map_prefix_eq_simcPrefixPMF_of_isSelfInteractingChain {Ω : Type*} [MeasurableSpace Ω]
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m)) {x₀ : S}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain G x₀ P X) (n : ℕ) :
    P.map (fun ω (i : Fin (n + 1)) ↦ X i ω) = (simcPrefixPMF G hG x₀ n).toMeasure := by
  classical
  have hmeas_pref : ∀ k : ℕ, Measurable (fun ω (i : Fin (k + 1)) ↦ X i ω) :=
    fun k ↦ measurable_pi_iff.mpr fun i ↦ hX.measurable_step i.1
  induction n with
  | zero =>
    have hprob : IsProbabilityMeasure (P.map (fun ω (i : Fin 1) ↦ X i ω)) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas_pref 0).aemeasurable).mpr inferInstance
    suffices (⟨_, hprob⟩ : ProbabilityMeasure (Fin 1 → S)) =
        ⟨(simcPrefixPMF G hG x₀ 0).toMeasure, inferInstance⟩ from
      congrArg ProbabilityMeasure.toMeasure this
    refine ext_probMass fun u ↦ ?_
    change (P.map (fun ω (i : Fin 1) ↦ X i ω)).real {u} =
      ((simcPrefixPMF G hG x₀ 0).toMeasure).real {u}
    rw [map_measureReal_apply (hmeas_pref 0) (measurableSet_singleton u), simcPrefixPMF_zero,
      PMF.toMeasure_pure]
    by_cases hu : u 0 = x₀
    · have hu_eq : u = fun _ : Fin 1 ↦ x₀ := by ext i; rw [Fin.eq_zero i]; exact hu
      subst hu_eq
      let E₀ : Set Ω := (fun ω (i : Fin 1) ↦ X i ω) ⁻¹' {fun _ : Fin 1 ↦ x₀}
      have hE₀_meas : MeasurableSet E₀ :=
        (hmeas_pref 0) (measurableSet_singleton (fun _ : Fin 1 ↦ x₀))
      have hE₀_compl : P E₀ᶜ = 0 :=
        measure_mono_null (t := {ω | X 0 ω ≠ x₀})
          (fun ω hω h0 ↦ hω (by ext i; rw [Fin.eq_zero i]; exact h0)) (ae_iff.mp hX.init_ae)
      have hp1 : P E₀ = 1 := by
        rw [← compl_compl E₀]; exact (prob_compl_eq_one_iff hE₀_meas.compl).mpr hE₀_compl
      change P.real E₀ = (Measure.dirac (fun _ : Fin 1 ↦ x₀)).real {fun _ : Fin 1 ↦ x₀}
      rw [Measure.real, hp1, Measure.real,
        Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
    · let E₀ : Set Ω := (fun ω (i : Fin 1) ↦ X i ω) ⁻¹' {u}
      have hnull : P E₀ = 0 :=
        measure_mono_null (t := {ω | X 0 ω ≠ x₀})
          (fun ω hω hx ↦ hu ((congrFun hω 0).symm.trans hx)) (ae_iff.mp hX.init_ae)
      have hne : u ≠ fun _ : Fin 1 ↦ x₀ := fun h ↦ hu (congrFun h 0)
      change P.real E₀ = (Measure.dirac (fun _ : Fin 1 ↦ x₀)).real {u}
      rw [Measure.real, hnull, ENNReal.toReal_zero, Measure.real,
        Measure.dirac_apply' _ (measurableSet_singleton u)]; simp [hne]
  | succ n ih =>
    have hprob : IsProbabilityMeasure (P.map (fun ω (i : Fin (n + 2)) ↦ X i ω)) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas_pref (n + 1)).aemeasurable).mpr inferInstance
    suffices (⟨_, hprob⟩ : ProbabilityMeasure (Fin (n + 2) → S)) =
        ⟨(simcPrefixPMF G hG x₀ (n + 1)).toMeasure, inferInstance⟩ from
      congrArg ProbabilityMeasure.toMeasure this
    refine ext_probMass fun w ↦ ?_
    change (P.map (fun ω (i : Fin (n + 2)) ↦ X i ω)).real {w} =
      ((simcPrefixPMF G hG x₀ (n + 1)).toMeasure).real {w}
    rw [map_measureReal_apply (hmeas_pref (n + 1)) (measurableSet_singleton w)]
    let u : Fin (n + 1) → S := Fin.init w
    let y : S := w (Fin.last (n + 1))
    let B : Set Ω := (fun ω (i : Fin (n + 1)) ↦ X i ω) ⁻¹' {u}
    have hpre : (fun ω (i : Fin (n + 2)) ↦ X i ω) ⁻¹' {w} = B ∩ {ω | X (n + 1) ω = y} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq, B, u, y]
      exact ⟨fun h ↦ ⟨by ext i; simpa [Fin.init] using congrFun h i.castSucc,
        congrFun h (Fin.last (n + 1))⟩,
        fun ⟨h1, h2⟩ ↦ funext (Fin.lastCases h2 fun j ↦ congrFun h1 j)⟩
    rw [hpre, hX.condProb_step n y B ⟨{u}, measurableSet_singleton u, rfl⟩]
    have hcongr : EqOn (fun ω ↦ G (empiricalMeasure (fun i ↦ X i ω) n) (X n ω) y)
        (fun _ ↦ G (empiricalMeasureOfFintype u) (u (Fin.last n)) y) B := fun ω hω ↦ by
      have hωu : (fun i : Fin (n + 1) ↦ X i ω) = u := hω
      have hemp : empiricalMeasure (fun i ↦ X i ω) n = empiricalMeasureOfFintype u :=
        (empiricalMeasure_eq_empiricalMeasureOfFintype (S := S) _ _).trans
          (congrArg empiricalMeasureOfFintype hωu)
      change G (empiricalMeasure (fun i ↦ X i ω) n) (X n ω) y =
        G (empiricalMeasureOfFintype u) (u (Fin.last n)) y
      rw [hemp, show X n ω = u (Fin.last n) from congrFun hωu (Fin.last n)]
    rw [setIntegral_congr_fun ((hmeas_pref n) (measurableSet_singleton u)) hcongr,
      setIntegral_const, smul_eq_mul,
      ← map_measureReal_apply (hmeas_pref n) (measurableSet_singleton u), ih, Measure.real,
      (simcPrefixPMF G hG x₀ n).toMeasure_apply_singleton u (measurableSet_singleton u),
      Measure.real,
      (simcPrefixPMF G hG x₀ (n + 1)).toMeasure_apply_singleton w (measurableSet_singleton w),
      simcPrefixPMF_succ_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal ((hG _).nonneg _ _)]
    rfl

/-- The distribution of the empirical measure $L^{n+1}$ of any self-interacting Markov chain
depends only on $(G, x_0, n)$. -/
theorem map_empiricalMeasure_eq_of_isSelfInteractingChain {Ω : Type*} [MeasurableSpace Ω]
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m)) {x₀ : S}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain G x₀ P X) (n : ℕ) :
    P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n) =
      (simcPrefixPMF G hG x₀ n).toMeasure.map
        (empiricalMeasureOfFintype (κ := Fin (n + 1)) (α := S)) := by
  have hpref : Measurable (fun ω (i : Fin (n + 1)) ↦ X i ω) :=
    measurable_pi_iff.mpr fun i ↦ hX.measurable_step i.1
  have hcomp : (fun ω ↦ (empiricalMeasure (fun i ↦ X i ω) n : ProbabilityMeasure S)) =
      (empiricalMeasureOfFintype (κ := Fin (n + 1)) (α := S)) ∘
        fun ω (i : Fin (n + 1)) ↦ X i ω :=
    funext fun ω ↦ empiricalMeasure_eq_empiricalMeasureOfFintype (S := S) (fun i ↦ X i ω) n
  rw [hcomp, ← Measure.map_map
    (measurable_empiricalMeasureOfFintype (κ := Fin (n + 1)) (α := S)) hpref,
    map_prefix_eq_simcPrefixPMF_of_isSelfInteractingChain hG hX n]

end ChainAndCanonicalLaw

/-! ### 5. Model Assumptions, Barycentric Affine Identity, and Sharp Lipschitz Constant -/

section Assumptions

/-- Lipschitz condition on the transition map $G$ with explicit constant $L_G > 0$:
$\sum_{x, y \in S} |G(m_1)_{x, y} - G(m_2)_{x, y}| \le L_G \|m_1 - m_2\|$. -/
def HasKernelLipschitz {S : Type*} [Fintype S] [MeasurableSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (L_G : ℝ) : Prop :=
  0 < L_G ∧ ∀ m₁ m₂ : ProbabilityMeasure S,
    ∑ x : S, ∑ y : S, |G m₁ x y - G m₂ x y| ≤ L_G * l1Dist m₁ m₂
theorem hasKernelLipschitz_def {S : Type*} [Fintype S] [MeasurableSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (L_G : ℝ) :
    HasKernelLipschitz G L_G = (0 < L_G ∧ ∀ m₁ m₂ : ProbabilityMeasure S,
      ∑ x : S, ∑ y : S, |G m₁ x y - G m₂ x y| ≤ L_G * l1Dist m₁ m₂) := rfl

/-- Existence of a positive Lipschitz constant $L_G > 0$ for the transition map $G$. -/
def IsKernelLipschitz {S : Type*} [Fintype S] [MeasurableSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) : Prop := ∃ L_G : ℝ, HasKernelLipschitz G L_G
theorem isKernelLipschitz_def {S : Type*} [Fintype S] [MeasurableSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) :
    IsKernelLipschitz G = ∃ L_G : ℝ, HasKernelLipschitz G L_G := rfl

theorem HasKernelLipschitz.abs_sub_le {S : Type*} [Fintype S] [MeasurableSpace S]
    {G : ProbabilityMeasure S → Matrix S S ℝ} {L_G : ℝ} (h : HasKernelLipschitz G L_G)
    (m₁ m₂ : ProbabilityMeasure S) (x y : S) :
    |G m₁ x y - G m₂ x y| ≤ L_G * l1Dist m₁ m₂ :=
  (Finset.single_le_sum (f := fun z ↦ |G m₁ x z - G m₂ x z|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)).trans <|
    (Finset.single_le_sum (f := fun w ↦ ∑ z : S, |G m₁ w z - G m₂ w z|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)).trans (h.2 m₁ m₂)

theorem HasKernelLipschitz.continuous_apply {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    {G : ProbabilityMeasure S → Matrix S S ℝ} {L_G : ℝ} (h : HasKernelLipschitz G L_G)
    (x y : S) : Continuous (fun m : ProbabilityMeasure S ↦ G m x y) :=
  continuous_of_l1Dist_lipschitz fun m₁ m₂ ↦ h.abs_sub_le m₁ m₂ x y

/-- Binary $\{0, 1\}$-valued adjacency matrix on $S$. -/
def IsAdjacencyMatrix {S : Type*} (A : Matrix S S ℝ) : Prop := ∀ x y : S, A x y = 0 ∨ A x y = 1
theorem IsAdjacencyMatrix.nonneg {S : Type*} {A : Matrix S S ℝ} (hA : IsAdjacencyMatrix A)
    (x y : S) : 0 ≤ A x y := by rcases hA x y with h | h <;> simp [h]

/-- Directed edge set $A_+ = \{(x, y) \in S \times S : A_{x, y} = 1\}$ of an adjacency matrix
$A$. -/
def posSupport {S : Type*} (A : Matrix S S ℝ) : Set (S × S) := {p | A p.1 p.2 = 1}
@[simp] theorem mem_posSupport_iff {S : Type*} {A : Matrix S S ℝ} {p : S × S} :
    p ∈ posSupport A ↔ A p.1 p.2 = 1 := Iff.rfl
theorem IsAdjacencyMatrix.notMem_posSupport_iff {S : Type*} {A : Matrix S S ℝ}
    (hA : IsAdjacencyMatrix A) {p : S × S} : p ∉ posSupport A ↔ A p.1 p.2 = 0 := by
  rcases hA p.1 p.2 with h | h <;> simp [h]

/-- Compatibility condition $A \in \mathcal{A}$: $A$ is a $\{0, 1\}$ adjacency matrix and every
zero entry of $A$ forces $G(m)_{x, y} = 0$ for all $m \in \mathcal{P}(S)$. -/
def IsCompatibleAdjacency {S : Type*} [MeasurableSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (A : Matrix S S ℝ) : Prop :=
  IsAdjacencyMatrix A ∧ ∀ x y : S, A x y = 0 → ∀ m : ProbabilityMeasure S, G m x y = 0

/-- The all-ones matrix belongs to the compatible adjacency class $\mathcal{A}$ for every
transition map $G$. -/
theorem isCompatibleAdjacency_of_ones {S : Type*} [MeasurableSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) :
    IsCompatibleAdjacency G (Matrix.of fun _ _ : S ↦ (1 : ℝ)) :=
  ⟨fun _ _ ↦ Or.inr rfl, fun _ _ h ↦ absurd h one_ne_zero⟩

/-- Affine linearity of $G$ on convex combinations of probability measures. -/
def IsKernelAffine {S : Type*} [MeasurableSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) : Prop :=
  ∀ (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (m₁ m₂ : ProbabilityMeasure S),
    G (convexCombProb κ hκ0 hκ1 m₁ m₂) = κ • G m₁ + (1 - κ) • G m₂

/-- Irreducible communication structure on $G$ with respect to an adjacency matrix $A$. -/
def HasCommunicationStructure {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (A : Matrix S S ℝ) : Prop :=
  IsAdjacencyMatrix A ∧ A.IsIrreducible ∧ IsCompatibleAdjacency G A ∧
    ∃ δ₀ > 0, ∀ x y : S, (x, y) ∈ posSupport A → ∀ m : ProbabilityMeasure S,
      δ₀ * minProbMass m ≤ G m x y

/-- Existence of a strictly positive fixed-point distribution $\pi^* \in \mathcal{P}_+(S)$ solving
$\pi^* G(\pi^*) = \pi^*$. -/
def HasPositiveFixedPoint {S : Type*} [Fintype S] [MeasurableSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) : Prop :=
  ∃ πstar : ProbabilityMeasure S, IsStrictlyPositiveProb πstar ∧
    ∀ y : S, ∑ x : S, probMass πstar x * G πstar x y = probMass πstar y

/-- Almost-sure eventual charging of every state $x \in S$ by the empirical measure sequence. -/
def HasEmpiricalNondegeneracy {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → S) : Prop :=
  ∀ x : S, P {ω | ∃ n : ℕ, 0 < probMass (empiricalMeasure (fun i ↦ X i ω) n) x} = 1

/-- Combined regularity bundle collecting stochasticity of $G$, the self-interacting chain property,
and the four lower-bound conditions. -/
def IsRegularSelfInteractingModel {S Ω : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSpace Ω] (G : ProbabilityMeasure S → Matrix S S ℝ) (A : Matrix S S ℝ) (x₀ : S)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → S) : Prop :=
  (∀ m, IsStochasticMatrix (G m)) ∧ IsSelfInteractingChain G x₀ P X ∧ IsKernelAffine G ∧
    HasCommunicationStructure G A ∧ HasPositiveFixedPoint G ∧ HasEmpiricalNondegeneracy P X

/-- **Barycentric expansion for affine transition maps**: every affine map
$G : \mathcal{P}(S) \to \mathbb{R}^{S \times S}$ expands as
$G(m) = \sum_{z \in S} m(z) G(\delta_z)$. -/
theorem IsKernelAffine.apply_eq_sum_dirac {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hAff : IsKernelAffine G) (m : ProbabilityMeasure S) :
    G m = ∑ z : S, probMass m z • G (diracProba z) := by
  classical
  suffices ∀ (s : Finset S) (μ : ProbabilityMeasure S), (∀ z ∉ s, probMass μ z = 0) →
      G μ = ∑ z ∈ s, probMass μ z • G (diracProba z) from
    this Finset.univ m fun z hz ↦ absurd (Finset.mem_univ z) hz
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro μ hμ
    linarith [sum_probMass μ,
      Finset.sum_eq_zero (s := Finset.univ) fun z _ ↦ hμ z (Finset.notMem_empty z)]
  | insert a t hat ih =>
    intro μ hμ
    have hsum1 : probMass μ a + ∑ z ∈ t, probMass μ z = 1 := by
      rw [← Finset.sum_insert hat, ← sum_probMass μ]
      exact Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ hμ z hz
    let κ : ℝ := probMass μ a
    have hκ0 : 0 ≤ κ := probMass_nonneg μ a
    have hκ1 : κ ≤ 1 := probMass_le_one μ a
    rcases eq_or_lt_of_le hκ1 with hκ_eq | hκ_lt
    · have ht0 : ∀ z ∈ t, probMass μ z = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun z _ ↦ probMass_nonneg μ z)).mp (by linarith)
      have hμ_eq : μ = diracProba a := ext_probMass fun z ↦ by
        by_cases hza : z = a
        · subst hza; simpa [κ] using hκ_eq
        · rw [probMass_dirac_of_ne hza]
          exact if hzt : z ∈ t then ht0 z hzt else hμ z (by simp [hza, hzt])
      rw [Finset.sum_insert hat,
        Finset.sum_eq_zero (fun z hz ↦ by rw [ht0 z hz, zero_smul]), add_zero]
      conv_lhs => rw [hμ_eq]
      change G (diracProba a) = κ • G (diracProba a); rw [hκ_eq, one_smul]
    · have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hκ_lt
      let w : S → ℝ := fun z ↦ if z ∈ t then probMass μ z / (1 - κ) else 0
      have hw0 : ∀ z, 0 ≤ w z := fun z ↦ by
        dsimp [w]; split_ifs; exacts [div_nonneg (probMass_nonneg μ z) h1κ_pos.le, le_rfl]
      have hw1 : ∑ z : S, w z = 1 := by
        have hsub : ∑ z : S, w z = ∑ z ∈ t, probMass μ z / (1 - κ) := by
          rw [← Finset.sum_filter (p := (· ∈ t))]; congr 1; ext z; simp
        rw [hsub, ← Finset.sum_div, show ∑ z ∈ t, probMass μ z = 1 - κ by linarith,
          div_self h1κ_pos.ne']
      let μ' : ProbabilityMeasure S := probOfWeights w hw0 hw1
      have hconv : μ = convexCombProb κ hκ0 hκ1 (diracProba a) μ' := ext_probMass fun z ↦ by
        rw [probMass_convexCombProb, probMass_probOfWeights]
        by_cases hza : z = a
        · subst hza; simp [hat, w, κ]
        · rw [probMass_dirac_of_ne hza, mul_zero, zero_add]
          by_cases hzt : z ∈ t
          · simp [w, hzt, mul_div_cancel₀ _ h1κ_pos.ne']
          · simp [w, hzt, hμ z (by simp [hza, hzt])]
      conv_lhs => rw [hconv]
      rw [hAff κ hκ0 hκ1 (diracProba a) μ', ih μ' (fun z hzt ↦ by simp [μ', w, hzt]),
        Finset.sum_insert hat, Finset.smul_sum]
      congr 1; refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [smul_smul, probMass_probOfWeights]; simp [w, hz, mul_div_cancel₀ _ h1κ_pos.ne']

/-- **Sharp affine-to-Lipschitz bound**: every affine stochastic transition map
$G : \mathcal{P}(S) \to \mathcal{K}(S)$ on a nonempty finite state space $S$ satisfies
`HasKernelLipschitz G (Fintype.card S)`. -/
theorem IsKernelAffine.hasKernelLipschitz_card {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) (hAff : IsKernelAffine G) :
    HasKernelLipschitz G (Fintype.card S : ℝ) := by
  refine ⟨Nat.cast_pos.mpr Fintype.card_pos, fun m₁ m₂ ↦ ?_⟩
  suffices hrow : ∀ x : S, ∑ y : S, |G m₁ x y - G m₂ x y| ≤ l1Dist m₁ m₂ from
    (Finset.sum_le_sum fun x _ ↦ hrow x).trans_eq (by simp)
  intro x
  let K : S → S → ℝ := fun z y ↦ G (diracProba z) x y
  let d : S → ℝ := fun z ↦ probMass m₁ z - probMass m₂ z
  let p : S → ℝ := fun z ↦ max (d z) 0
  let q : S → ℝ := fun z ↦ max (-d z) 0
  have hp0 : ∀ z, 0 ≤ p z := fun _ ↦ le_max_right _ _
  have hq0 : ∀ z, 0 ≤ q z := fun _ ↦ le_max_right _ _
  have hpq_sub : ∀ z, p z - q z = d z := fun z ↦ by
    rcases le_total 0 (d z) with h | h
    · simp [p, q, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [p, q, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hpq_add : ∀ z, p z + q z = |d z| := fun z ↦ by
    rcases le_total 0 (d z) with h | h
    · simp [p, q, max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
    · simp [p, q, max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
  let c : ℝ := ∑ z : S, p z
  have hsum_q : ∑ z : S, q z = c := by
    have h0 : ∑ z : S, p z - ∑ z : S, q z = 0 := by
      rw [← Finset.sum_sub_distrib]; simp_rw [hpq_sub]; simp [d, Finset.sum_sub_distrib]
    linarith
  have h2c : 2 * c = l1Dist m₁ m₂ := by
    calc 2 * c = ∑ z : S, p z + ∑ z : S, q z := by rw [hsum_q]; ring
      _ = ∑ z : S, (p z + q z) := Finset.sum_add_distrib.symm
      _ = l1Dist m₁ m₂ := by simp_rw [hpq_add]; rfl
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun z _ ↦ hp0 z : 0 ≤ c) with hc_zero | hc_pos
  · rw [l1Dist_eq_zero_iff.mp (by linarith : l1Dist m₁ m₂ = 0)]; simp
  · have hc_ne : c ≠ 0 := hc_pos.ne'
    have hexp : ∀ y : S, G m₁ x y - G m₂ x y =
        c⁻¹ * ∑ z : S, ∑ w : S, p z * q w * (K z y - K w y) := fun y ↦ by
      have hm_eval : ∀ μ : ProbabilityMeasure S, G μ x y = ∑ z : S, probMass μ z * K z y :=
        fun μ ↦ by
          simpa [Matrix.sum_apply, K] using congrFun (congrFun (hAff.apply_eq_sum_dirac μ) x) y
      rw [hm_eval m₁, hm_eval m₂, ← Finset.sum_sub_distrib]
      have hd_mul : ∑ z : S, (probMass m₁ z * K z y - probMass m₂ z * K z y) =
          (∑ z : S, p z * K z y) - ∑ w : S, q w * K w y := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [← sub_mul, show probMass m₁ z - probMass m₂ z = p z - q z from (hpq_sub z).symm,
          sub_mul]
      have h1 : ∑ z : S, p z * K z y = c⁻¹ * ∑ z : S, ∑ w : S, p z * q w * K z y := by
        have hinner : ∀ z : S, ∑ w : S, p z * q w * K z y = p z * K z y * c := fun z ↦ by
          simp_rw [mul_right_comm (p z) (q _) (K z y), ← Finset.mul_sum, hsum_q]
        simp_rw [hinner, ← Finset.sum_mul]
        rw [← mul_assoc, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]
      have h2 : ∑ w : S, q w * K w y = c⁻¹ * ∑ z : S, ∑ w : S, p z * q w * K w y := by
        have hinner : ∀ z : S, ∑ w : S, p z * q w * K w y = p z * ∑ w : S, q w * K w y :=
          fun z ↦ by simp_rw [mul_assoc, ← Finset.mul_sum]
        simp_rw [hinner, ← Finset.sum_mul]
        rw [show ∑ z : S, p z = c from rfl, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
      rw [hd_mul, h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2bound : ∀ z w : S, ∑ y : S, |K z y - K w y| ≤ 2 := fun z w ↦
      (Finset.sum_le_sum fun y _ ↦ (abs_sub _ _).trans
        (by rw [abs_of_nonneg ((hG (diracProba z)).nonneg x y),
          abs_of_nonneg ((hG (diracProba w)).nonneg x y)])).trans_eq
        (by simp only [Finset.sum_add_distrib, (hG _).row_sum]; norm_num)
    simp_rw [hexp]
    calc ∑ y : S, |c⁻¹ * ∑ z : S, ∑ w : S, p z * q w * (K z y - K w y)|
        ≤ ∑ y : S, c⁻¹ * ∑ z : S, ∑ w : S, p z * q w * |K z y - K w y| :=
          Finset.sum_le_sum fun y _ ↦ by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
            refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hc_pos).le
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hp0 z) (hq0 w))]
      _ = c⁻¹ * ∑ z : S, ∑ w : S, p z * q w * ∑ y : S, |K z y - K w y| := by
          rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ c⁻¹ * ∑ z : S, ∑ w : S, p z * q w * 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦
            Finset.sum_le_sum fun w _ ↦
              mul_le_mul_of_nonneg_left (h2bound z w) (mul_nonneg (hp0 z) (hq0 w)))
            (inv_pos.mpr hc_pos).le
      _ = l1Dist m₁ m₂ := by
          have hprod : (∑ z : S, ∑ w : S, p z * q w * 2) = c * c * 2 := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_q, ← Finset.sum_mul]; rfl
          rw [hprod, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]; linarith

/-- Every affine stochastic transition map on a nonempty finite state space is Lipschitz. -/
theorem IsKernelAffine.isKernelLipschitz {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) (hAff : IsKernelAffine G) :
    IsKernelLipschitz G := ⟨Fintype.card S, hAff.hasKernelLipschitz_card hG⟩

end Assumptions

/-! ### 6. Uniform Positivity Nondegeneracy and `Fin 2` Counterexample to $L_G = 1$ -/

section Counterexample

/-- If every transition entry $G(m)_{x, y}$ of a self-interacting Markov chain is bounded below by
$\alpha > 0$, then the empirical measure sequence almost surely visits every state. -/
theorem hasEmpiricalNondegeneracy_of_lower_bound {S Ω : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m)) {x₀ : S}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain G x₀ P X) {α : ℝ} (hα : 0 < α)
    (hlow : ∀ m x y, α ≤ G m x y) : HasEmpiricalNondegeneracy P X := by
  classical
  intro z
  have hα1 : α ≤ 1 := by
    have hle : G (diracProba z) z z ≤ ∑ y : S, G (diracProba z) z y :=
      Finset.single_le_sum (f := fun y ↦ G (diracProba z) z y)
        (fun y _ ↦ (hG (diracProba z)).nonneg z y) (Finset.mem_univ z)
    linarith [hlow (diracProba z) z z, (hG (diracProba z)).row_sum z]
  let E : ℕ → Set Ω := fun k ↦ {ω | ∀ i ≤ k, X i ω ≠ z}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦ by
    have heq : E k = ⋂ i ∈ Finset.range (k + 1), (X i ⁻¹' ({z} : Set S)ᶜ) := by
      ext ω; simp [E]
    rw [heq]; exact Finset.measurableSet_biInter _ fun i _ ↦
      (hX.measurable_step i) MeasurableSet.of_discrete
  have hE_comap : ∀ k,
      MeasurableSet[MeasurableSpace.comap (fun ω (i : Fin (k + 1)) ↦ X i ω) inferInstance]
        (E k) := fun k ↦
    ⟨{u : Fin (k + 1) → S | ∀ i : Fin (k + 1), u i ≠ z}, MeasurableSet.of_discrete, by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E]
      exact ⟨fun h i hi ↦ h ⟨i, Nat.lt_succ_of_le hi⟩, fun h i ↦ h i.1 (Nat.le_of_lt_succ i.2)⟩⟩
  have hE_step : ∀ k : ℕ, P.real (E k) ≤ (1 - α) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hpart : E k = E (k + 1) ∪ (E k ∩ {ω | X (k + 1) ω = z}) := by
        ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
        refine ⟨fun hk ↦ ?_, fun h i hi ↦ ?_⟩
        · exact if hz : X (k + 1) ω = z then Or.inr ⟨hk, hz⟩ else Or.inl fun i hi ↦ by
            rcases Nat.of_le_succ hi with hik | rfl; exacts [hk i hik, hz]
        · rcases h with hk1 | ⟨hk, _⟩; exacts [hk1 i (Nat.le_succ_of_le hi), hk i hi]
      have hdisj : Disjoint (E (k + 1)) (E k ∩ {ω | X (k + 1) ω = z}) :=
        Set.disjoint_left.mpr fun ω h1 h2 ↦ h1 (k + 1) le_rfl h2.2
      have hhit_ge : α * P.real (E k) ≤ P.real (E k ∩ {ω | X (k + 1) ω = z}) := by
        rw [hX.condProb_step k z (E k) (hE_comap k)]
        calc α * P.real (E k) = ∫ _ω in E k, α ∂P := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ ω in E k, G (empiricalMeasure (fun i ↦ X i ω) k) (X k ω) z ∂P := by
              refine setIntegral_mono_on (integrableOn_const (measure_ne_top P _)) ?_
                (hE_meas k) fun _ _ ↦ hlow _ _ _
              let fG : (Fin (k + 1) → S) → ℝ :=
                fun u ↦ G (empiricalMeasureOfFintype u) (u (Fin.last k)) z
              have hmeasG : Measurable (fun ω ↦
                  G (empiricalMeasure (fun i ↦ X i ω) k) (X k ω) z) := by
                have hfin : (fun ω ↦ G (empiricalMeasure (fun i ↦ X i ω) k) (X k ω) z) =
                    fG ∘ fun ω (i : Fin (k + 1)) ↦ X i ω := by
                  ext ω
                  change G (empiricalMeasure _ k) _ z = G (empiricalMeasureOfFintype _) _ z
                  rw [empiricalMeasure_eq_empiricalMeasureOfFintype (S := S)]; rfl
                exact hfin ▸ Measurable.of_discrete.comp
                  (measurable_pi_iff.mpr fun i ↦ hX.measurable_step i.1)
              refine Integrable.integrableOn ⟨hmeasG.aestronglyMeasurable,
                HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun ω ↦ ?_)⟩
              rw [Real.norm_eq_abs, abs_of_nonneg ((hG _).nonneg _ _)]
              exact (Finset.single_le_sum (f := fun y ↦ G (empiricalMeasure (fun i ↦ X i ω) k)
                (X k ω) y) (fun y _ ↦ (hG _).nonneg _ y) (Finset.mem_univ z)).trans_eq
                ((hG _).row_sum _)
      have hadd : P.real (E k) = P.real (E (k + 1)) + P.real (E k ∩ {ω | X (k + 1) ω = z}) := by
        conv_lhs => rw [hpart]
        exact measureReal_union hdisj
          ((hE_meas k).inter ((hX.measurable_step (k + 1)) (measurableSet_singleton z)))
      calc P.real (E (k + 1)) ≤ (1 - α) * P.real (E k) := by linarith
        _ ≤ (1 - α) * (1 - α) ^ k := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hα1)
        _ = (1 - α) ^ (k + 1) := (pow_succ' (1 - α) k).symm
  let Good : Set Ω := {ω | ∃ n : ℕ, 0 < probMass (empiricalMeasure (fun i ↦ X i ω) n) z}
  have hGood_meas : MeasurableSet Good := by
    have heq : Good = ⋃ n : ℕ,
        (fun ω ↦ probMass (empiricalMeasure (fun i ↦ X i ω) n) z) ⁻¹' Set.Ioi 0 := by
      ext ω; simp [Good]
    exact heq ▸ MeasurableSet.iUnion fun n ↦ (measurable_iff_forall_probMass.mp
      (measurable_empiricalMeasure n fun i _ ↦ hX.measurable_step i) z) measurableSet_Ioi
  have hcompl_sub : ∀ k : ℕ, Goodᶜ ⊆ E k := fun k ω hω i hi hXi ↦ hω ⟨k, by
    rw [probMass_empiricalMeasure]; exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k)))
      (Finset.sum_pos' (fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), by simp [hXi]⟩)⟩
  have hcompl_real : P.real Goodᶜ = 0 := le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hα1) (by linarith))
    fun k ↦ (measureReal_mono (hcompl_sub k) (measure_ne_top P _)).trans (hE_step k))
    measureReal_nonneg
  simpa [Good] using (prob_compl_eq_one_iff hGood_meas.compl).mpr
    (((ENNReal.toReal_eq_zero_iff _).mp hcompl_real).resolve_right (measure_ne_top P _))

/-- Symmetric $2 \times 2$ stochastic matrix $\begin{pmatrix} 7/8 & 1/8 \\ 1/8 & 7/8 \end{pmatrix}$
on `Fin 2`. -/
noncomputable def counterexampleBaseMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![7 / 8, 1 / 8], ![1 / 8, 7 / 8]]

/-- Affine self-interacting transition map on `Fin 2` defined by
$G(m)_{x, y} = m(0) M_{0, y} + m(1) M_{1, y}$ for `counterexampleBaseMatrix` $M$. -/
noncomputable def counterexampleKernel (m : ProbabilityMeasure (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _x y ↦
    probMass m 0 * counterexampleBaseMatrix 0 y + probMass m 1 * counterexampleBaseMatrix 1 y

theorem counterexampleKernel_apply (m : ProbabilityMeasure (Fin 2)) (x y : Fin 2) :
    counterexampleKernel m x y = probMass m 0 * counterexampleBaseMatrix 0 y +
      probMass m 1 * counterexampleBaseMatrix 1 y := rfl

private theorem one_div_eight_le_counterexampleKernel (m : ProbabilityMeasure (Fin 2))
    (x y : Fin 2) : (1 / 8 : ℝ) ≤ counterexampleKernel m x y := by
  have hm0 := probMass_nonneg m 0; have hm1 := probMass_nonneg m 1
  have hsum : probMass m 0 + probMass m 1 = 1 := (Fin.sum_univ_two _).symm.trans (sum_probMass m)
  fin_cases y <;> simp only [counterexampleKernel_apply, counterexampleBaseMatrix] <;>
    norm_num <;> linarith

theorem isStochasticMatrix_counterexampleKernel (m : ProbabilityMeasure (Fin 2)) :
    IsStochasticMatrix (counterexampleKernel m) := by
  refine ⟨fun x y ↦ le_trans (by norm_num) (one_div_eight_le_counterexampleKernel m x y),
    fun _ ↦ ?_⟩
  have hsum : probMass m 0 + probMass m 1 = 1 := (Fin.sum_univ_two _).symm.trans (sum_probMass m)
  rw [Fin.sum_univ_two]; simp only [counterexampleKernel_apply, counterexampleBaseMatrix]
  norm_num; linarith

/-- `counterexampleKernel` on `Fin 2` satisfies all hypotheses of `IsRegularSelfInteractingModel`
on its canonical path space, yet violates `HasKernelLipschitz` with constant $L_G = 1$ since
$\sum_{x, y} |G(\delta_0)_{x, y} - G(\delta_1)_{x, y}| = 3 > 2 = 1 \cdot \|\delta_0 - \delta_1\|$.
-/
theorem not_hasKernelLipschitz_one_counterexampleKernel :
    IsRegularSelfInteractingModel counterexampleKernel (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) 0
      (simcCanonicalLaw counterexampleKernel isStochasticMatrix_counterexampleKernel 0)
      (fun n ω ↦ ω n) ∧ ¬ HasKernelLipschitz counterexampleKernel 1 := by
  let onesMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  refine ⟨⟨isStochasticMatrix_counterexampleKernel, isSelfInteractingChain_canonical _ _ 0,
    fun κ hκ0 hκ1 m₁ m₂ ↦ by ext x y; simp [counterexampleKernel_apply]; ring, ?_, ?_,
    hasEmpiricalNondegeneracy_of_lower_bound isStochasticMatrix_counterexampleKernel
      (isSelfInteractingChain_canonical _ _ 0) (by norm_num)
      one_div_eight_le_counterexampleKernel⟩, ?_⟩
  · refine ⟨fun _ _ ↦ Or.inr rfl, (Matrix.isIrreducible_iff_exists_pow_pos (A := onesMat)
      (fun _ _ ↦ zero_le_one)).mpr (fun x y ↦ ⟨1, Nat.one_pos, by
        change 0 < (onesMat ^ 1) x y; rw [pow_one]; exact zero_lt_one⟩),
      isCompatibleAdjacency_of_ones _, 1 / 8, by norm_num, fun x y _ m ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_left (minProbMass_le_one m) (by norm_num)).trans
      ((mul_one _).trans_le (one_div_eight_le_counterexampleKernel m x y))
  · let πstar : ProbabilityMeasure (Fin 2) :=
      probOfWeights (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (by rw [Fin.sum_univ_two]; norm_num)
    refine ⟨πstar, fun _ ↦ by simp [πstar], fun y ↦ ?_⟩
    rw [Fin.sum_univ_two]
    fin_cases y <;> simp [πstar, counterexampleKernel_apply, counterexampleBaseMatrix] <;> norm_num
  · intro hLip
    have h := hLip.2 (diracProba 0) (diracProba 1)
    have hlhs : (∑ x : Fin 2, ∑ y : Fin 2,
        |counterexampleKernel (diracProba 0) x y - counterexampleKernel (diracProba 1) x y|) = 3 :=
      by simp [Fin.sum_univ_two, counterexampleKernel_apply, counterexampleBaseMatrix]; norm_num
    have hrhs : l1Dist (diracProba (0 : Fin 2)) (diracProba (1 : Fin 2)) = 2 := by
      simp [l1Dist_eq_sum, Fin.sum_univ_two]; norm_num
    linarith

end Counterexample

end Papers.arxiv_2304_01384
