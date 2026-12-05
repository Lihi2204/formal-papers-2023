module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Meggendorfer, "Correct Approximation
   of Stationary Distributions", arXiv:2301.08137 (v1), https://arxiv.org/abs/2301.08137v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Probability.Kernel.ClosedClass.Basic
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain
public import PaperLib.Probability.MarkovChain.PotentialTheory
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import TauCeti.Probability.Kernel.Matrix.Basic
import TauCeti.Probability.MarkovChain.Reachability

/-!
# Markov Chain Transitions, Reachability, and Value Iteration

This module formalizes the transition-kernel, path-reachability, linear fixpoint, and lower/upper
value-iteration preliminaries from Section 2 (`2_preliminaries.tex`, lines 13–91) and Appendix A.2
(`9_appendix.tex`, lines 45–89) of Tobias Meggendorfer, *Correct Approximation of Stationary
Distributions* (`arXiv:2301.08137v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_08137.transProb`, `transMatrix`, `expectedStep`: transition probabilities,
  row-stochastic transition matrix, and one-step expectation operator.
* `Papers.arxiv_2301_08137.stepReachSet`, `eventualReachSet`, `stepProb`, `reachProb`: path-level
  step and eventual reachability events and their probabilities.
* `Papers.arxiv_2301_08137.cannotReachSet`, `reachBellmanOp`, `reachValueIter`,
  `reachUpperValueIter`: reachability Bellman operator and monotone lower/upper value iteration.
* `Papers.arxiv_2301_08137.reachProb_is_unique_fixpoint`, `tendsto_reachValueIter`,
  `tendsto_reachUpperValueIter`: uniqueness of the reachability fixpoint and convergence of value
  iteration.

## Source correspondence

* `2_preliminaries.tex` lines 13–91 (`eq:reachability_value_fixpoint`, `eq:value_iteration`).
* `9_appendix.tex` lines 45–89 (`app:value_iteration`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_08137

open MeasureTheory ProbabilityTheory Filter Set Topology Matrix
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Transitions, Transition Matrix, Expected Step, and Restricted Chains -/

section Transitions
variable {S : Type*} [MeasurableSpace S]

/-- Transition probability $\delta(s, s')$ from state `s` to state `s'` under kernel `κ`. -/
noncomputable def transProb (κ : Kernel S S) (s s' : S) : ℝ := (κ s).real {s'}
theorem transProb_def (κ : Kernel S S) : transProb κ = fun s s' ↦ (κ s).real {s'} := by rfl
@[simp, grind =] theorem transProb_apply (κ : Kernel S S) (s s' : S) :
    transProb κ s s' = (κ s).real {s'} := by rfl
theorem transProb_nonneg (κ : Kernel S S) (s s' : S) : 0 ≤ transProb κ s s' := measureReal_nonneg
theorem transProb_le_one (κ : Kernel S S) [IsMarkovKernel κ] (s s' : S) :
    transProb κ s s' ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

theorem transProb_ofPMF [Countable S] [DiscreteMeasurableSpace S] (δ : S → PMF S) (s s' : S) :
    transProb (Kernel.ofPMF δ) s s' = (δ s s').toReal := by
  rw [transProb_apply, Measure.real_def, Kernel.ofPMF_apply_singleton]

theorem sum_transProb_eq_one [Fintype S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (s : S) : ∑ s' : S, transProb κ s s' = 1 := by
  have hcoe : (∑ s' : S, (κ.toMatrix s s' : ℝ)) = 1 := by
    exact_mod_cast (Kernel.isStochasticMatrix_toMatrix κ).row_sum s
  refine (Finset.sum_congr rfl fun s' _ ↦ ?_).trans hcoe
  rw [transProb_apply, Measure.real_def, Kernel.toMatrix_apply]; rfl

theorem isProbDist_transProb [Fintype S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (s : S) : IsProbDist (transProb κ s) :=
  ⟨transProb_nonneg κ s, sum_transProb_eq_one κ s⟩

/-- Row transition matrix $P_{s, s'} = \delta(s, s')$ associated with `κ`. -/
noncomputable def transMatrix (κ : Kernel S S) : Matrix S S ℝ := Matrix.of (transProb κ)
theorem transMatrix_def (κ : Kernel S S) : transMatrix κ = Matrix.of (transProb κ) := by rfl
@[simp, grind =] theorem transMatrix_apply (κ : Kernel S S) (s s' : S) :
    transMatrix κ s s' = transProb κ s s' := by rfl

theorem isStochasticMatrix_transMatrix [Fintype S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] : IsStochasticMatrix (transMatrix κ) :=
  (isStochasticMatrix_iff _).mpr ⟨transProb_nonneg κ, sum_transProb_eq_one κ⟩

theorem transMatrix_pow_apply [Fintype S] [DecidableEq S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsFiniteKernel κ] (n : ℕ) (s s' : S) :
    (transMatrix κ ^ n) s s' = ((κ ^ n) s).real {s'} := by
  induction n generalizing s s' with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply, Kernel.one_def, Kernel.id_apply, Measure.real_def,
      Measure.dirac_apply' s (measurableSet_singleton s')]
    by_cases h : s = s' <;> simp [h]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Measure.real_def, Kernel.pow_add_apply_singleton κ n 1 s s',
      pow_one, tsum_fintype, ENNReal.toReal_sum
        (fun c _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [ih s c, transMatrix_apply, transProb_apply, ENNReal.toReal_mul, Measure.real_def,
      Measure.real_def]

/-- Expected one-step value $\delta(s)\langle f \rangle = \sum_{s' \in S} \delta(s, s') f(s')$. -/
noncomputable def expectedStep [Fintype S] (κ : Kernel S S) (s : S) (f : S → ℝ) : ℝ :=
  ∑ s' : S, transProb κ s s' * f s'
theorem expectedStep_def [Fintype S] (κ : Kernel S S) :
    expectedStep κ = fun s f ↦ ∑ s' : S, transProb κ s s' * f s' := by rfl
@[simp, grind =] theorem expectedStep_apply [Fintype S] (κ : Kernel S S) (s : S) (f : S → ℝ) :
    expectedStep κ s f = ∑ s' : S, transProb κ s s' * f s' := by rfl

theorem expectedStep_const [Fintype S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (s : S) (c : ℝ) : expectedStep κ s (fun _ ↦ c) = c := by
  rw [expectedStep_apply, ← Finset.sum_mul, sum_transProb_eq_one, one_mul]

theorem expectedStep_add [Fintype S] (κ : Kernel S S) (s : S) (f g : S → ℝ) :
    expectedStep κ s (f + g) = expectedStep κ s f + expectedStep κ s g := by
  simp only [expectedStep_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem expectedStep_smul [Fintype S] (κ : Kernel S S) (s : S) (c : ℝ) (f : S → ℝ) :
    expectedStep κ s (c • f) = c * expectedStep κ s f := by
  simp only [expectedStep_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem expectedStep_mono [Fintype S] (κ : Kernel S S) (s : S) {f g : S → ℝ}
    (hfg : ∀ s', f s' ≤ g s') : expectedStep κ s f ≤ expectedStep κ s g :=
  Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hfg s') (transProb_nonneg κ s s')

theorem expectedStep_eq_mulVec [Fintype S] (κ : Kernel S S) (s : S) (f : S → ℝ) :
    expectedStep κ s f = (transMatrix κ *ᵥ f) s := by rfl

theorem expectedStep_ofPMF [Fintype S] [DiscreteMeasurableSpace S]
    (δ : S → PMF S) (s : S) (f : S → ℝ) :
    expectedStep (Kernel.ofPMF δ) s f = ∑ s' : S, (δ s s').toReal * f s' := by
  simp only [expectedStep_apply, transProb_ofPMF]

theorem isMarkovKernel_subtype_of_isClosedSet [DiscreteMeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {R : Set S} (hR : κ.IsClosedSet R) :
    IsMarkovKernel (κ.subtype (DiscreteMeasurableSpace.forall_measurableSet R)) :=
  (Kernel.isMarkovKernel_subtype_iff_isClosedSet
    (DiscreteMeasurableSpace.forall_measurableSet R)).mpr hR

@[grind =] theorem transProb_subtype (κ : Kernel S S) {R : Set S}
    (hR_meas : MeasurableSet R) (x y : R) :
    transProb (κ.subtype hR_meas) x y = transProb κ x.1 y.1 := by
  rw [transProb_apply, transProb_apply, Measure.real_def, Measure.real_def,
    Kernel.subtype_apply_singleton]

theorem expectedStep_subtype [Fintype S] {κ : Kernel S S} {R : Set S} [Fintype R]
    (hR_meas : MeasurableSet R) (hR : κ.IsClosedSet R) (x : R) (f : S → ℝ) :
    expectedStep (κ.subtype hR_meas) x (fun y : R ↦ f y.1) = expectedStep κ x.1 f := by
  classical
  simp only [expectedStep_apply, transProb_subtype]
  have hbij : ∑ y : R, transProb κ x.1 y.1 * f y.1 = ∑ z ∈ R.toFinset, transProb κ x.1 z * f z :=
    Finset.sum_bij (fun (y : R) _ ↦ y.1) (fun y _ ↦ Set.mem_toFinset.mpr y.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ⟨⟨z, Set.mem_toFinset.mp hz⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hbij]
  refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
  have hzero : κ x.1 {z} = 0 := nonpos_iff_eq_zero.mp
    ((measure_mono (Set.singleton_subset_iff.mpr (Set.mem_toFinset.not.mp hz))).trans_eq
      ((Kernel.isClosedSet_def κ R).mp hR x.1 x.2))
  simp [transProb_apply, Measure.real_def, hzero]

end Transitions

/-! ### 2. Paths, Step Probabilities, and Reachability -/

section Reachability

/-- Infinite runs visiting target set `T` at step `n`: $\Diamond^{=n} T$. -/
def stepReachSet {S : Type*} (T : Set S) (n : ℕ) : Set (ℕ → S) := {ω | ω n ∈ T}
theorem stepReachSet_def {S : Type*} (T : Set S) (n : ℕ) :
    stepReachSet T n = {ω | ω n ∈ T} := by rfl
@[simp, grind =] theorem mem_stepReachSet_iff {S : Type*} (T : Set S) (n : ℕ) (ω : ℕ → S) :
    ω ∈ stepReachSet T n ↔ ω n ∈ T := by rfl

/-- Infinite runs eventually visiting target set `T`: $\Diamond T$. -/
def eventualReachSet {S : Type*} (T : Set S) : Set (ℕ → S) := ⋃ n : ℕ, stepReachSet T n
theorem eventualReachSet_def {S : Type*} (T : Set S) :
    eventualReachSet T = ⋃ n : ℕ, stepReachSet T n := by rfl
@[simp, grind =] theorem mem_eventualReachSet_iff {S : Type*} (T : Set S) (ω : ℕ → S) :
    ω ∈ eventualReachSet T ↔ ∃ n : ℕ, ω n ∈ T := by simp [eventualReachSet_def]

/-- Equivalence between finite `hittingAfter` from step `0` and `eventualReachSet`. -/
theorem setOf_hittingAfter_zero_ne_top_eq_eventualReachSet {S : Type*} (T : Set S) :
    {ω : ℕ → S | hittingAfter (fun n ω ↦ ω n) T 0 ω ≠ ⊤} = eventualReachSet T := by
  ext ω; simp [hittingAfter_eq_top_iff]

variable {S : Type*} [MeasurableSpace S]

/-- Measurability of `eventualReachSet T` on a discrete measurable state space. -/
theorem measurableSet_eventualReachSet [DiscreteMeasurableSpace S] (T : Set S) :
    MeasurableSet (eventualReachSet T) :=
  MeasurableSet.iUnion fun n ↦
    (DiscreteMeasurableSpace.forall_measurableSet T).preimage (measurable_pi_apply n)

/-- Probability $\pi^n_{\mathsf{M}, s_0}(s)$ of being in state `s` after `n` steps from `s₀`. -/
noncomputable def stepProb (κ : Kernel S S) (s₀ : S) (n : ℕ) (s : S) : ℝ := ((κ ^ n) s₀).real {s}
theorem stepProb_def (κ : Kernel S S) : stepProb κ = fun s₀ n s ↦ ((κ ^ n) s₀).real {s} := by rfl
theorem stepProb_apply (κ : Kernel S S) (s₀ : S) (n : ℕ) (s : S) :
    stepProb κ s₀ n s = ((κ ^ n) s₀).real {s} := by rfl

@[simp] theorem stepProb_zero [DecidableEq S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) (s₀ s : S) : stepProb κ s₀ 0 s = if s = s₀ then 1 else 0 := by
  rw [stepProb_apply, pow_zero, Kernel.one_def, Kernel.id_apply, Measure.real_def,
    Measure.dirac_apply' s₀ (measurableSet_singleton s)]
  by_cases h : s = s₀ <;> simp [h]

theorem stepProb_succ_eq_vecMul [Fintype S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (s₀ : S) (n : ℕ) :
    stepProb κ s₀ (n + 1) = stepProb κ s₀ n ᵥ* transMatrix κ := by
  ext s
  rw [stepProb_apply, Measure.real_def, Kernel.pow_add_apply_singleton κ n 1 s₀ s, pow_one,
    tsum_fintype, ENNReal.toReal_sum
      (fun c _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  simp [vecMul, dotProduct, ENNReal.toReal_mul, stepProb_apply, Measure.real_def]

theorem isProbDist_stepProb [Fintype S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (s₀ : S) (n : ℕ) : IsProbDist (stepProb κ s₀ n) :=
  isProbDist_transProb (κ ^ n) s₀

theorem stepProb_eq_markovChainLaw [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (s₀ : S) (n : ℕ) (s : S) :
    stepProb κ s₀ n s = (markovChainLaw (Measure.dirac s₀) κ).real (stepReachSet {s} n) := by
  change stepProb κ s₀ n s = (markovChainLaw (Measure.dirac s₀) κ).real {ω | ω n = s}
  rw [Measure.real_def, Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.dirac_bind (κ ^ n).measurable, stepProb_apply, Measure.real_def]

/-- Unbounded reachability probability $\mathsf{Pr}_{\mathsf{M}, s}[\Diamond T]$. -/
noncomputable def reachProb (κ : Kernel S S) [IsMarkovKernel κ] (T : Set S) (s : S) : ℝ :=
  (κ.entranceProb T s).toReal
theorem reachProb_def (κ : Kernel S S) [IsMarkovKernel κ] (T : Set S) (s : S) :
    reachProb κ T s = (κ.entranceProb T s).toReal := by rfl
theorem reachProb_eq_markovChainLaw (κ : Kernel S S) [IsMarkovKernel κ] (T : Set S) (s : S) :
    reachProb κ T s = (markovChainLaw (Measure.dirac s) κ).real (eventualReachSet T) := by
  rw [reachProb_def, Kernel.entranceProb_def, setOf_hittingAfter_zero_ne_top_eq_eventualReachSet,
    Measure.real_def]
theorem reachProb_nonneg (κ : Kernel S S) [IsMarkovKernel κ] (T : Set S) (s : S) :
    0 ≤ reachProb κ T s := ENNReal.toReal_nonneg
theorem reachProb_le_one (κ : Kernel S S) [IsMarkovKernel κ] (T : Set S) (s : S) :
    reachProb κ T s ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (κ.entranceProb_le_one T s)
@[simp] theorem reachProb_empty (κ : Kernel S S) [IsMarkovKernel κ] (s : S) :
    reachProb κ ∅ s = 0 := by simp [reachProb_def]
@[simp] theorem reachProb_univ (κ : Kernel S S) [IsMarkovKernel κ] (s : S) :
    reachProb κ Set.univ s = 1 := by simp [reachProb_def]

theorem reachProb_of_mem [DiscreteMeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    {T : Set S} {s : S} (hs : s ∈ T) : reachProb κ T s = 1 := by
  rw [reachProb_def,
    κ.entranceProb_eq_one_of_mem (DiscreteMeasurableSpace.forall_measurableSet T) hs,
    ENNReal.toReal_one]

theorem reachProb_eq_expectedStep_of_notMem [Fintype S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {T : Set S} {s : S} (hs : s ∉ T) :
    reachProb κ T s = expectedStep κ s (reachProb κ T) := by
  rw [reachProb_def,
    κ.entranceProb_eq_transitionOp_of_notMem (DiscreteMeasurableSpace.forall_measurableSet T) hs,
    Kernel.transitionOp_apply, lintegral_fintype, ENNReal.toReal_sum (fun y _ ↦ ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (κ.entranceProb_le_one T y)) (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ENNReal.toReal_mul, mul_comm, transProb_apply, Measure.real_def, reachProb_def]

theorem reachProb_eq_expectedStep_of_isClosedSet [Fintype S] [DiscreteMeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {T : Set S} (hT : κ.IsClosedSet T) (s : S) :
    reachProb κ T s = expectedStep κ s (reachProb κ T) := by
  by_cases hs : s ∈ T
  · rw [reachProb_of_mem κ hs, expectedStep_apply]
    have hterm (s' : S) : transProb κ s s' * reachProb κ T s' = transProb κ s s' := by
      by_cases hs' : s' ∈ T
      · rw [reachProb_of_mem κ hs', mul_one]
      · have hzero : κ s {s'} = 0 := nonpos_iff_eq_zero.mp
          ((measure_mono (Set.singleton_subset_iff.mpr hs')).trans_eq
            ((Kernel.isClosedSet_def κ T).mp hT s hs))
        simp [transProb_apply, Measure.real_def, hzero]
    simp_rw [hterm]; exact (sum_transProb_eq_one κ s).symm
  · exact reachProb_eq_expectedStep_of_notMem κ hs

end Reachability

/-! ### 3. Reachability Linear System and Lower/Upper Value Iteration -/

section ValueIteration
variable {S : Type*} [MeasurableSpace S]

/-- Set $S_0$ of states that cannot reach target set `T` along any finite path. -/
def cannotReachSet (κ : Kernel S S) (T : Set S) : Set S := {s : S | ¬ ∃ t ∈ T, κ.Reaches s t}
theorem cannotReachSet_def (κ : Kernel S S) (T : Set S) :
    cannotReachSet κ T = {s : S | ¬ ∃ t ∈ T, κ.Reaches s t} := by rfl
@[simp, grind =] theorem mem_cannotReachSet_iff (κ : Kernel S S) (T : Set S) (s : S) :
    s ∈ cannotReachSet κ T ↔ ¬ ∃ t ∈ T, κ.Reaches s t := by rfl
theorem disjoint_cannotReachSet (κ : Kernel S S) (T : Set S) : Disjoint T (cannotReachSet κ T) :=
  Set.disjoint_left.mpr fun s hs hnot ↦ hnot ⟨s, hs, Kernel.Reaches.refl s⟩

theorem mem_cannotReachSet_iff_reachProb_eq_zero [Countable S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (T : Set S) (s : S) :
    s ∈ cannotReachSet κ T ↔ reachProb κ T s = 0 := by
  rw [mem_cannotReachSet_iff, reachProb_eq_markovChainLaw, Measure.real_def,
    ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)]
  refine ⟨fun hnot ↦ measure_eq_zero_iff_ae_notMem.mpr ?_, fun hzero ⟨t, ht, hst⟩ ↦ ?_⟩
  · filter_upwards [markovChainLaw_dirac_ae_apply_zero κ s,
      κ.ae_forall_reaches (Measure.dirac s)] with ω h0 hreach hmem
    obtain ⟨n, hn⟩ := (mem_eventualReachSet_iff T ω).mp hmem
    exact hnot ⟨ω n, hn, h0 ▸ hreach 0 n (Nat.zero_le n)⟩
  · obtain ⟨n, hn⟩ := (Kernel.reaches_def s t).mp hst
    have hle := (measure_mono (s := {ω : ℕ → S | ω n = t}) (fun ω hω ↦
      (mem_eventualReachSet_iff T ω).mpr ⟨n, hω.symm ▸ ht⟩)).trans_eq hzero
    rw [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (κ ^ n).measurable] at hle
    exact hn.ne' (nonpos_iff_eq_zero.mp hle)

variable [Fintype S]

/-- Bellman operator for reachability: `1` on `T`, `0` on `cannotReachSet κ T`, and
`expectedStep κ s v` otherwise. -/
noncomputable def reachBellmanOp (κ : Kernel S S) (T : Set S) (v : S → ℝ) (s : S) : ℝ := by
  classical exact if s ∈ T then 1 else if s ∈ cannotReachSet κ T then 0 else expectedStep κ s v
theorem reachBellmanOp_def (κ : Kernel S S) (T : Set S) (v : S → ℝ) (s : S)
    [Decidable (s ∈ T)] [Decidable (s ∈ cannotReachSet κ T)] : reachBellmanOp κ T v s =
      if s ∈ T then 1 else if s ∈ cannotReachSet κ T then 0 else expectedStep κ s v := by
  unfold reachBellmanOp; congr

@[simp, grind =] theorem reachBellmanOp_of_mem (κ : Kernel S S) (T : Set S) (v : S → ℝ) {s : S}
    (hs : s ∈ T) : reachBellmanOp κ T v s = 1 := by
  classical rw [reachBellmanOp_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h]

@[simp, grind =] theorem reachBellmanOp_of_mem_cannotReachSet (κ : Kernel S S) (T : Set S)
    (v : S → ℝ) {s : S} (hs : s ∈ cannotReachSet κ T) : reachBellmanOp κ T v s = 0 := by
  classical
  have hsT : s ∉ T := Set.disjoint_right.mp (disjoint_cannotReachSet κ T) hs
  rw [reachBellmanOp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hsT,
    ite_eq_left_iff.mpr fun h ↦ absurd hs h]

@[simp, grind =] theorem reachBellmanOp_of_notMem (κ : Kernel S S) (T : Set S) (v : S → ℝ) {s : S}
    (hsT : s ∉ T) (hs0 : s ∉ cannotReachSet κ T) :
    reachBellmanOp κ T v s = expectedStep κ s v := by
  classical rw [reachBellmanOp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hsT,
    ite_eq_right_iff.mpr fun h ↦ absurd h hs0]

theorem reachBellmanOp_mono (κ : Kernel S S) (T : Set S) {u v : S → ℝ}
    (huv : ∀ s, u s ≤ v s) (s : S) : reachBellmanOp κ T u s ≤ reachBellmanOp κ T v s := by
  by_cases hsT : s ∈ T
  · simp [hsT]
  · by_cases hs0 : s ∈ cannotReachSet κ T
    · simp [hs0]
    · rw [reachBellmanOp_of_notMem κ T u hsT hs0, reachBellmanOp_of_notMem κ T v hsT hs0]
      exact expectedStep_mono κ s huv

theorem reachBellmanOp_reachProb [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (T : Set S) (s : S) :
    reachBellmanOp κ T (reachProb κ T) s = reachProb κ T s := by
  by_cases hsT : s ∈ T
  · rw [reachBellmanOp_of_mem κ T _ hsT, reachProb_of_mem κ hsT]
  · by_cases hs0 : s ∈ cannotReachSet κ T
    · rw [reachBellmanOp_of_mem_cannotReachSet κ T _ hs0,
        (mem_cannotReachSet_iff_reachProb_eq_zero κ T s).mp hs0]
    · rw [reachBellmanOp_of_notMem κ T _ hsT hs0, reachProb_eq_expectedStep_of_notMem κ hsT]

private noncomputable def reachHomOp (κ : Kernel S S) (T : Set S) (w : S → ℝ) (s : S) : ℝ := by
  classical exact if s ∈ T ∨ s ∈ cannotReachSet κ T then 0 else expectedStep κ s w

private theorem tendsto_iterate_reachHomOp_one [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (T : Set S) (s : S) :
    Tendsto (fun k : ℕ ↦ (reachHomOp κ T)^[k] 1 s) atTop (𝓝 0) := by
  classical
  have hmono {u v : S → ℝ} (huv : ∀ x, u x ≤ v x) (x : S) :
      reachHomOp κ T u x ≤ reachHomOp κ T v x := by
    dsimp [reachHomOp]; split_ifs; exacts [le_rfl, expectedStep_mono κ x huv]
  have he_nonneg (k : ℕ) : ∀ x, 0 ≤ (reachHomOp κ T)^[k] 1 x := by
    induction k with
    | zero => exact fun _ ↦ zero_le_one
    | succ k ih =>
      intro x; rw [Function.iterate_succ_apply']; dsimp [reachHomOp]; split_ifs
      exacts [le_rfl, Finset.sum_nonneg fun y _ ↦ mul_nonneg (transProb_nonneg κ x y) (ih y)]
  have he_anti (x : S) : Antitone (fun k ↦ (reachHomOp κ T)^[k] 1 x) := by
    have hstep (k : ℕ) : ∀ y, (reachHomOp κ T)^[k + 1] 1 y ≤ (reachHomOp κ T)^[k] 1 y := by
      induction k with
      | zero =>
        intro y; dsimp [reachHomOp]; split_ifs
        exacts [zero_le_one, (expectedStep_const κ y 1).le]
      | succ k ih =>
        intro y
        rw [congr_fun (Function.iterate_succ_apply' (reachHomOp κ T) (k + 1) 1) y,
          congr_fun (Function.iterate_succ_apply' (reachHomOp κ T) k 1) y]
        exact hmono ih y
    exact antitone_nat_of_succ_le fun k ↦ hstep k x
  let u : S → ℝ := fun x ↦ ⨅ k : ℕ, (reachHomOp κ T)^[k] 1 x
  have hlim (x : S) : Tendsto (fun k : ℕ ↦ (reachHomOp κ T)^[k] 1 x) atTop (𝓝 (u x)) :=
    tendsto_atTop_ciInf (he_anti x) ⟨0, Set.forall_mem_range.mpr fun k ↦ he_nonneg k x⟩
  have hu_fix (x : S) : u x = reachHomOp κ T u x := by
    refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (hlim x)) ?_
    simp_rw [fun k ↦ congr_fun (Function.iterate_succ_apply' (reachHomOp κ T) k 1) x]
    dsimp [reachHomOp]; split_ifs
    exacts [tendsto_const_nhds,
      tendsto_finsetSum Finset.univ fun y _ ↦ tendsto_const_nhds.mul (hlim y)]
  suffices hu0 : u s = 0 from hu0 ▸ hlim s
  by_contra hne
  have hus_pos : 0 < u s := lt_of_le_of_ne (le_ciInf fun k ↦ he_nonneg k s) (Ne.symm hne)
  let M : ℝ := Finset.univ.sup' ⟨s, Finset.mem_univ s⟩ u
  have hM_pos : 0 < M := hus_pos.trans_le (Finset.le_sup' u (Finset.mem_univ s))
  obtain ⟨x₀, _, hx₀M⟩ := Finset.exists_mem_eq_sup' ⟨s, Finset.mem_univ s⟩ u
  have hu_zero {z : S} (hz : z ∈ T ∨ z ∈ cannotReachSet κ T) : u z = 0 := by
    rw [hu_fix z]; dsimp [reachHomOp]; exact ite_eq_left_iff.mpr fun h ↦ absurd hz h
  have hclosed : κ.IsClosedSet {x : S | u x = M} := by
    rw [Kernel.isClosedSet_def]; intro x hx
    have hx_not : ¬ (x ∈ T ∨ x ∈ cannotReachSet κ T) := fun hor ↦ by
      linarith [hu_zero hor, show u x = M from hx]
    have hux : u x = expectedStep κ x u := by
      rw [hu_fix x]; dsimp [reachHomOp]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx_not
    have hsum_eq : ∑ y : S, transProb κ x y * (M - u y) = 0 := by
      have hid : ∑ y : S, transProb κ x y * (M - u y) =
          expectedStep κ x (fun _ ↦ M) - expectedStep κ x u := by
        simp [expectedStep_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hid, expectedStep_const κ x M, ← hux]; linarith [show u x = M from hx]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ mul_nonneg
      (transProb_nonneg κ x y) (sub_nonneg.mpr (Finset.le_sup' u (Finset.mem_univ y)))).mp hsum_eq
    have hcompl : ({x : S | u x = M}ᶜ : Set S) =
        ⋃ y ∈ Finset.univ.filter (fun y ↦ u y ≠ M), {y} := by ext y; simp
    rw [hcompl]
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun y hy ↦ ?_
    have htp : transProb κ x y = 0 := (mul_eq_zero.mp (hterm y (Finset.mem_univ y))).resolve_right
      (sub_ne_zero.mpr (Finset.mem_filter.mp hy).2.symm)
    rwa [transProb_apply, Measure.real_def, ENNReal.toReal_eq_zero_iff,
      or_iff_left (measure_ne_top _ _)] at htp
  have hx₀_not : x₀ ∉ cannotReachSet κ T := fun h0 ↦ by linarith [hu_zero (Or.inr h0)]
  obtain ⟨t, htT, hreach⟩ := not_not.mp ((mem_cannotReachSet_iff κ T x₀).not.mp hx₀_not)
  have htM := hclosed.mem_of_reaches (DiscreteMeasurableSpace.forall_measurableSet _) hx₀M.symm
    hreach
  linarith [hu_zero (Or.inl htT), show u t = M from htM]

/-- Global attractivity of `reachBellmanOp`: starting from any `v₀`, iterates converge to
`reachProb κ T`. -/
theorem tendsto_iterate_reachBellmanOp [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (T : Set S) (v₀ : S → ℝ) (s : S) :
    Tendsto (fun k : ℕ ↦ (reachBellmanOp κ T)^[k] v₀ s) atTop (𝓝 (reachProb κ T s)) := by
  classical
  let C : ℝ := ∑ x : S, |v₀ x - reachProb κ T x|
  have hbound (k : ℕ) : ∀ x,
      |(reachBellmanOp κ T)^[k] v₀ x - reachProb κ T x| ≤ C * (reachHomOp κ T)^[k] 1 x := by
    induction k with
    | zero =>
      intro x; simp only [Function.iterate_zero_apply, Pi.one_apply, mul_one]
      exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (v₀ y - reachProb κ T y))
        (Finset.mem_univ x)
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← reachBellmanOp_reachProb κ T x]
      by_cases hxT : x ∈ T
      · simp [hxT, reachHomOp]
      · by_cases hx0 : x ∈ cannotReachSet κ T
        · simp [hx0, reachHomOp]
        · rw [reachBellmanOp_of_notMem κ T _ hxT hx0, reachBellmanOp_of_notMem κ T _ hxT hx0]
          have hhom : reachHomOp κ T ((reachHomOp κ T)^[k] 1) x =
              expectedStep κ x ((reachHomOp κ T)^[k] 1) := by
            dsimp [reachHomOp]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hxT, hx0⟩)
          rw [hhom]
          have hsub : expectedStep κ x ((reachBellmanOp κ T)^[k] v₀) -
              expectedStep κ x (reachProb κ T) = ∑ y : S, transProb κ x y *
                ((reachBellmanOp κ T)^[k] v₀ y - reachProb κ T y) := by
            simp [expectedStep_apply, mul_sub, Finset.sum_sub_distrib]
          calc |expectedStep κ x ((reachBellmanOp κ T)^[k] v₀) -
                expectedStep κ x (reachProb κ T)|
              ≤ ∑ y : S, transProb κ x y *
                  |(reachBellmanOp κ T)^[k] v₀ y - reachProb κ T y| := by
                rw [hsub]; refine (Finset.abs_sum_le_sum_abs _ _).trans_eq
                  (Finset.sum_congr rfl fun y _ ↦ ?_)
                rw [abs_mul, abs_of_nonneg (transProb_nonneg κ x y)]
            _ ≤ ∑ y : S, transProb κ x y * (C * (reachHomOp κ T)^[k] 1 y) :=
                Finset.sum_le_sum fun y _ ↦
                  mul_le_mul_of_nonneg_left (ih y) (transProb_nonneg κ x y)
            _ = C * expectedStep κ x ((reachHomOp κ T)^[k] 1) := by
                simp only [expectedStep_apply, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlim0 : Tendsto (fun k : ℕ ↦ C * (reachHomOp κ T)^[k] 1 s) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C)).mul (tendsto_iterate_reachHomOp_one κ T s)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ by rw [Real.norm_eq_abs]; exact hbound k s) hlim0)

/-- Uniqueness of the reachability linear fixpoint system (`eq:reachability_value_fixpoint`). -/
theorem reachProb_is_unique_fixpoint [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (T : Set S) (f : S → ℝ) :
    (∀ s : S, reachBellmanOp κ T f s = f s) ↔ f = reachProb κ T := by
  refine ⟨fun hfix ↦ funext fun s ↦ ?_, fun h s ↦ h ▸ reachBellmanOp_reachProb κ T s⟩
  have hconst : Tendsto (fun k : ℕ ↦ (reachBellmanOp κ T)^[k] f s) atTop (𝓝 (f s)) := by
    simp_rw [Function.iterate_fixed (funext hfix)]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hconst (tendsto_iterate_reachBellmanOp κ T f s)

/-- Classical lower reachability value iteration starting from `0` (`eq:value_iteration`). -/
noncomputable def reachValueIter (κ : Kernel S S) (T : Set S) : ℕ → S → ℝ
  | 0 => 0
  | k + 1 => reachBellmanOp κ T (reachValueIter κ T k)
@[simp, grind =] theorem reachValueIter_zero (κ : Kernel S S) (T : Set S) :
    reachValueIter κ T 0 = 0 := by rfl
@[simp, grind =] theorem reachValueIter_succ (κ : Kernel S S) (T : Set S) (k : ℕ) :
    reachValueIter κ T (k + 1) = reachBellmanOp κ T (reachValueIter κ T k) := by rfl

theorem monotone_reachValueIter (κ : Kernel S S) (T : Set S) : Monotone (reachValueIter κ T) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  induction k with
  | zero =>
    intro s; by_cases hsT : s ∈ T
    · simp [hsT]
    · by_cases hs0 : s ∈ cannotReachSet κ T <;> simp [hsT, hs0]
  | succ k ih => exact reachBellmanOp_mono κ T ih

theorem reachValueIter_le_reachProb [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (T : Set S) (k : ℕ) (s : S) :
    reachValueIter κ T k s ≤ reachProb κ T s := by
  induction k generalizing s with
  | zero => exact reachProb_nonneg κ T s
  | succ k ih =>
    rw [reachValueIter_succ, ← reachBellmanOp_reachProb κ T s]; exact reachBellmanOp_mono κ T ih s

theorem tendsto_reachValueIter [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (T : Set S) (s : S) :
    Tendsto (fun k : ℕ ↦ reachValueIter κ T k s) atTop (𝓝 (reachProb κ T s)) := by
  have heq (k : ℕ) : reachValueIter κ T k = (reachBellmanOp κ T)^[k] 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [reachValueIter_succ, ih, Function.iterate_succ_apply']
  exact (tendsto_iterate_reachBellmanOp κ T 0 s).congr fun k ↦ (congr_fun (heq k) s).symm

/-- Upper interval value iteration starting from `0` on `cannotReachSet κ T` and `1` elsewhere. -/
noncomputable def reachUpperValueIter (κ : Kernel S S) (T : Set S) : ℕ → S → ℝ
  | 0 => fun s ↦ by classical exact if s ∈ cannotReachSet κ T then 0 else 1
  | k + 1 => reachBellmanOp κ T (reachUpperValueIter κ T k)
theorem reachUpperValueIter_zero_of_mem_cannotReachSet (κ : Kernel S S) (T : Set S) {s : S}
    (hs : s ∈ cannotReachSet κ T) : reachUpperValueIter κ T 0 s = 0 := by
  classical dsimp [reachUpperValueIter]; exact ite_eq_left_iff.mpr fun h ↦ absurd hs h
theorem reachUpperValueIter_zero_of_notMem_cannotReachSet (κ : Kernel S S) (T : Set S) {s : S}
    (hs : s ∉ cannotReachSet κ T) : reachUpperValueIter κ T 0 s = 1 := by
  classical dsimp [reachUpperValueIter]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hs
@[simp, grind =] theorem reachUpperValueIter_succ (κ : Kernel S S) (T : Set S) (k : ℕ) :
    reachUpperValueIter κ T (k + 1) = reachBellmanOp κ T (reachUpperValueIter κ T k) := by rfl

theorem antitone_reachUpperValueIter [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (T : Set S) : Antitone (reachUpperValueIter κ T) := by
  have hv0 (s' : S) : reachUpperValueIter κ T 0 s' ≤ 1 := by
    by_cases h : s' ∈ cannotReachSet κ T
    · rw [reachUpperValueIter_zero_of_mem_cannotReachSet κ T h]; exact zero_le_one
    · rw [reachUpperValueIter_zero_of_notMem_cannotReachSet κ T h]
  refine antitone_nat_of_succ_le fun k ↦ ?_
  induction k with
  | zero =>
    intro s; by_cases hs0 : s ∈ cannotReachSet κ T
    · rw [reachUpperValueIter_succ, reachBellmanOp_of_mem_cannotReachSet κ T _ hs0,
        reachUpperValueIter_zero_of_mem_cannotReachSet κ T hs0]
    · rw [reachUpperValueIter_zero_of_notMem_cannotReachSet κ T hs0, reachUpperValueIter_succ]
      by_cases hsT : s ∈ T
      · rw [reachBellmanOp_of_mem κ T _ hsT]
      · rw [reachBellmanOp_of_notMem κ T _ hsT hs0]
        exact (expectedStep_mono κ s hv0).trans_eq (expectedStep_const κ s 1)
  | succ k ih => exact reachBellmanOp_mono κ T ih

theorem reachProb_le_reachUpperValueIter [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (T : Set S) (k : ℕ) (s : S) :
    reachProb κ T s ≤ reachUpperValueIter κ T k s := by
  induction k generalizing s with
  | zero =>
    by_cases hs0 : s ∈ cannotReachSet κ T
    · rw [reachUpperValueIter_zero_of_mem_cannotReachSet κ T hs0,
        (mem_cannotReachSet_iff_reachProb_eq_zero κ T s).mp hs0]
    · rw [reachUpperValueIter_zero_of_notMem_cannotReachSet κ T hs0]; exact reachProb_le_one κ T s
  | succ k ih =>
    rw [reachUpperValueIter_succ, ← reachBellmanOp_reachProb κ T s]
    exact reachBellmanOp_mono κ T ih s

theorem tendsto_reachUpperValueIter [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (T : Set S) (s : S) :
    Tendsto (fun k : ℕ ↦ reachUpperValueIter κ T k s) atTop (𝓝 (reachProb κ T s)) := by
  have heq (k : ℕ) :
      reachUpperValueIter κ T k = (reachBellmanOp κ T)^[k] (reachUpperValueIter κ T 0) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [reachUpperValueIter_succ, ih, Function.iterate_succ_apply']
  exact (tendsto_iterate_reachBellmanOp κ T (reachUpperValueIter κ T 0) s).congr fun k ↦
    (congr_fun (heq k) s).symm

end ValueIteration

end Papers.arxiv_2301_08137
