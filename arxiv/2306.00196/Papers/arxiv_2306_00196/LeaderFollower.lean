module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yige Hong, Qiaomin Xie, Yudong Chen, Weina
   Wang, "Restless Bandits with Average Reward: Breaking the Uniform Global Attractor
   Assumption", arXiv:2306.00196 (v3), https://arxiv.org/abs/2306.00196v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.MarkovChain.Unichain
public import Papers.arxiv_2306_00196.VirtualAdvice

import PaperLib.Probability.CoveringHittingTimes.TailBounds

/-!
# Leader-and-Follower Synchronization Dynamics and Poisson Drift Equations

This module formalizes the two-armed leader-and-follower system, synchronization stopping time,
finite-synchronization-time condition (`HasFiniteSyncTime`), first-step Poisson equations, and
state-pair synchronization potential from Section 4.1 and Appendix E
of `arXiv:2306.00196v3`:

1. **Leader-and-follower state space and synchronization stopping time (Eq. (9))**:
   `LFState`, `syncSet`, `stateSyncSet`, `syncTime`, and `isStoppingTime_syncTime`.
2. **Leader-and-follower Markov chain and finite synchronization time**: `leaderFollowerMatrix`,
`leaderFollowerKernel`,
   `isClosedSet_syncSet_leaderFollowerKernel`, `meanSyncTime`, `HasFiniteSyncTime`,
   `realMeanSyncTime`, `maxMeanSyncTime`, and the first-step Poisson equations
   `meanSyncTime_eq_one_add_sum_of_notMem` and `realMeanSyncTime_eq_one_add_sum_of_notMem`.
3. **State-pair synchronization potential and one-step Poisson drift**: `statePairSyncPotential`,
   `statePairSyncPotential_self`, `one_step_statePairSyncPotential_eq`, and
   `realMeanSyncTime_le_match_add_ite`.

## Main declarations

* `Papers.arxiv_2306_00196.LFState`, `Papers.arxiv_2306_00196.syncSet`,
  `Papers.arxiv_2306_00196.stateSyncSet`, `Papers.arxiv_2306_00196.syncTime`,
  `Papers.arxiv_2306_00196.isStoppingTime_syncTime`
* `Papers.arxiv_2306_00196.leaderFollowerMatrix`,
  `Papers.arxiv_2306_00196.isStochasticMatrix_leaderFollowerMatrix`,
  `Papers.arxiv_2306_00196.leaderFollowerKernel`,
  `Papers.arxiv_2306_00196.isClosedSet_syncSet_leaderFollowerKernel`
* `Papers.arxiv_2306_00196.meanSyncTime`, `Papers.arxiv_2306_00196.HasFiniteSyncTime`,
  `Papers.arxiv_2306_00196.realMeanSyncTime`, `Papers.arxiv_2306_00196.maxMeanSyncTime`,
  `Papers.arxiv_2306_00196.meanSyncTime_eq_one_add_sum_of_notMem`,
  `Papers.arxiv_2306_00196.realMeanSyncTime_eq_one_add_sum_of_notMem`
* `Papers.arxiv_2306_00196.statePairSyncPotential`,
  `Papers.arxiv_2306_00196.one_step_statePairSyncPotential_eq`,
  `Papers.arxiv_2306_00196.realMeanSyncTime_le_match_add_ite`

## Source correspondence

* `RB-Break-UGAP-neurips23f.tex`:
  Section 4.1, Eq. (9), Assumption 1.
* `DT-proof-neurips23f.tex`:
  Lemma 4 (Poisson equation and coupling structure).

## Formalization notes

See `Papers/arxiv_2306_00196/README.md` (`## Formalization Notes`) and `DiscreteCounterexample.lean`
for the boundary case $(s, a, s, \widehat{a})$ with $a \neq \widehat{a}$, where `syncSet` uses joint
state-action synchronization $\{(s, a, \widehat{s}, \widehat{a}) : s = \widehat{s} \wedge
a = \widehat{a}\}$ to match Algorithm 1 (`FTVA`, line 12) and preserve the disagreement-period
domination bound.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_00196

/-! ### Part 1: Leader-and-Follower State Space and Synchronization Stopping Time -/

section LeaderFollowerTypes

/-- State-action quadruple $(s, a, \widehat{s}, \widehat{a}) \in \mathbb{S} \times \{0, 1\} \times
\mathbb{S} \times \{0, 1\}$ for the two-armed leader-and-follower system. -/
abbrev LFState (S : Type*) := S × Fin 2 × S × Fin 2

/-- Synchronized state-action target set $\{(s, a, \widehat{s}, \widehat{a}) : s = \widehat{s}
\wedge a = \widehat{a}\}$. -/
@[expose]
def syncSet (S : Type*) : Set (LFState S) :=
  {x | x.1 = x.2.2.1 ∧ x.2.1 = x.2.2.2}

lemma syncSet_def (S : Type*) : syncSet S = {x : LFState S | x.1 = x.2.2.1 ∧ x.2.1 = x.2.2.2} := rfl

@[simp, grind =]
lemma mem_syncSet_iff {S : Type*} (x : LFState S) :
    x ∈ syncSet S ↔ x.1 = x.2.2.1 ∧ x.2.1 = x.2.2.2 := Iff.rfl

/-- State-synchronized set $\{(s, a, \widehat{s}, \widehat{a}) : s = \widehat{s}\}$. -/
@[expose]
def stateSyncSet (S : Type*) : Set (LFState S) :=
  {x | x.1 = x.2.2.1}

lemma stateSyncSet_def (S : Type*) : stateSyncSet S = {x : LFState S | x.1 = x.2.2.1} := rfl

@[simp, grind =]
lemma mem_stateSyncSet_iff {S : Type*} (x : LFState S) :
    x ∈ stateSyncSet S ↔ x.1 = x.2.2.1 := Iff.rfl

/-- Joint state-action synchronization implies state synchronization. -/
theorem syncSet_subset_stateSyncSet (S : Type*) : syncSet S ⊆ stateSyncSet S := fun _ hx ↦ hx.1

/-- Pathwise synchronization time $\tau^{\mathrm{sync}}$, defined as the first entrance time of the
leader-and-follower trajectory `ω : ℕ → LFState S` into `syncSet S`. -/
@[expose]
noncomputable def syncTime (S : Type*) (ω : ℕ → LFState S) : WithTop ℕ :=
  MeasureTheory.hittingAfter (fun n w ↦ w n) (syncSet S) 0 ω

lemma syncTime_def (S : Type*) :
    syncTime S = MeasureTheory.hittingAfter (fun n (w : ℕ → LFState S) ↦ w n) (syncSet S) 0 := rfl

@[simp, grind =]
lemma syncTime_apply {S : Type*} (ω : ℕ → LFState S) :
    syncTime S ω = MeasureTheory.hittingAfter (fun n w ↦ w n) (syncSet S) 0 ω := rfl

end LeaderFollowerTypes

section LeaderFollowerMatrixDef
variable {S : Type*} [DecidableEq S]

/-- Transition matrix of the leader-and-follower Markov chain on `LFState S`. -/
@[expose]
def leaderFollowerMatrix (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) :
    Matrix (LFState S) (LFState S) ℝ :=
  Matrix.of fun x y ↦
    coupledArmStep P x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.2.1 *
      (if y.2.1 = y.2.2.2 then π y.2.2.1 y.2.2.2 else 0)

lemma leaderFollowerMatrix_def (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) :
    leaderFollowerMatrix P π =
      Matrix.of fun x y ↦
        coupledArmStep P x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.2.1 *
          (if y.2.1 = y.2.2.2 then π y.2.2.1 y.2.2.2 else 0) := rfl

@[simp, grind =]
lemma leaderFollowerMatrix_apply (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (x y : LFState S) : leaderFollowerMatrix P π x y =
      coupledArmStep P x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.2.1 *
        (if y.2.1 = y.2.2.2 then π y.2.2.1 y.2.2.2 else 0) := rfl

/-- Once the leader-and-follower system is in `syncSet S`, the transition probability to any state
outside `syncSet S` is zero. -/
theorem leaderFollowerMatrix_eq_zero_of_mem_syncSet_of_notMem (P : S → Fin 2 → S → ℝ)
    (π : Matrix S (Fin 2) ℝ) {x y : LFState S} (hx : x ∈ syncSet S) (hy : y ∉ syncSet S) :
    leaderFollowerMatrix P π x y = 0 := by
  rw [mem_syncSet_iff] at hx hy
  rw [leaderFollowerMatrix_apply, coupledArmStep_apply]
  simp only [hx, and_self, ↓reduceIte]
  by_cases hstate : y.1 = y.2.2.1
  · have hact : y.2.1 ≠ y.2.2.2 := fun h ↦ hy ⟨hstate, h⟩
    simp [hstate, hact]
  · simp [hstate]
end LeaderFollowerMatrixDef

section SyncStoppingTime
variable {S : Type*} [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- The synchronization time `syncTime S` is a stopping time with respect to the canonical
coordinate filtration `Filtration.piLE`. -/
theorem isStoppingTime_syncTime :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ LFState S)) (syncTime S) :=
  Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
    (DiscreteMeasurableSpace.forall_measurableSet (syncSet S))
end SyncStoppingTime

/-! ### Part 2: Leader-and-Follower Markov Kernel and Finite Synchronization Time -/

section LeaderFollowerKernelAndSync
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `leaderFollowerMatrix P π` is a row-stochastic matrix whenever `P` is an MDP transition kernel
and `π` is row-stochastic. -/
theorem isStochasticMatrix_leaderFollowerMatrix {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) :
    IsStochasticMatrix (leaderFollowerMatrix P π) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [leaderFollowerMatrix_apply]
    refine mul_nonneg (coupledArmStep_nonneg hP x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.2.1) ?_
    split_ifs
    · exact hπ.nonneg y.2.2.1 y.2.2.2
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, leaderFollowerMatrix_apply]
    have h1 (s' : S) :
        ∑ a' : Fin 2, ∑ sHat' : S, ∑ aHat' : Fin 2,
            coupledArmStep P x.1 x.2.1 x.2.2.1 x.2.2.2 s' sHat' *
              (if a' = aHat' then π sHat' aHat' else 0) =
          ∑ sHat' : S, coupledArmStep P x.1 x.2.1 x.2.2.1 x.2.2.2 s' sHat' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun sHat' _ ↦ ?_
      rw [Finset.sum_comm]
      have ha (aHat' : Fin 2) :
          ∑ a' : Fin 2,
              coupledArmStep P x.1 x.2.1 x.2.2.1 x.2.2.2 s' sHat' *
                (if a' = aHat' then π sHat' aHat' else 0) =
            coupledArmStep P x.1 x.2.1 x.2.2.1 x.2.2.2 s' sHat' * π sHat' aHat' := by
        rw [← Finset.mul_sum]; simp
      simp_rw [ha, ← Finset.mul_sum, hπ.row_sum sHat', mul_one]
    simp_rw [h1, sum_virtual_coupledArmStep_eq hP, hP.sum_eq_one]

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Canonical Markov kernel on `LFState S` associated with `leaderFollowerMatrix P π`. -/
@[expose]
noncomputable def leaderFollowerKernel {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) : Kernel (LFState S) (LFState S) :=
  Matrix.rowStochastic.toKernel (isStochasticMatrix_leaderFollowerMatrix hP hπ).toRowStochastic

lemma leaderFollowerKernel_def {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) : leaderFollowerKernel hP hπ =
      Matrix.rowStochastic.toKernel
        (isStochasticMatrix_leaderFollowerMatrix hP hπ).toRowStochastic := rfl

/-- `leaderFollowerKernel hP hπ` is a Markov kernel. -/
instance isMarkovKernel_leaderFollowerKernel {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) :
    IsMarkovKernel (leaderFollowerKernel hP hπ) := by
  rw [leaderFollowerKernel_def]; infer_instance

/-- Singleton transition mass of `leaderFollowerKernel hP hπ` equals
`ENNReal.ofReal (leaderFollowerMatrix P π x y)`. -/
@[simp, grind =]
theorem leaderFollowerKernel_apply_singleton {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) (x y : LFState S) :
    leaderFollowerKernel hP hπ x {y} = ENNReal.ofReal (leaderFollowerMatrix P π x y) := by
  rw [leaderFollowerKernel_def, Matrix.rowStochastic.toKernel_apply_singleton]; rfl

/-- `syncSet S` is an absorbing closed set under `leaderFollowerKernel hP hπ`. -/
theorem isClosedSet_syncSet_leaderFollowerKernel {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) :
    (leaderFollowerKernel hP hπ).IsClosedSet (syncSet S) := by
  rw [Kernel.isClosedSet_def]
  intro x hx
  rw [measure_null_iff_singleton (Set.to_countable (syncSet S)ᶜ)]
  intro y hy
  rw [leaderFollowerKernel_apply_singleton,
    leaderFollowerMatrix_eq_zero_of_mem_syncSet_of_notMem P π hx hy, ENNReal.ofReal_zero]

/-- Expected synchronization time $\mathbb{E}[\tau^{\mathrm{sync}}(s, a, \widehat{s}, \widehat{a})]$
valued in `ℝ≥0∞`, defined via `Kernel.meanSetHittingTime` for `leaderFollowerKernel hP hπ` and
target set `syncSet S`. -/
@[expose]
noncomputable def meanSyncTime {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) (x : LFState S) : ℝ≥0∞ :=
  (leaderFollowerKernel hP hπ).meanSetHittingTime (syncSet S) x

lemma meanSyncTime_def {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) :
    meanSyncTime hP hπ = (leaderFollowerKernel hP hπ).meanSetHittingTime (syncSet S) := rfl

@[simp, grind =]
lemma meanSyncTime_apply {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) (x : LFState S) :
    meanSyncTime hP hπ x = (leaderFollowerKernel hP hπ).meanSetHittingTime (syncSet S) x := rfl

/-- Finite expected synchronization time condition (`SA`) for a single-armed policy `π`: for every
initial state-action quadruple $x = (s, a, \widehat{s}, \widehat{a}) \in \mathrm{LFState}(S)$, the
expected synchronization time `meanSyncTime hP hπ x` is finite (`< ⊤`). -/
@[expose]
def HasFiniteSyncTime {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) : Prop :=
  ∀ x : LFState S, meanSyncTime hP hπ x < ⊤

lemma hasFiniteSyncTime_def {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) :
    HasFiniteSyncTime hP hπ = (∀ x : LFState S, meanSyncTime hP hπ x < ⊤) := rfl

@[simp, grind =]
lemma hasFiniteSyncTime_iff {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) :
    HasFiniteSyncTime hP hπ ↔ ∀ x : LFState S, meanSyncTime hP hπ x < ⊤ := Iff.rfl

/-- Under `HasFiniteSyncTime hP hπ`, `meanSyncTime hP hπ x ≠ ⊤` for every `x : LFState S`. -/
theorem HasFiniteSyncTime.meanSyncTime_ne_top {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {hP : IsMDPTransitionKernel P} {hπ : IsStochasticMatrix π} (hSA : HasFiniteSyncTime hP hπ)
    (x : LFState S) : meanSyncTime hP hπ x ≠ ⊤ := (hSA x).ne

/-- Under `HasFiniteSyncTime hP hπ` on a finite state space `S`, the supremum
`⨆ x : LFState S, meanSyncTime hP hπ x` is strictly less than `⊤`. -/
theorem HasFiniteSyncTime.iSup_meanSyncTime_lt_top {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {hP : IsMDPTransitionKernel P} {hπ : IsStochasticMatrix π} (hSA : HasFiniteSyncTime hP hπ) :
    (⨆ x : LFState S, meanSyncTime hP hπ x) < ⊤ := by
  rcases isEmpty_or_nonempty (LFState S) with hEmpty | hNonempty
  · simp
  · obtain ⟨x₀, hx₀⟩ := Finite.exists_max (meanSyncTime hP hπ)
    exact (iSup_le hx₀).trans_lt (hSA x₀)

/-- Real-valued expected synchronization time
$\mathbb{E}[\tau^{\mathrm{sync}}(s, a, \widehat{s}, \widehat{a})]$ from initial state-action
quadruple `x : LFState S`. -/
@[expose]
noncomputable def realMeanSyncTime {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) (x : LFState S) : ℝ :=
  (meanSyncTime hP hπ x).toReal

lemma realMeanSyncTime_def {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) :
    realMeanSyncTime hP hπ = fun x ↦ (meanSyncTime hP hπ x).toReal := rfl

@[simp, grind =]
lemma realMeanSyncTime_apply {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) (x : LFState S) :
    realMeanSyncTime hP hπ x = (meanSyncTime hP hπ x).toReal := rfl

/-- `realMeanSyncTime hP hπ x` is always nonnegative. -/
theorem realMeanSyncTime_nonneg {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) (x : LFState S) :
    0 ≤ realMeanSyncTime hP hπ x := ENNReal.toReal_nonneg

/-- Real-valued worst-case expected synchronization time
$\overline{\tau}^{\mathrm{sync}}_{\max} = \max_{x \in \mathrm{LFState}(S)}
\mathbb{E}[\tau^{\mathrm{sync}}(x)]$. -/
@[expose]
noncomputable def maxMeanSyncTime {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) : ℝ :=
  (⨆ x : LFState S, meanSyncTime hP hπ x).toReal

lemma maxMeanSyncTime_def {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) :
    maxMeanSyncTime hP hπ = (⨆ x : LFState S, meanSyncTime hP hπ x).toReal := rfl

/-- `maxMeanSyncTime hP hπ` is always nonnegative. -/
theorem maxMeanSyncTime_nonneg {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) :
    0 ≤ maxMeanSyncTime hP hπ := ENNReal.toReal_nonneg

/-- Under `HasFiniteSyncTime hP hπ`, `meanSyncTime hP hπ x` is recovered from its real projection
via `ENNReal.ofReal`. -/
theorem meanSyncTime_eq_ofReal_toReal {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {hP : IsMDPTransitionKernel P} {hπ : IsStochasticMatrix π} (hSA : HasFiniteSyncTime hP hπ)
    (x : LFState S) : meanSyncTime hP hπ x = ENNReal.ofReal (meanSyncTime hP hπ x).toReal :=
  (ENNReal.ofReal_toReal (hSA.meanSyncTime_ne_top x)).symm

/-- Under `HasFiniteSyncTime hP hπ`, every initial quadruple `x : LFState S` has
`(meanSyncTime hP hπ x).toReal ≤ maxMeanSyncTime hP hπ`. -/
theorem toReal_meanSyncTime_le_maxMeanSyncTime {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {hP : IsMDPTransitionKernel P} {hπ : IsStochasticMatrix π} (hSA : HasFiniteSyncTime hP hπ)
    (x : LFState S) : (meanSyncTime hP hπ x).toReal ≤ maxMeanSyncTime hP hπ :=
  ENNReal.toReal_mono hSA.iSup_meanSyncTime_lt_top.ne (le_iSup (meanSyncTime hP hπ) x)

/-- Under `HasFiniteSyncTime hP hπ`, `realMeanSyncTime hP hπ x ≤ maxMeanSyncTime hP hπ` for every
`x : LFState S`. -/
theorem realMeanSyncTime_le_maxMeanSyncTime {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {hP : IsMDPTransitionKernel P} {hπ : IsStochasticMatrix π} (hSA : HasFiniteSyncTime hP hπ)
    (x : LFState S) : realMeanSyncTime hP hπ x ≤ maxMeanSyncTime hP hπ :=
  toReal_meanSyncTime_le_maxMeanSyncTime hSA x

/-- Starting in `syncSet S`, the expected synchronization time `meanSyncTime hP hπ x` is zero. -/
theorem meanSyncTime_eq_zero_of_mem {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) {x : LFState S}
    (hx : x ∈ syncSet S) : meanSyncTime hP hπ x = 0 :=
  (leaderFollowerKernel hP hπ).meanSetHittingTime_eq_zero_of_mem
    (DiscreteMeasurableSpace.forall_measurableSet (syncSet S)) hx

/-- Starting in `syncSet S`, `realMeanSyncTime hP hπ x = 0`. -/
theorem realMeanSyncTime_eq_zero_of_mem {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) {x : LFState S}
    (hx : x ∈ syncSet S) : realMeanSyncTime hP hπ x = 0 := by
  rw [realMeanSyncTime_apply, meanSyncTime_eq_zero_of_mem hP hπ hx, ENNReal.toReal_zero]

/-- First-step Poisson equation for `meanSyncTime` (`ℝ≥0∞` form): starting outside `syncSet S`,
`meanSyncTime hP hπ x` equals `1` plus the one-step transition expectation under
`leaderFollowerMatrix P π`. -/
theorem meanSyncTime_eq_one_add_sum_of_notMem {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) {x : LFState S}
    (hx : x ∉ syncSet S) : meanSyncTime hP hπ x =
      1 + ∑ y : LFState S,
        ENNReal.ofReal (leaderFollowerMatrix P π x y) * meanSyncTime hP hπ y := by
  rw [meanSyncTime_apply,
    (leaderFollowerKernel hP hπ).meanSetHittingTime_eq_one_add_lintegral
      (DiscreteMeasurableSpace.forall_measurableSet (syncSet S)) hx, lintegral_fintype]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [leaderFollowerKernel_apply_singleton, meanSyncTime_apply, mul_comm]

/-- First-step Poisson equation for `realMeanSyncTime`: under `HasFiniteSyncTime hP hπ`, for every
initial state-action quadruple `x ∉ syncSet S`, `realMeanSyncTime hP hπ x = 1 + ∑ y,
leaderFollowerMatrix P π x y * realMeanSyncTime hP hπ y`. -/
theorem realMeanSyncTime_eq_one_add_sum_of_notMem {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} {hP : IsMDPTransitionKernel P} {hπ : IsStochasticMatrix π}
    (hSA : HasFiniteSyncTime hP hπ) {x : LFState S} (hx : x ∉ syncSet S) :
    realMeanSyncTime hP hπ x =
      1 + ∑ y : LFState S, leaderFollowerMatrix P π x y * realMeanSyncTime hP hπ y := by
  have hterm_ne_top (y : LFState S) :
      ENNReal.ofReal (leaderFollowerMatrix P π x y) * meanSyncTime hP hπ y ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hSA.meanSyncTime_ne_top y)
  have hsum_ne_top :
      (∑ y : LFState S,
        ENNReal.ofReal (leaderFollowerMatrix P π x y) * meanSyncTime hP hπ y) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun y _ ↦ (hterm_ne_top y).lt_top).ne
  rw [realMeanSyncTime_apply, meanSyncTime_eq_one_add_sum_of_notMem hP hπ hx,
    ENNReal.toReal_add ENNReal.one_ne_top hsum_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_sum fun y _ ↦ hterm_ne_top y]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ((isStochasticMatrix_leaderFollowerMatrix hP hπ).nonneg x y),
    realMeanSyncTime_apply]

end LeaderFollowerKernelAndSync

/-! ### Part 3: State-Pair Synchronization Potential and One-Step Poisson Drift -/

section StatePairSyncPotential
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Expected synchronization time from state pair `(s, sHat)` when the real arm matches the virtual
action `aHat ~ π(sHat, ·)`. -/
@[expose]
noncomputable def statePairSyncPotential {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) (s sHat : S) : ℝ :=
  ∑ aHat : Fin 2, π sHat aHat * realMeanSyncTime hP hπ (s, aHat, sHat, aHat)

lemma statePairSyncPotential_def {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) :
    statePairSyncPotential hP hπ =
      fun s sHat ↦ ∑ aHat : Fin 2, π sHat aHat * realMeanSyncTime hP hπ (s, aHat, sHat, aHat) :=
  rfl

@[simp, grind =]
lemma statePairSyncPotential_apply {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) (s sHat : S) :
    statePairSyncPotential hP hπ s sHat =
      ∑ aHat : Fin 2, π sHat aHat * realMeanSyncTime hP hπ (s, aHat, sHat, aHat) := rfl

/-- When `s = sHat`, `statePairSyncPotential hP hπ s sHat = 0`. -/
theorem statePairSyncPotential_self {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) (s : S) :
    statePairSyncPotential hP hπ s s = 0 := by
  rw [statePairSyncPotential_apply]
  refine Finset.sum_eq_zero fun aHat _ ↦ ?_
  have hmem : (s, aHat, s, aHat) ∈ syncSet S := ⟨rfl, rfl⟩
  rw [realMeanSyncTime_eq_zero_of_mem hP hπ hmem, mul_zero]

/-- One-step Poisson drift identity for `statePairSyncPotential`: under `HasFiniteSyncTime hP hπ`,
for every single-arm state-action quadruple `(s, a, sHat, aHat) : LFState S`,
`1_{(s, a) ≠ (sHat, aHat)} + E[statePairSyncPotential(S', Ŝ')] = realMeanSyncTime(s, a, sHat,
aHat)`. -/
theorem one_step_statePairSyncPotential_eq {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {hP : IsMDPTransitionKernel P} {hπ : IsStochasticMatrix π} (hSA : HasFiniteSyncTime hP hπ)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) :
    (if (s, a) ≠ (sHat, aHat) then (1 : ℝ) else 0) +
        ∑ s' : S, ∑ sHat' : S,
          coupledArmStep P s a sHat aHat s' sHat' * statePairSyncPotential hP hπ s' sHat' =
      realMeanSyncTime hP hπ (s, a, sHat, aHat) := by
  have hsum_lf :
      ∑ y : LFState S,
          leaderFollowerMatrix P π (s, a, sHat, aHat) y * realMeanSyncTime hP hπ y =
        ∑ s' : S, ∑ sHat' : S,
          coupledArmStep P s a sHat aHat s' sHat' * statePairSyncPotential hP hπ s' sHat' := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, leaderFollowerMatrix_apply]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sHat' _ ↦ ?_
    rw [Finset.sum_comm, statePairSyncPotential_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun aHat' _ ↦ ?_
    rw [Finset.sum_eq_single aHat']
    · simp [mul_assoc]
    · intro a' _ ha'; simp [ha']
    · intro ha'; exact (ha' (Finset.mem_univ aHat')).elim
  by_cases hbad : (s, a) = (sHat, aHat)
  · simp only [ne_eq, hbad, not_true_eq_false, ↓reduceIte, zero_add]
    obtain ⟨hs, ha⟩ := Prod.ext_iff.mp hbad
    dsimp only at hs ha
    subst hs; subst ha
    have hmem : (s, a, s, a) ∈ syncSet S := ⟨rfl, rfl⟩
    rw [realMeanSyncTime_eq_zero_of_mem hP hπ hmem]
    refine Finset.sum_eq_zero fun s' _ ↦ Finset.sum_eq_zero fun sHat' _ ↦ ?_
    rw [coupledArmStep_apply]
    simp only [and_self, ↓reduceIte]
    split_ifs with heq
    · subst heq
      rw [statePairSyncPotential_self, mul_zero]
    · exact zero_mul _
  · have hnotMem : (s, a, sHat, aHat) ∉ syncSet S := by
      rw [mem_syncSet_iff]
      rintro ⟨hs, ha⟩
      exact hbad (Prod.ext hs ha)
    simp only [ne_eq, hbad, not_false_eq_true, ↓reduceIte]
    rw [realMeanSyncTime_eq_one_add_sum_of_notMem hSA hnotMem, hsum_lf]

/-- Under `HasFiniteSyncTime hP hπ`, replacing `a` by `aHat` increases `realMeanSyncTime` by at
most `maxMeanSyncTime hP hπ` when `a ≠ aHat` and leaves it unchanged when `a = aHat`. -/
theorem realMeanSyncTime_le_match_add_ite {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {hP : IsMDPTransitionKernel P} {hπ : IsStochasticMatrix π} (hSA : HasFiniteSyncTime hP hπ)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) :
    realMeanSyncTime hP hπ (s, a, sHat, aHat) ≤
      realMeanSyncTime hP hπ (s, aHat, sHat, aHat) +
        (if a ≠ aHat then maxMeanSyncTime hP hπ else 0) := by
  by_cases ha : a = aHat
  · simp only [ne_eq, ha, not_true_eq_false, ↓reduceIte, add_zero, le_rfl]
  · simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte]
    linarith [realMeanSyncTime_le_maxMeanSyncTime hSA (s, a, sHat, aHat),
      realMeanSyncTime_nonneg hP hπ (s, aHat, sHat, aHat)]

end StatePairSyncPotential

end Papers.arxiv_2306_00196
