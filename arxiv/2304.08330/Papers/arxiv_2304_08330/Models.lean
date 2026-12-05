module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Liu, Andrea Turrini, Moritz Hahn, Bai
   Xue, Lijun Zhang, "Scenario Approach for Parametric Markov Models", arXiv:2304.08330,
   https://arxiv.org/abs/2304.08330. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Probabilistic and Parametric Markov Models, Rewards, and PRCTL

This module formalizes Section 2 of Ying Liu, Andrea Turrini, Moritz Hahn, Bai Xue, and
Lijun Zhang, *Scenario Approach for Parametric Markov Models* (`arXiv:2304.08330`):

- Labelled discrete-time Markov chains (`DTMC`, Definition 1, `main.tex:291-305`), bridged
  directly to `Cslib.Probability.MarkovChain` and `TauCeti.Probability.markovChainLaw` to define
  the cylinder probability measure on infinite paths (`main.tex:326-336`).
- Discrete-time Markov reward models (`DTMRM`, Definition 2, `main.tex:320-323`) and expected
  cumulative reachability rewards (`main.tex:338-347`).
- Probabilistic Reward CTL (`PRCTL`) state and path formulas, semantics, measurability of path
  events, and quantitative queries (`main.tex:350-376`).
- Parameter domains, uniform parameter distributions, multivariate rational functions,
  parametric DTMCs and DTMRMs (`ParametricDTMC`, `ParametricDTMRM`, Definitions 3–4,
  `main.tex:389-401`), and the graph-preserving assumption (`IsGraphPreserving`, Assumption 1,
  `main.tex:403-407`).

## Main definitions

* `Papers.arxiv_2304_08330.DTMC`: labelled discrete-time Markov chain.
* `Papers.arxiv_2304_08330.DTMRM`: discrete-time Markov reward model.
* `Papers.arxiv_2304_08330.StateFormula`, `Papers.arxiv_2304_08330.PathFormula`: PRCTL syntax.
* `Papers.arxiv_2304_08330.ParameterDomain`: hyperrectangle parameter domain with volume and
  uniform probability measure.
* `Papers.arxiv_2304_08330.ParametricDTMC`, `Papers.arxiv_2304_08330.ParametricDTMRM`:
  parametric Markov models and their instantiations.
* `Papers.arxiv_2304_08330.ParametricDTMC.IsGraphPreserving`: graph-preservation assumption.

## Main results

* `Papers.arxiv_2304_08330.DTMC.pathMeasure_cylinder`: exact product formula for cylinder-set
  probabilities (`main.tex:333`).
* `Papers.arxiv_2304_08330.DTMRM.measurable_cumRewardRV`: measurability of the cumulative reward
  random variable `X^T`.
* `Papers.arxiv_2304_08330.measurableSet_satPath`: measurability of PRCTL path-formula events.
* `Papers.arxiv_2304_08330.ParametricDTMC.IsGraphPreserving.reachable_iff`: reachability in the
  underlying graph is invariant across all parameter evaluations (`main.tex:407`).
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2304_08330

/-! ### Section 2.1: Probabilistic Models (Definitions 1 & 2) -/

/-- A (labelled) discrete-time Markov chain (DTMC) `D = (S, s̄, P, L)` over a finite state space
`S` and finite set of atomic propositions `AP` (Definition 1, `main.tex:291-305`). -/
@[ext]
structure DTMC (S AP : Type*) [Fintype S] [Fintype AP] where
  /-- The initial state `s̄ ∈ S`. -/
  init : S
  /-- The transition probability function `P : S × S → [0, 1]`. -/
  trans : S → S → ℝ
  /-- Every transition probability is nonnegative. -/
  trans_nonneg : ∀ s s', 0 ≤ trans s s'
  /-- Outgoing transition probabilities from each state sum to `1`. -/
  trans_sum_one : ∀ s, ∑ s' : S, trans s s' = 1
  /-- The atomic-proposition labelling function `L : S → 2^AP`. -/
  label : S → Set AP

namespace DTMC

/-- The cylinder set `Cyl(w)` of all infinite paths with prefix `w : Fin (n + 1) → S`
(`main.tex:332`). -/
def cylinder {S : Type*} {n : ℕ} (w : Fin (n + 1) → S) : Set (ℕ → S) :=
  {π : ℕ → S | ∀ i : Fin (n + 1), π i.1 = w i}

theorem measurableSet_cylinder {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {n : ℕ} (w : Fin (n + 1) → S) :
    MeasurableSet (cylinder w) := by
  have heq : cylinder w = ⋂ i : Fin (n + 1), (fun π : ℕ → S => π i.1) ⁻¹' {w i} := by
    ext π
    simp [cylinder]
  rw [heq]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i.1) (MeasurableSet.singleton (w i))

variable {S AP : Type*} [Fintype S] [Fintype AP]

/-- Every transition probability of a DTMC lies in `[0, 1]`. -/
theorem trans_le_one (D : DTMC S AP) (s s' : S) : D.trans s s' ≤ 1 := by
  calc
    D.trans s s' ≤ ∑ t : S, D.trans s t :=
      Finset.single_le_sum (fun t _ => D.trans_nonneg s t) (Finset.mem_univ s')
    _ = 1 := D.trans_sum_one s

/-- The underlying directed graph of a DTMC has edge `(s, s')` iff `P(s, s') > 0`
(`main.tex:306`). -/
def underlyingGraph (D : DTMC S AP) (s s' : S) : Prop :=
  0 < D.trans s s'

/-- One-step transition distribution from state `s` as a `PMF S`. -/
noncomputable def toPMF (D : DTMC S AP) (s : S) : PMF S :=
  ⟨fun s' => ENNReal.ofReal (D.trans s s'), by
    have hsum : ∑ s' : S, ENNReal.ofReal (D.trans s s') = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s' _ => D.trans_nonneg s s'),
        D.trans_sum_one s, ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

@[simp]
theorem toPMF_apply (D : DTMC S AP) (s s' : S) :
    D.toPMF s s' = ENNReal.ofReal (D.trans s s') := by
  rfl

/-- Bridge from `DTMC` to the upstream `Cslib.Probability.MarkovChain` carrier. -/
noncomputable def toMarkovChain (D : DTMC S AP) : Cslib.Probability.MarkovChain S :=
  ⟨D.toPMF⟩

@[simp]
theorem toMarkovChain_apply (D : DTMC S AP) (s : S) :
    D.toMarkovChain s = D.toPMF s := by
  rfl

/-- One-step Markov kernel associated with a DTMC via `TauCeti`'s `Kernel.ofPMF`. -/
noncomputable def transitionKernel [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (D : DTMC S AP) : Kernel S S :=
  Kernel.ofPMF D.toPMF

instance instIsMarkovKernelTransitionKernel [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (D : DTMC S AP) : IsMarkovKernel D.transitionKernel := by
  unfold transitionKernel
  infer_instance

theorem transitionKernel_apply_singleton [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (D : DTMC S AP) (s s' : S) :
    D.transitionKernel s {s'} = ENNReal.ofReal (D.trans s s') := by
  simp [transitionKernel, Kernel.ofPMF_apply_singleton]

/-- Probability measure `Pr_s^D` over infinite paths `ℕ → S` starting from state `s`, constructed
via `TauCeti.Probability.markovChainLaw` (`main.tex:332-336`). -/
noncomputable def pathMeasure [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (D : DTMC S AP) (s : S) : Measure (ℕ → S) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac s) D.transitionKernel

instance instIsProbabilityMeasurePathMeasure [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (D : DTMC S AP) (s : S) : IsProbabilityMeasure (D.pathMeasure s) := by
  unfold pathMeasure
  infer_instance

/-- An infinite path `π : ℕ → S` is valid in `D` if every step has strictly positive transition
probability (`main.tex:327`). -/
def IsValidPath (D : DTMC S AP) (π : ℕ → S) : Prop :=
  ∀ i : ℕ, 0 < D.trans (π i) (π (i + 1))

/-- A finite path `w : Fin (n + 1) → S` of `n + 1` states is valid in `D` (`main.tex:327-330`). -/
def IsValidFinPath (D : DTMC S AP) {n : ℕ} (w : Fin (n + 1) → S) : Prop :=
  ∀ i : Fin n, 0 < D.trans (w i.castSucc) (w i.succ)

/-- Exact cylinder-set probability formula (`main.tex:333`):
`Pr_s^D(Cyl(w)) = δ_s(w₀) · ∏_{i=0}^{n-1} P(w_i, w_{i+1})`. -/
theorem pathMeasure_cylinder [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (D : DTMC S AP) (s : S) {n : ℕ} (w : Fin (n + 1) → S) :
    D.pathMeasure s (cylinder w) =
      ({w 0} : Set S).indicator (fun _ => (1 : ℝ≥0∞)) s *
        ∏ i : Fin n, ENNReal.ofReal (D.trans (w i.castSucc) (w i.succ)) := by
  classical
  have hmeas : Measurable (fun π : ℕ → S => fun i : Fin (n + 1) => π i.1) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  have hpre : (fun π : ℕ → S => fun i : Fin (n + 1) => π i.1) ⁻¹' {w} = cylinder w := by
    ext π
    simp [cylinder, funext_iff]
  have hmap :
      ((D.pathMeasure s).map (fun π : ℕ → S => fun i : Fin (n + 1) => π i.1)) {w} =
        D.pathMeasure s (cylinder w) := by
    rw [Measure.map_apply hmeas (MeasurableSet.singleton w), hpre]
  rw [← hmap]
  unfold pathMeasure
  rw [TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton (ν := Measure.dirac s)
    (κ := D.transitionKernel) n w]
  simp only [Measure.dirac_apply' _ (MeasurableSet.singleton (w 0)),
    transitionKernel_apply_singleton]
  rfl

end DTMC

/-- A reward structure `r : S ∪ (S × S) → ℝ≥0` assigning nonnegative rewards to states and
transitions (Definition 2, `main.tex:320-323`). -/
@[ext]
structure RewardStructure (S : Type*) where
  /-- State reward `r(s) ≥ 0`. -/
  stateReward : S → ℝ≥0
  /-- Transition reward `r(s, s') ≥ 0`. -/
  transReward : S → S → ℝ≥0

/-- Step-counting reward structure `c(s) = 0`, `c(s, s') = 1` (`main.tex:324`). -/
def stepCountReward (S : Type*) : RewardStructure S where
  stateReward _ := 0
  transReward _ _ := 1

/-- A discrete-time Markov reward model (DTMRM) `R = (D, r)` (Definition 2, `main.tex:320-323`). -/
@[ext]
structure DTMRM (S AP : Type*) [Fintype S] [Fintype AP] where
  /-- Underlying discrete-time Markov chain `D`. -/
  dtmc : DTMC S AP
  /-- Nonnegative state and transition reward structure `r`. -/
  reward : RewardStructure S

namespace DTMRM

variable {S AP : Type*} [Fintype S] [Fintype AP]

/-- Cumulative reachability reward random variable `X^T : (ℕ → S) → ℝ≥0∞` (`main.tex:341-346`):
`0` if `π₀ ∈ T`, `∞` if `π` never enters `T`, and
`∑_{i=0}^{min{n | π_n ∈ T} - 1} (r(π_i) + r(π_i, π_{i+1}))` otherwise. -/
noncomputable def cumRewardRV (R : DTMRM S AP) (T : Set S) (π : ℕ → S) : ℝ≥0∞ := by
  classical
  exact if h : ∃ n : ℕ, π n ∈ T then
    ∑ i ∈ Finset.range (Nat.find h),
      ((R.reward.stateReward (π i) : ℝ≥0∞) + (R.reward.transReward (π i) (π (i + 1)) : ℝ≥0∞))
  else
    ⊤

theorem cumRewardRV_of_mem_zero (R : DTMRM S AP) {T : Set S} {π : ℕ → S} (h0 : π 0 ∈ T) :
    R.cumRewardRV T π = 0 := by
  classical
  have h : ∃ n, π n ∈ T := ⟨0, h0⟩
  have hfind : Nat.find h = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' h h0)
  simp [cumRewardRV, h, hfind]

theorem cumRewardRV_of_never_mem (R : DTMRM S AP) {T : Set S} {π : ℕ → S}
    (hnever : ∀ n, π n ∉ T) :
    R.cumRewardRV T π = ⊤ := by
  classical
  have h : ¬ ∃ n, π n ∈ T := by push Not; exact hnever
  simp [cumRewardRV, h]

theorem cumRewardRV_of_first_hit (R : DTMRM S AP) {T : Set S} {π : ℕ → S} {k : ℕ}
    (hk : π k ∈ T) (hprev : ∀ i < k, π i ∉ T) :
    R.cumRewardRV T π =
      ∑ i ∈ Finset.range k,
        ((R.reward.stateReward (π i) : ℝ≥0∞) +
          (R.reward.transReward (π i) (π (i + 1)) : ℝ≥0∞)) := by
  classical
  have h : ∃ n, π n ∈ T := ⟨k, hk⟩
  have hfind : Nat.find h = k := le_antisymm (Nat.find_min' h hk) <| by
    by_contra hlt
    exact hprev (Nat.find h) (not_le.mp hlt) (Nat.find_spec h)
  simp [cumRewardRV, h, hfind]

/-- Measurability of the cumulative reachability reward random variable `X^T`. -/
@[fun_prop]
theorem measurable_cumRewardRV [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (R : DTMRM S AP) (T : Set S) :
    Measurable (R.cumRewardRV T) := by
  classical
  let hitAt (k : ℕ) : Set (ℕ → S) := {π | (∀ i < k, π i ∉ T) ∧ π k ∈ T}
  have hmeas_hitAt : ∀ k, MeasurableSet (hitAt k) := fun k => by
    have h1 : MeasurableSet {π : ℕ → S | ∀ i < k, π i ∉ T} := by
      have : {π : ℕ → S | ∀ i < k, π i ∉ T} =
          ⋂ i : Fin k, (fun π : ℕ → S => π i.1) ⁻¹' Tᶜ := by
        ext π
        simp [Fin.forall_iff]
      rw [this]
      exact MeasurableSet.iInter fun i =>
        (measurable_pi_apply i.1) MeasurableSet.of_discrete
    have h2 : MeasurableSet {π : ℕ → S | π k ∈ T} :=
      (measurable_pi_apply k) MeasurableSet.of_discrete
    exact h1.inter h2
  let neverHit : Set (ℕ → S) := {π | ∀ n, π n ∉ T}
  have hmeas_never : MeasurableSet neverHit := by
    have : neverHit = ⋂ n : ℕ, (fun π : ℕ → S => π n) ⁻¹' Tᶜ := by
      ext π; simp [neverHit]
    rw [this]
    exact MeasurableSet.iInter fun n => (measurable_pi_apply n) MeasurableSet.of_discrete
  let partialSum (k : ℕ) (π : ℕ → S) : ℝ≥0∞ :=
    ∑ i ∈ Finset.range k,
      ((R.reward.stateReward (π i) : ℝ≥0∞) + (R.reward.transReward (π i) (π (i + 1)) : ℝ≥0∞))
  have hmeas_ps : ∀ k, Measurable (partialSum k) := fun k => by
    refine Finset.measurable_sum _ fun i _ => ?_
    have h1 : Measurable (fun π : ℕ → S => (R.reward.stateReward (π i) : ℝ≥0∞)) :=
      (Measurable.of_discrete (f := fun s : S => (R.reward.stateReward s : ℝ≥0∞))).comp
        (measurable_pi_apply i)
    have h2 : Measurable (fun π : ℕ → S => (R.reward.transReward (π i) (π (i + 1)) : ℝ≥0∞)) :=
      show Measurable ((fun p : S × S => (R.reward.transReward p.1 p.2 : ℝ≥0∞)) ∘
          fun π : ℕ → S => (π i, π (i + 1))) from
        Measurable.of_discrete.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply (i + 1)))
    exact h1.add h2
  have heq : R.cumRewardRV T = fun π =>
      (⨆ k : ℕ, (hitAt k).indicator (partialSum k) π) +
        neverHit.indicator (fun _ => (⊤ : ℝ≥0∞)) π := by
    ext π
    by_cases h : ∃ n, π n ∈ T
    · have hnot : π ∉ neverHit := by
        simpa [neverHit] using h
      rw [Set.indicator_of_notMem hnot, add_zero]
      set k := Nat.find h
      have hk : π ∈ hitAt k := ⟨fun i hi => Nat.find_min h hi, Nat.find_spec h⟩
      have huniq : ∀ j, j ≠ k → π ∉ hitAt j := fun j hjk hj => by
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · exact hk.1 j hlt hj.2
        · exact hj.1 k hgt hk.2
      have hsup : (⨆ j : ℕ, (hitAt j).indicator (partialSum j) π) = partialSum k π := by
        refine le_antisymm ?_ ?_
        · refine iSup_le fun j => ?_
          by_cases hjk : j = k
          · subst hjk; rw [Set.indicator_of_mem hk]
          · rw [Set.indicator_of_notMem (huniq j hjk)]; exact bot_le
        · calc
            partialSum k π = (hitAt k).indicator (partialSum k) π :=
              (Set.indicator_of_mem hk (partialSum k)).symm
            _ ≤ ⨆ j : ℕ, (hitAt j).indicator (partialSum j) π :=
                le_iSup (fun j => (hitAt j).indicator (partialSum j) π) k
      rw [hsup]
      exact R.cumRewardRV_of_first_hit hk.2 hk.1
    · have hmem : π ∈ neverHit := by
        simpa [neverHit] using h
      have hnone : ∀ j, π ∉ hitAt j := fun j hj => h ⟨j, hj.2⟩
      have hsup0 : (⨆ j : ℕ, (hitAt j).indicator (partialSum j) π) = 0 := by
        simp [Set.indicator_of_notMem (hnone _)]
      rw [hsup0, zero_add, Set.indicator_of_mem hmem]
      exact R.cumRewardRV_of_never_mem (by simpa [neverHit] using h)
  rw [heq]
  exact (Measurable.iSup fun k => (hmeas_ps k).indicator (hmeas_hitAt k)).add
    (measurable_const.indicator hmeas_never)

/-- Expected cumulative reward `ExpRew_s^R(T) = ∫⁻ π, X^T(π) dPr_s^D(π)` (`main.tex:338-347`). -/
noncomputable def expCumReward [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (R : DTMRM S AP) (s : S) (T : Set S) : ℝ≥0∞ :=
  ∫⁻ π, R.cumRewardRV T π ∂(R.dtmc.pathMeasure s)

end DTMRM

/-! ### Section 2.2: Probabilistic Reward Logic PRCTL (`main.tex:350-376`) -/

/-- Comparison operator `⋈ ∈ {<, ≤, ≥, >}` for PRCTL probability and reward bounds
(`main.tex:360`). -/
inductive ComparisonOp
  | lt
  | le
  | ge
  | gt
  deriving DecidableEq

/-- Semantics of a PRCTL comparison operator on any linearly ordered type. -/
def ComparisonOp.eval {α : Type*} [LinearOrder α] : ComparisonOp → α → α → Prop
  | .lt, x, y => x < y
  | .le, x, y => x ≤ y
  | .ge, x, y => y ≤ x
  | .gt, x, y => y < x

section PRCTL

universe uAP

mutual
  /-- PRCTL state formulas (`main.tex:356`):
  `φ ::= a | ¬φ | φ ∧ φ | P_{⋈ p}(ψ) | R_{⋈ r}(F φ)`. -/
  inductive StateFormula (AP : Type uAP)
    | atom (a : AP)
    | neg (φ : StateFormula AP)
    | and (φ₁ φ₂ : StateFormula AP)
    | prob (op : ComparisonOp) (p : Set.Icc (0 : ℝ) 1) (ψ : PathFormula AP)
    | rew (op : ComparisonOp) (r : ℝ≥0) (φ : StateFormula AP)

  /-- PRCTL path formulas (`main.tex:357`):
  `ψ ::= X φ | φ U φ | φ U^{≤ k} φ`. -/
  inductive PathFormula (AP : Type uAP)
    | next (φ : StateFormula AP)
    | untilF (φ₁ φ₂ : StateFormula AP)
    | boundedUntil (k : ℕ) (φ₁ φ₂ : StateFormula AP)
end

/-- Derived disjunction `φ₁ ∨ φ₂ = ¬(¬φ₁ ∧ ¬φ₂)` (`main.tex:364`). -/
def StateFormula.or {AP : Type uAP} (φ₁ φ₂ : StateFormula AP) : StateFormula AP :=
  .neg (.and (.neg φ₁) (.neg φ₂))

/-- Derived truth `tt = a ∨ ¬a` given an atomic proposition `a ∈ AP` (`main.tex:364`). -/
def StateFormula.tt {AP : Type uAP} (a : AP) : StateFormula AP :=
  StateFormula.or (.atom a) (.neg (.atom a))

/-- Derived eventually path operator `F φ = tt U φ` (`main.tex:364`). -/
def PathFormula.eventually {AP : Type uAP} (a : AP) (φ : StateFormula AP) : PathFormula AP :=
  .untilF (StateFormula.tt a) φ

mutual
  /-- Predicate identifying the PCTL fragment (PRCTL without the `R_{⋈ r}` operator,
  `main.tex:365`). -/
  def StateFormula.IsPCTL {AP : Type uAP} : StateFormula AP → Prop
    | .atom _ => True
    | .neg φ => φ.IsPCTL
    | .and φ₁ φ₂ => φ₁.IsPCTL ∧ φ₂.IsPCTL
    | .prob _ _ ψ => ψ.IsPCTL
    | .rew _ _ _ => False

  /-- Predicate identifying PCTL path formulas. -/
  def PathFormula.IsPCTL {AP : Type uAP} : PathFormula AP → Prop
    | .next φ => φ.IsPCTL
    | .untilF φ₁ φ₂ => φ₁.IsPCTL ∧ φ₂.IsPCTL
    | .boundedUntil _ φ₁ φ₂ => φ₁.IsPCTL ∧ φ₂.IsPCTL
end

mutual
  /-- PRCTL state satisfaction relation `s ⊨ φ` on a DTMRM `R` (`main.tex:367-370`). -/
  noncomputable def satState {S : Type*} {AP : Type uAP} [Fintype S] [Fintype AP]
      [MeasurableSpace S] [DiscreteMeasurableSpace S]
      (R : DTMRM S AP) : StateFormula AP → S → Prop
    | .atom a, s => a ∈ R.dtmc.label s
    | .neg φ, s => ¬ satState R φ s
    | .and φ₁ φ₂, s => satState R φ₁ s ∧ satState R φ₂ s
    | .prob op p ψ, s =>
      op.eval (R.dtmc.pathMeasure s {π | satPath R ψ π}) (ENNReal.ofReal p.1)
    | .rew op r φ, s =>
      op.eval (R.expCumReward s {s' | satState R φ s'}) (r : ℝ≥0∞)

  /-- PRCTL path satisfaction relation `π ⊨ ψ` on a DTMRM `R` (`main.tex:367-370`). -/
  noncomputable def satPath {S : Type*} {AP : Type uAP} [Fintype S] [Fintype AP]
      [MeasurableSpace S] [DiscreteMeasurableSpace S]
      (R : DTMRM S AP) : PathFormula AP → (ℕ → S) → Prop
    | .next φ, π => satState R φ (π 1)
    | .untilF φ₁ φ₂, π => ∃ n : ℕ, satState R φ₂ (π n) ∧ ∀ i < n, satState R φ₁ (π i)
    | .boundedUntil k φ₁ φ₂, π =>
      ∃ n ≤ k, satState R φ₂ (π n) ∧ ∀ i < n, satState R φ₁ (π i)
end

/-- Model-level satisfaction `R ⊨ φ` iff `s̄ ⊨ φ` (`main.tex:371`). -/
def modelSat {S : Type*} {AP : Type uAP} [Fintype S] [Fintype AP]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (R : DTMRM S AP) (φ : StateFormula AP) : Prop :=
  satState R φ R.dtmc.init

/-- Measurability of the set of infinite paths satisfying any PRCTL path formula `ψ`. -/
theorem measurableSet_satPath {S : Type*} {AP : Type uAP} [Fintype S] [Fintype AP]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (R : DTMRM S AP) (ψ : PathFormula AP) :
    MeasurableSet {π : ℕ → S | satPath R ψ π} := by
  cases ψ with
  | next φ =>
    change MeasurableSet ((fun π : ℕ → S => π 1) ⁻¹' {s | satState R φ s})
    exact (measurable_pi_apply 1) MeasurableSet.of_discrete
  | untilF φ₁ φ₂ =>
    have heq : {π : ℕ → S | satPath R (.untilF φ₁ φ₂) π} =
        ⋃ n : ℕ, ((fun π : ℕ → S => π n) ⁻¹' {s | satState R φ₂ s}) ∩
          ⋂ i : Fin n, (fun π : ℕ → S => π i.1) ⁻¹' {s | satState R φ₁ s} := by
      ext π
      simp [satPath, Fin.forall_iff]
    rw [heq]
    refine MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ ?_
    · exact (measurable_pi_apply n) MeasurableSet.of_discrete
    · exact MeasurableSet.iInter fun i => (measurable_pi_apply i.1) MeasurableSet.of_discrete
  | boundedUntil k φ₁ φ₂ =>
    have heq : {π : ℕ → S | satPath R (.boundedUntil k φ₁ φ₂) π} =
        ⋃ n : Fin (k + 1), ((fun π : ℕ → S => π n.1) ⁻¹' {s | satState R φ₂ s}) ∩
          ⋂ i : Fin n.1, (fun π : ℕ → S => π i.1) ⁻¹' {s | satState R φ₁ s} := by
      ext π
      simp only [Set.mem_ofPred_eq, satPath, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_iInter, Fin.forall_iff]
      constructor
      · rintro ⟨n, hnk, h2, h1⟩
        exact ⟨⟨n, Nat.lt_succ_of_le hnk⟩, h2, h1⟩
      · rintro ⟨⟨n, hnk⟩, h2, h1⟩
        exact ⟨n, Nat.le_of_lt_succ hnk, h2, h1⟩
    rw [heq]
    refine MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ ?_
    · exact (measurable_pi_apply n.1) MeasurableSet.of_discrete
    · exact MeasurableSet.iInter fun i => (measurable_pi_apply i.1) MeasurableSet.of_discrete

/-- Quantitative PRCTL probability query `P_{=?}(ψ)` evaluated at the initial state `s̄`
(`main.tex:372`). -/
noncomputable def probQuery {S : Type*} {AP : Type uAP} [Fintype S] [Fintype AP]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (R : DTMRM S AP) (ψ : PathFormula AP) : ℝ :=
  (R.dtmc.pathMeasure R.dtmc.init {π | satPath R ψ π}).toReal

theorem probQuery_nonneg {S : Type*} {AP : Type uAP} [Fintype S] [Fintype AP]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (R : DTMRM S AP) (ψ : PathFormula AP) :
    0 ≤ probQuery R ψ :=
  ENNReal.toReal_nonneg

theorem probQuery_le_one {S : Type*} {AP : Type uAP} [Fintype S] [Fintype AP]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (R : DTMRM S AP) (ψ : PathFormula AP) :
    probQuery R ψ ≤ 1 := by
  unfold probQuery
  have hle : R.dtmc.pathMeasure R.dtmc.init {π | satPath R ψ π} ≤ 1 := by
    calc
      R.dtmc.pathMeasure R.dtmc.init {π | satPath R ψ π} ≤
          R.dtmc.pathMeasure R.dtmc.init Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- Quantitative PRCTL expected-reward query `R_{=?}(F φ)` evaluated at the initial state `s̄`
(`main.tex:372`). -/
noncomputable def rewQuery {S : Type*} {AP : Type uAP} [Fintype S] [Fintype AP]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (R : DTMRM S AP) (φ : StateFormula AP) : ℝ≥0∞ :=
  R.expCumReward R.dtmc.init {s | satState R φ s}

end PRCTL

/-! ### Section 2.3: Parametric Models (Definitions 3 & 4, Assumption 1) -/

/-- Hyperrectangle parameter domain `X = ∏_{v ∈ V} [L_v, U_v] ⊆ ℝ^V` (`main.tex:382`). -/
@[ext]
structure ParameterDomain (V : Type*) where
  /-- Lower endpoint `L_v` of `range(v)`. -/
  lower : V → ℝ
  /-- Upper endpoint `U_v` of `range(v)`. -/
  upper : V → ℝ
  /-- Interval validity `L_v ≤ U_v` for every parameter `v`. -/
  lower_le_upper : ∀ v, lower v ≤ upper v

namespace ParameterDomain

variable {V : Type*}

/-- The set `X = ∏_{v ∈ V} [L_v, U_v] ⊆ (V → ℝ)` of valid parameter evaluations. -/
@[expose] def boxSet (X : ParameterDomain V) : Set (V → ℝ) :=
  Set.univ.pi fun v => Set.Icc (X.lower v) (X.upper v)

theorem mem_boxSet_iff (X : ParameterDomain V) (ν : V → ℝ) :
    ν ∈ X.boxSet ↔ ∀ v, X.lower v ≤ ν v ∧ ν v ≤ X.upper v := by
  simp only [boxSet, Set.mem_univ_pi, Set.mem_Icc]

theorem boxSet_nonempty (X : ParameterDomain V) : X.boxSet.Nonempty :=
  ⟨X.lower, fun v _ => ⟨le_rfl, X.lower_le_upper v⟩⟩

theorem isCompact_boxSet (X : ParameterDomain V) : IsCompact X.boxSet :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem isClosed_boxSet (X : ParameterDomain V) : IsClosed X.boxSet :=
  X.isCompact_boxSet.isClosed

theorem convex_boxSet (X : ParameterDomain V) : Convex ℝ X.boxSet :=
  convex_pi fun _ _ => convex_Icc _ _

theorem measurableSet_boxSet [Countable V] (X : ParameterDomain V) :
    MeasurableSet X.boxSet :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- Lebesgue volume `|X| = ∏_{v ∈ V} (U_v - L_v)` of a finite-dimensional parameter box
(`main.tex:639`). -/
@[expose] def volume [Fintype V] (X : ParameterDomain V) : ℝ :=
  ∏ v : V, (X.upper v - X.lower v)

theorem volume_eq_prod [Fintype V] (X : ParameterDomain V) :
    X.volume = ∏ v : V, (X.upper v - X.lower v) := rfl

theorem volume_nonneg [Fintype V] (X : ParameterDomain V) : 0 ≤ X.volume :=
  Finset.prod_nonneg fun v _ => sub_nonneg.mpr (X.lower_le_upper v)

theorem volume_pos [Fintype V] (X : ParameterDomain V) (h : ∀ v, X.lower v < X.upper v) :
    0 < X.volume :=
  Finset.prod_pos fun v _ => sub_pos.mpr (h v)

/-- The Lebesgue measure of `X.boxSet` equals `ENNReal.ofReal X.volume`. -/
theorem measure_boxSet_eq [Fintype V] (X : ParameterDomain V) :
    (MeasureTheory.volume : Measure (V → ℝ)) X.boxSet = ENNReal.ofReal X.volume := by
  rw [boxSet, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc]
  rw [volume, ENNReal.ofReal_prod_of_nonneg (fun v _ => sub_nonneg.mpr (X.lower_le_upper v))]

/-- The integral `∫_X 1 dv` equals `X.volume` (`main.tex:639`). -/
theorem setIntegral_one_boxSet [Fintype V] (X : ParameterDomain V) :
    ∫ _ in X.boxSet, (1 : ℝ) = X.volume := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, X.measure_boxSet_eq,
    ENNReal.toReal_ofReal X.volume_nonneg]

/-- The uniform probability measure `P` on a positive-volume parameter domain `X`
(`main.tex:442`). -/
@[expose] noncomputable def uniformMeasure [Fintype V] (X : ParameterDomain V) :
    Measure (V → ℝ) :=
  (ENNReal.ofReal X.volume)⁻¹ • (MeasureTheory.volume.restrict X.boxSet)

theorem isProbabilityMeasure_uniformMeasure [Fintype V] (X : ParameterDomain V)
    (hpos : ∀ v, X.lower v < X.upper v) :
    IsProbabilityMeasure X.uniformMeasure := by
  constructor
  rw [uniformMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    X.measure_boxSet_eq]
  have hne0 : ENNReal.ofReal X.volume ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact X.volume_pos hpos
  exact ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top

theorem uniformMeasure_apply [Fintype V] (X : ParameterDomain V) (s : Set (V → ℝ)) :
    X.uniformMeasure s =
      (ENNReal.ofReal X.volume)⁻¹ * (MeasureTheory.volume (s ∩ X.boxSet)) := by
  rw [uniformMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply' X.measurableSet_boxSet]

theorem uniformMeasure_boxSet_compl [Fintype V] (X : ParameterDomain V) :
    X.uniformMeasure X.boxSetᶜ = 0 := by
  rw [uniformMeasure_apply, Set.compl_inter_self, measure_empty, mul_zero]

/-- Set integral against the uniform measure on `X.boxSet` scales the Lebesgue set integral by
`X.volume⁻¹`. -/
theorem setIntegral_uniformMeasure [Fintype V] (X : ParameterDomain V) (f : (V → ℝ) → ℝ) :
    ∫ v in X.boxSet, f v ∂X.uniformMeasure =
      X.volume⁻¹ * ∫ v in X.boxSet, f v ∂MeasureTheory.volume := by
  rw [uniformMeasure, Measure.restrict_smul, Measure.restrict_restrict_of_subset Set.Subset.rfl,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal X.volume_nonneg, smul_eq_mul]

theorem nullSingletonClass_uniformMeasure [Fintype V] [Nonempty V] (X : ParameterDomain V) :
    NullSingletonClass X.uniformMeasure := by
  refine ⟨fun x => ?_⟩
  rw [uniformMeasure_apply]
  have hsub : {x} ∩ X.boxSet ⊆ {x} := Set.inter_subset_left
  have hzero : (MeasureTheory.volume : Measure (V → ℝ)) ({x} ∩ X.boxSet) = 0 :=
    measure_mono_null hsub (measure_singleton x)
  rw [hzero, mul_zero]

end ParameterDomain

/-- A multivariate rational function `f = g₁ / g₂ ∈ F_V` over variables `V` (`main.tex:383-387`). -/
@[ext]
structure ParametricRatFun (V : Type*) where
  /-- Numerator polynomial `g₁ ∈ ℝ[V]`. -/
  num : MvPolynomial V ℝ
  /-- Denominator polynomial `g₂ ∈ ℝ[V]`. -/
  den : MvPolynomial V ℝ

namespace ParametricRatFun

variable {V : Type*}

/-- Evaluation `f⟨ν⟩ = g₁(ν) / g₂(ν)` of a rational function at `ν : V → ℝ` (`main.tex:386`). -/
@[expose] noncomputable def eval (f : ParametricRatFun V) (ν : V → ℝ) : ℝ :=
  MvPolynomial.eval ν f.num / MvPolynomial.eval ν f.den

/-- Well-definedness of `f` on `X`: denominator `g₂(ν) ≠ 0` for every `ν ∈ X`
(`main.tex:387`). -/
@[expose] def WellDefinedOn (f : ParametricRatFun V) (X : ParameterDomain V) : Prop :=
  ∀ ν ∈ X.boxSet, MvPolynomial.eval ν f.den ≠ 0

/-- Embed a constant real number as a parametric rational function with denominator `1`. -/
noncomputable def const (c : ℝ) : ParametricRatFun V where
  num := MvPolynomial.C c
  den := 1

@[simp]
theorem den_const (c : ℝ) : (const c : ParametricRatFun V).den = 1 := by rfl

@[simp]
theorem eval_const (c : ℝ) (ν : V → ℝ) : (const c : ParametricRatFun V).eval ν = c := by
  simp [const, eval]

/-- Embed a polynomial `p ∈ ℝ[V]` as a parametric rational function with denominator `1`. -/
noncomputable def ofPoly (p : MvPolynomial V ℝ) : ParametricRatFun V where
  num := p
  den := 1

@[simp]
theorem den_ofPoly (p : MvPolynomial V ℝ) : (ofPoly p).den = 1 := by rfl

@[simp]
theorem eval_ofPoly (p : MvPolynomial V ℝ) (ν : V → ℝ) :
    (ofPoly p).eval ν = MvPolynomial.eval ν p := by
  simp [ofPoly, eval]

end ParametricRatFun

/-- A parametric discrete-time Markov chain (pDTMC) `D_V = (S, s̄, P, L)` with parameters `V`
(Definition 3, `main.tex:389-392`). -/
@[ext]
structure ParametricDTMC (S AP V : Type*) [Fintype S] [Fintype AP] [Fintype V] where
  /-- The initial state `s̄ ∈ S`. -/
  init : S
  /-- Parametric transition matrix `P : S × S → F_V`. -/
  trans : S → S → ParametricRatFun V
  /-- Atomic-proposition labelling function `L : S → 2^AP`. -/
  label : S → Set AP

namespace ParametricDTMC

variable {S AP V : Type*} [Fintype S] [Fintype AP] [Fintype V]

/-- Predicate stating that evaluation `ν : V → ℝ` induces a well-defined DTMC
(Definition 4, `main.tex:394-397`). -/
@[expose] def IsValidEval (D : ParametricDTMC S AP V) (ν : V → ℝ) : Prop :=
  (∀ s s', MvPolynomial.eval ν (D.trans s s').den ≠ 0) ∧
    (∀ s s', 0 ≤ (D.trans s s').eval ν) ∧
    (∀ s, ∑ s' : S, (D.trans s s').eval ν = 1)

/-- Induced DTMC `D⟨ν⟩` for a valid parameter evaluation `ν` (Definition 4, `main.tex:394-397`). -/
@[expose] noncomputable def instantiate (D : ParametricDTMC S AP V) (ν : V → ℝ)
    (hν : D.IsValidEval ν) : DTMC S AP where
  init := D.init
  trans s s' := (D.trans s s').eval ν
  trans_nonneg := hν.2.1
  trans_sum_one := hν.2.2
  label := D.label

@[simp]
theorem instantiate_trans (D : ParametricDTMC S AP V) (ν : V → ℝ) (hν : D.IsValidEval ν)
    (s s' : S) :
    (D.instantiate ν hν).trans s s' = (D.trans s s').eval ν := rfl

/-- Graph-preserving assumption (Assumption 1, `main.tex:403-406`): for all pairs of evaluations
`ν₁, ν₂ ∈ X`, `P_{ν₁}(s, s') = 0 ↔ P_{ν₂}(s, s') = 0`. -/
@[expose] def IsGraphPreserving (D : ParametricDTMC S AP V) (X : ParameterDomain V)
    (hvalid : ∀ ν ∈ X.boxSet, D.IsValidEval ν) : Prop :=
  ∀ ν₁ (h₁ : ν₁ ∈ X.boxSet) ν₂ (h₂ : ν₂ ∈ X.boxSet) (s s' : S),
    (D.instantiate ν₁ (hvalid ν₁ h₁)).trans s s' = 0 ↔
      (D.instantiate ν₂ (hvalid ν₂ h₂)).trans s s' = 0

/-- Under Assumption 1 (`IsGraphPreserving`), the underlying directed graph does not depend on
the parameter evaluation (`main.tex:402-407`). -/
theorem IsGraphPreserving.underlyingGraph_eq {D : ParametricDTMC S AP V} {X : ParameterDomain V}
    {hvalid : ∀ ν ∈ X.boxSet, D.IsValidEval ν}
    (hgp : D.IsGraphPreserving X hvalid)
    {ν₁ ν₂ : V → ℝ} (h₁ : ν₁ ∈ X.boxSet) (h₂ : ν₂ ∈ X.boxSet) :
    (D.instantiate ν₁ (hvalid ν₁ h₁)).underlyingGraph =
      (D.instantiate ν₂ (hvalid ν₂ h₂)).underlyingGraph := by
  ext s s'
  simp only [DTMC.underlyingGraph]
  have hn1 := (D.instantiate ν₁ (hvalid ν₁ h₁)).trans_nonneg s s'
  have hn2 := (D.instantiate ν₂ (hvalid ν₂ h₂)).trans_nonneg s s'
  have hiff := hgp ν₁ h₁ ν₂ h₂ s s'
  constructor <;> intro hpos
  · exact lt_of_le_of_ne hn2 (Ne.symm (mt hiff.mpr (ne_of_gt hpos)))
  · exact lt_of_le_of_ne hn1 (Ne.symm (mt hiff.mp (ne_of_gt hpos)))

/-- Under Assumption 1 (`IsGraphPreserving`), state-to-state graph reachability is independent of
the parameter evaluation (`main.tex:407`). -/
theorem IsGraphPreserving.reachable_iff {D : ParametricDTMC S AP V} {X : ParameterDomain V}
    {hvalid : ∀ ν ∈ X.boxSet, D.IsValidEval ν}
    (hgp : D.IsGraphPreserving X hvalid)
    {ν₁ ν₂ : V → ℝ} (h₁ : ν₁ ∈ X.boxSet) (h₂ : ν₂ ∈ X.boxSet) (s s' : S) :
    Relation.ReflTransGen (D.instantiate ν₁ (hvalid ν₁ h₁)).underlyingGraph s s' ↔
      Relation.ReflTransGen (D.instantiate ν₂ (hvalid ν₂ h₂)).underlyingGraph s s' := by
  rw [hgp.underlyingGraph_eq h₁ h₂]

end ParametricDTMC

/-- A parametric discrete-time Markov reward model (pDTMRM) `R_V = (D_V, r)`
(`main.tex:399-400`). -/
@[ext]
structure ParametricDTMRM (S AP V : Type*) [Fintype S] [Fintype AP] [Fintype V] where
  /-- Underlying parametric DTMC `D_V`. -/
  pdtmc : ParametricDTMC S AP V
  /-- Nonnegative reward structure `r`. -/
  reward : RewardStructure S

namespace ParametricDTMRM

variable {S AP V : Type*} [Fintype S] [Fintype AP] [Fintype V]

/-- Instantiated DTMRM `R⟨ν⟩` at a valid evaluation `ν` (`main.tex:399-400`). -/
noncomputable def instantiate (R : ParametricDTMRM S AP V) (ν : V → ℝ)
    (hν : R.pdtmc.IsValidEval ν) : DTMRM S AP where
  dtmc := R.pdtmc.instantiate ν hν
  reward := R.reward

/-- Parametric PRCTL probability function `f_ψ : X → [0, 1]` induced by `P_{=?}(ψ)`
(`main.tex:504, 529`). -/
noncomputable def probFun [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (R : ParametricDTMRM S AP V) (X : ParameterDomain V)
    (hvalid : ∀ ν ∈ X.boxSet, R.pdtmc.IsValidEval ν) (ψ : PathFormula AP) (ν : V → ℝ) : ℝ := by
  classical
  exact if h : ν ∈ X.boxSet then probQuery (R.instantiate ν (hvalid ν h)) ψ else 0

theorem probFun_nonneg [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (R : ParametricDTMRM S AP V) (X : ParameterDomain V)
    (hvalid : ∀ ν ∈ X.boxSet, R.pdtmc.IsValidEval ν) (ψ : PathFormula AP) (ν : V → ℝ) :
    0 ≤ R.probFun X hvalid ψ ν := by
  classical
  unfold probFun
  split_ifs with h
  · exact probQuery_nonneg _ _
  · exact le_rfl

theorem probFun_le_one [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (R : ParametricDTMRM S AP V) (X : ParameterDomain V)
    (hvalid : ∀ ν ∈ X.boxSet, R.pdtmc.IsValidEval ν) (ψ : PathFormula AP) (ν : V → ℝ) :
    R.probFun X hvalid ψ ν ≤ 1 := by
  classical
  unfold probFun
  split_ifs with h
  · exact probQuery_le_one _ _
  · exact zero_le_one

/-- Parametric PRCTL expected-reward function `f_φ : X → ℝ≥0` induced by `R_{=?}(F φ)`
(`main.tex:669-673`). -/
noncomputable def rewFun [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (R : ParametricDTMRM S AP V) (X : ParameterDomain V)
    (hvalid : ∀ ν ∈ X.boxSet, R.pdtmc.IsValidEval ν) (φ : StateFormula AP) (ν : V → ℝ) : ℝ := by
  classical
  exact if h : ν ∈ X.boxSet then (rewQuery (R.instantiate ν (hvalid ν h)) φ).toReal else 0

theorem rewFun_nonneg [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (R : ParametricDTMRM S AP V) (X : ParameterDomain V)
    (hvalid : ∀ ν ∈ X.boxSet, R.pdtmc.IsValidEval ν) (φ : StateFormula AP) (ν : V → ℝ) :
    0 ≤ R.rewFun X hvalid φ ν := by
  classical
  unfold rewFun
  split_ifs with h
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

end ParametricDTMRM

end Papers.arxiv_2304_08330
