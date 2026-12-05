module
/- Source paper attribution (adapted work): Authors: K. G. Bakshi, S. Sinha.
Title: "On Zero-Sum Two Person Perfect Information Stochastic Games", arXiv:2302.07151 (v1),
https://arxiv.org/abs/2302.07151v1. Copyright © 2023 K. G. Bakshi, S. Sinha. License: Creative
Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode; Section 5 disclaimer of
warranties, provided "as is" without warranties of any kind). Adaptation notice: AI-generated
Lean 4 formalization adapted and modified from the source preprint; no endorsement is implied. -/

public import PaperLib.Probability.MarkovGame.Blackwell
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Definitions: Finite Undiscounted Zero-Sum Stochastic Games and PISGs

Core definitions and API lemmas for Section 2 of K. G. Bakshi and S. Sinha, *"On Zero-Sum Two
Person Perfect Information Stochastic Games"*, `arXiv:2302.07151v1`.

## Main declarations

* `Papers.arxiv_2302_07151.IsSGTransitionLaw`,
  `Papers.arxiv_2302_07151.IsStoppingSGTransitionLaw`,
  `Papers.arxiv_2302_07151.SGAdmissibleTriplet`, `Papers.arxiv_2302_07151.DiscreteSample`,
  `Papers.arxiv_2302_07151.SGTrajCoord`, `Papers.arxiv_2302_07151.sgCurrState`,
  `Papers.arxiv_2302_07151.sgTrajStateAt`, `Papers.arxiv_2302_07151.sgEpochReward`.
* `Papers.arxiv_2302_07151.SGBehavioral₁`, `Papers.arxiv_2302_07151.SGBehavioral₂`,
  `Papers.arxiv_2302_07151.IsSGBehavioral₁`, `Papers.arxiv_2302_07151.IsSGBehavioral₂`,
  `Papers.arxiv_2302_07151.sgSemiMarkovToBehavioral₁`,
  `Papers.arxiv_2302_07151.sgSemiMarkovToBehavioral₂`,
  `Papers.arxiv_2302_07151.IsSGStationary₁`, `Papers.arxiv_2302_07151.IsSGStationary₂`,
  `Papers.arxiv_2302_07151.sgStationaryToBehavioral₁`,
  `Papers.arxiv_2302_07151.sgStationaryToBehavioral₂`,
  `Papers.arxiv_2302_07151.sgSemiStationaryToBehavioral₁`,
  `Papers.arxiv_2302_07151.sgSemiStationaryToBehavioral₂`,
  `Papers.arxiv_2302_07151.sgPureStationary`,
  `Papers.arxiv_2302_07151.sgPureToBehavioral₁`, `Papers.arxiv_2302_07151.sgPureToBehavioral₂`,
  `Papers.arxiv_2302_07151.sgPureSemiStationaryToBehavioral₁`,
  `Papers.arxiv_2302_07151.sgPureSemiStationaryToBehavioral₂`,
  `Papers.arxiv_2302_07151.IsPerfectInfoSGDecomp`,
  `Papers.arxiv_2302_07151.IsPerfectInfoSG`.
* `Papers.arxiv_2302_07151.sgStepPMF`, `Papers.arxiv_2302_07151.sgStepKernel`,
  `Papers.arxiv_2302_07151.sgTrajMeasure`, `Papers.arxiv_2302_07151.sgLimitingAvgPayoff`,
  `Papers.arxiv_2302_07151.sgUniformRewardBound`, `Papers.arxiv_2302_07151.sgPolicyMatrix`,
  `Papers.arxiv_2302_07151.sgPolicyReward`, `Papers.arxiv_2302_07151.sgLowerValue`,
  `Papers.arxiv_2302_07151.sgUpperValue`, `Papers.arxiv_2302_07151.HasSGValueVector`,
  `Papers.arxiv_2302_07151.IsSGOptimalStrategyPair`.
* `Papers.arxiv_2302_07151.IsMDPTransitionLaw`, `Papers.arxiv_2302_07151.MDPTrajCoord`,
  `Papers.arxiv_2302_07151.mdpCurrState`, `Papers.arxiv_2302_07151.MDPBehavioralStrategy`,
  `Papers.arxiv_2302_07151.IsMDPBehavioral`, `Papers.arxiv_2302_07151.mdpEpochReward`,
  `Papers.arxiv_2302_07151.mdpCoordEquivSG`, `Papers.arxiv_2302_07151.mdpTrajEquivSG`,
  `Papers.arxiv_2302_07151.mdpPrefixEquivSG`, `Papers.arxiv_2302_07151.sgUnitBehavioral₂`,
  `Papers.arxiv_2302_07151.mdpBehavioralToSG₁`,
  `Papers.arxiv_2302_07151.sgBehavioral₁ToMDP`, `Papers.arxiv_2302_07151.mdpTrajMeasure`,
  `Papers.arxiv_2302_07151.mdpLimitingAvgPayoff`.

## Source correspondence

* Section 2.1 of `arXiv:2302.07151v1`: `IsSGTransitionLaw`, `IsStoppingSGTransitionLaw`,
  `SGAdmissibleTriplet`, `SGBehavioral₁`, `SGBehavioral₂`, `sgSemiMarkovToBehavioral₁`,
  `sgStationaryToBehavioral₁`, `sgSemiStationaryToBehavioral₁`, `sgPureStationary`,
  `sgPureToBehavioral₁`, `sgPureSemiStationaryToBehavioral₁`, and Definition 1
  (`IsPerfectInfoSGDecomp`, `IsPerfectInfoSG`).
* Section 2.2 of `arXiv:2302.07151v1`: Kolmogorov trajectory law and Eq. (2.1) (`sgStepKernel`,
  `sgTrajMeasure`, `sgLimitingAvgPayoff`); Definition 2 (`sgPolicyMatrix`, `sgPolicyReward`);
  Definition 3 (`sgLowerValue`, `sgUpperValue`, `HasSGValueVector`, `IsSGOptimalStrategyPair`); and
  undiscounted MDPs / Eq. (2.3) (`IsMDPTransitionLaw`, `MDPBehavioralStrategy`, `IsMDPBehavioral`,
  `mdpTrajMeasure`, `mdpLimitingAvgPayoff`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_07151

open Filter Finset Function MeasureTheory Preorder Matrix ProbabilityTheory
open scoped BigOperators ENNReal Topology

/-! ### 1. Transition laws, discrete trajectory coordinates, and observables -/

section TransitionLawsAndTrajectories

universe u
variable {S : Type u} {A B : S → Type u} {q : ∀ s, A s → B s → S → ℝ}

/-- Non-stopping stochastic game transition law: `q s a b` is a probability distribution on `S` for
every state `s` and action pair `(a, b)`. -/
def IsSGTransitionLaw [Fintype S] (q : ∀ s, A s → B s → S → ℝ) : Prop :=
  ∀ s (a : A s) (b : B s), (∀ s', 0 ≤ q s a b s') ∧ ∑ s', q s a b s' = 1
lemma isSGTransitionLaw_def [Fintype S] (q : ∀ s, A s → B s → S → ℝ) :
    IsSGTransitionLaw q =
      ∀ s (a : A s) (b : B s), (∀ s', 0 ≤ q s a b s') ∧ ∑ s', q s a b s' = 1 := rfl
@[simp, grind =] lemma isSGTransitionLaw_iff [Fintype S] :
    IsSGTransitionLaw q ↔
      ∀ s (a : A s) (b : B s), (∀ s', 0 ≤ q s a b s') ∧ ∑ s', q s a b s' = 1 := Iff.rfl

/-- Characterization of `IsSGTransitionLaw` via `IsProbDist` at every admissible triplet. -/
theorem isSGTransitionLaw_iff_isProbDist [Fintype S] :
    IsSGTransitionLaw q ↔ ∀ s (a : A s) (b : B s), IsProbDist (q s a b) := Iff.rfl
lemma IsSGTransitionLaw.isProbDist [Fintype S] (hq : IsSGTransitionLaw q) (s : S) (a : A s)
    (b : B s) : IsProbDist (q s a b) := hq s a b
lemma IsSGTransitionLaw.nonneg [Fintype S] (hq : IsSGTransitionLaw q) (s : S) (a : A s) (b : B s)
    (s' : S) : 0 ≤ q s a b s' := (hq s a b).1 s'
lemma IsSGTransitionLaw.sum_eq_one [Fintype S] (hq : IsSGTransitionLaw q) (s : S) (a : A s)
    (b : B s) : ∑ s', q s a b s' = 1 := (hq s a b).2

/-- Shapley stopping stochastic game transition law: nonnegative entries with row sum `< 1` at
every admissible triplet. -/
def IsStoppingSGTransitionLaw [Fintype S] (q : ∀ s, A s → B s → S → ℝ) : Prop :=
  ∀ s (a : A s) (b : B s), (∀ s', 0 ≤ q s a b s') ∧ ∑ s', q s a b s' < 1
lemma isStoppingSGTransitionLaw_def [Fintype S] (q : ∀ s, A s → B s → S → ℝ) :
    IsStoppingSGTransitionLaw q =
      ∀ s (a : A s) (b : B s), (∀ s', 0 ≤ q s a b s') ∧ ∑ s', q s a b s' < 1 := rfl
@[simp, grind =] lemma isStoppingSGTransitionLaw_iff [Fintype S] :
    IsStoppingSGTransitionLaw q ↔
      ∀ s (a : A s) (b : B s), (∀ s', 0 ≤ q s a b s') ∧ ∑ s', q s a b s' < 1 := Iff.rfl
lemma IsStoppingSGTransitionLaw.nonneg [Fintype S] (hq : IsStoppingSGTransitionLaw q) (s : S)
    (a : A s) (b : B s) (s' : S) : 0 ≤ q s a b s' := (hq s a b).1 s'
lemma IsStoppingSGTransitionLaw.sum_lt_one [Fintype S] (hq : IsStoppingSGTransitionLaw q) (s : S)
    (a : A s) (b : B s) : ∑ s', q s a b s' < 1 := (hq s a b).2

/-- Set of admissible state-action triplets `K = {(s, a, b) : s ∈ S, a ∈ A(s), b ∈ B(s)}`. -/
abbrev SGAdmissibleTriplet (A B : S → Type u) : Type u := Σ s : S, A s × B s
lemma sgAdmissibleTriplet_def (A B : S → Type u) :
    SGAdmissibleTriplet A B = (Σ s : S, A s × B s) := rfl

/-- Discrete sample wrapper equipping any carrier `α` with the discrete (`⊤`) measurable space
without requiring ambient measurable-space typeclasses on `α`. -/
@[ext]
structure DiscreteSample (α : Type*) where
  /-- Underlying sample value in `α`. -/
  val : α

/-- Canonical equivalence between `DiscreteSample α` and `α`. -/
def DiscreteSample.equiv (α : Type*) : DiscreteSample α ≃ α :=
  ⟨DiscreteSample.val, DiscreteSample.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
lemma DiscreteSample.equiv_def (α : Type*) :
    DiscreteSample.equiv α = ⟨DiscreteSample.val, DiscreteSample.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  rfl
@[simp, grind =] lemma DiscreteSample.equiv_apply {α : Type*} (x : DiscreteSample α) :
    DiscreteSample.equiv α x = x.val := rfl
@[simp, grind =] lemma DiscreteSample.equiv_symm_apply {α : Type*} (a : α) :
    (DiscreteSample.equiv α).symm a = ⟨a⟩ := rfl
/-- `Fintype` instance on `DiscreteSample α` transferred along `DiscreteSample.equiv`. -/
instance DiscreteSample.instFintype {α : Type*} [Fintype α] : Fintype (DiscreteSample α) :=
  Fintype.ofEquiv α (DiscreteSample.equiv α).symm
/-- `Nonempty` instance on `DiscreteSample α`. -/
instance DiscreteSample.instNonempty {α : Type*} [Nonempty α] : Nonempty (DiscreteSample α) :=
  ⟨⟨Classical.arbitrary α⟩⟩
/-- `Subsingleton` instance on `DiscreteSample α`. -/
instance DiscreteSample.instSubsingleton {α : Type*} [Subsingleton α] :
    Subsingleton (DiscreteSample α) := (DiscreteSample.equiv α).injective.subsingleton
/-- `Unique` instance on `DiscreteSample α`. -/
instance DiscreteSample.instUnique {α : Type*} [Unique α] : Unique (DiscreteSample α) :=
  (DiscreteSample.equiv α).unique
/-- Discrete (`⊤`) measurable space on `DiscreteSample α`. -/
instance DiscreteSample.instMeasurableSpace (α : Type*) : MeasurableSpace (DiscreteSample α) := ⊤
/-- Every subset of `DiscreteSample α` is measurable. -/
instance DiscreteSample.instDiscreteMeasurableSpace (α : Type*) :
    DiscreteMeasurableSpace (DiscreteSample α) := ⟨fun _ ↦ trivial⟩
/-- Every singleton in `DiscreteSample α` is measurable. -/
instance DiscreteSample.instMeasurableSingletonClass (α : Type*) :
    MeasurableSingletonClass (DiscreteSample α) := inferInstance

/-- Coordinate family of an infinite stochastic game trajectory in `S × (K × S)^∞`: index `0`
records the initial state in `S`, and index `k + 1` records the admissible triplet chosen at epoch
`k` together with the next state in `S`. -/
abbrev SGTrajCoord (S : Type u) (A B : S → Type u) : ℕ → Type u
  | 0 => DiscreteSample S
  | _ + 1 => DiscreteSample (SGAdmissibleTriplet A B × S)
lemma sgTrajCoord_zero (S : Type u) (A B : S → Type u) :
    SGTrajCoord S A B 0 = DiscreteSample S := rfl
lemma sgTrajCoord_succ (S : Type u) (A B : S → Type u) (k : ℕ) :
    SGTrajCoord S A B (k + 1) = DiscreteSample (SGAdmissibleTriplet A B × S) := rfl

/-- Unconditional discrete measurable space on every trajectory coordinate `SGTrajCoord S A B n`. -/
instance instMeasurableSpaceSGTrajCoord (S : Type u) (A B : S → Type u) :
    ∀ n, MeasurableSpace (SGTrajCoord S A B n)
  | 0 => DiscreteSample.instMeasurableSpace S
  | _ + 1 => DiscreteSample.instMeasurableSpace (SGAdmissibleTriplet A B × S)
/-- Every trajectory coordinate `SGTrajCoord S A B n` carries a `DiscreteMeasurableSpace`. -/
instance instDiscreteMeasurableSpaceSGTrajCoord (S : Type u) (A B : S → Type u) :
    ∀ n, DiscreteMeasurableSpace (SGTrajCoord S A B n)
  | 0 => DiscreteSample.instDiscreteMeasurableSpace S
  | _ + 1 => DiscreteSample.instDiscreteMeasurableSpace (SGAdmissibleTriplet A B × S)
/-- Every trajectory coordinate `SGTrajCoord S A B n` has measurable singletons. -/
instance instMeasurableSingletonClassSGTrajCoord (S : Type u) (A B : S → Type u) (n : ℕ) :
    MeasurableSingletonClass (SGTrajCoord S A B n) := inferInstance
/-- Finite-type structure on `SGTrajCoord S A B n` when `S`, `A s`, and `B s` are finite. -/
instance instFintypeSGTrajCoord [Fintype S] [∀ s, Fintype (A s)] [∀ s, Fintype (B s)] :
    ∀ n, Fintype (SGTrajCoord S A B n)
  | 0 => inferInstanceAs (Fintype (DiscreteSample S))
  | _ + 1 => inferInstanceAs (Fintype (DiscreteSample (SGAdmissibleTriplet A B × S)))
/-- Nonemptiness of `SGTrajCoord S A B n` when `S`, `A s`, and `B s` are nonempty. -/
instance instNonemptySGTrajCoord [Nonempty S] [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)] :
    ∀ n, Nonempty (SGTrajCoord S A B n)
  | 0 => inferInstanceAs (Nonempty (DiscreteSample S))
  | _ + 1 => let s := Classical.arbitrary S
    ⟨⟨(⟨s, (Classical.arbitrary (A s), Classical.arbitrary (B s))⟩, s)⟩⟩

/-- Current system state at decision epoch `n` extracted from a finite trajectory prefix `h`. -/
def sgCurrState : ∀ {n : ℕ}, (∀ i : Finset.Iic n, SGTrajCoord S A B i) → S
  | 0, h => (h ⟨0, Finset.mem_Iic.mpr le_rfl⟩).val
  | k + 1, h => (h ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩).val.2
@[simp, grind =] lemma sgCurrState_zero (h : ∀ i : Finset.Iic (0 : ℕ), SGTrajCoord S A B i.1) :
    sgCurrState h = (h ⟨0, Finset.mem_Iic.mpr le_rfl⟩).val := rfl
@[simp, grind =] lemma sgCurrState_succ {k : ℕ}
    (h : ∀ i : Finset.Iic (k + 1), SGTrajCoord S A B i.1) :
    sgCurrState h = (h ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩).val.2 := rfl

/-- State `X_m` at epoch `m` along an infinite trajectory `ω : ∀ n, SGTrajCoord S A B n`. -/
def sgTrajStateAt (m : ℕ) (ω : ∀ n, SGTrajCoord S A B n) : S :=
  sgCurrState (Preorder.frestrictLe m ω)
lemma sgTrajStateAt_def (m : ℕ) (ω : ∀ n, SGTrajCoord S A B n) :
    sgTrajStateAt m ω = sgCurrState (Preorder.frestrictLe m ω) := rfl
@[simp, grind =] lemma sgTrajStateAt_zero (ω : ∀ n, SGTrajCoord S A B n) :
    sgTrajStateAt 0 ω = (ω 0).val := rfl
@[simp, grind =] lemma sgTrajStateAt_succ (k : ℕ) (ω : ∀ n, SGTrajCoord S A B n) :
    sgTrajStateAt (k + 1) ω = (ω (k + 1)).val.2 := rfl
@[simp, grind =] lemma sgCurrState_frestrictLe (m : ℕ) (ω : ∀ n, SGTrajCoord S A B n) :
    sgCurrState (Preorder.frestrictLe m ω) = sgTrajStateAt m ω := rfl

/-- Stage reward observable at index `m` along an infinite trajectory `ω`: `0` at `m = 0` and
`r t.1 t.2.1 t.2.2` at `m = k + 1` where `t = (ω (k + 1)).val.1`. -/
def sgEpochReward (r : ∀ s, A s → B s → ℝ) : ℕ → (∀ n, SGTrajCoord S A B n) → ℝ
  | 0, _ => 0
  | k + 1, ω => let t := (ω (k + 1)).val.1; r t.1 t.2.1 t.2.2
@[simp, grind =] lemma sgEpochReward_zero (r : ∀ s, A s → B s → ℝ)
    (ω : ∀ n, SGTrajCoord S A B n) : sgEpochReward r 0 ω = 0 := rfl
@[simp, grind =] lemma sgEpochReward_succ (r : ∀ s, A s → B s → ℝ) (k : ℕ)
    (ω : ∀ n, SGTrajCoord S A B n) : sgEpochReward r (k + 1) ω =
      r (ω (k + 1)).val.1.1 (ω (k + 1)).val.1.2.1 (ω (k + 1)).val.1.2.2 := rfl

end TransitionLawsAndTrajectories

/-! ### 2. Behavioral, semi-Markov, stationary, semi-stationary, pure strategies, and PISGs -/

section StrategiesAndPerfectInformation

universe u
variable {S : Type u} {A B : S → Type u}

/-- Ambient behavioral strategy type `Π₁` for player I. -/
abbrev SGBehavioral₁ (S : Type u) (A B : S → Type u) : Type u :=
  ∀ (n : ℕ) (h : ∀ i : Finset.Iic n, SGTrajCoord S A B i), A (sgCurrState h) → ℝ
/-- Ambient behavioral strategy type `Π₂` for player II. -/
abbrev SGBehavioral₂ (S : Type u) (A B : S → Type u) : Type u :=
  ∀ (n : ℕ) (h : ∀ i : Finset.Iic n, SGTrajCoord S A B i), B (sgCurrState h) → ℝ

/-- Validity predicate for a player-I behavioral strategy. -/
def IsSGBehavioral₁ [∀ s, Fintype (A s)] (π₁ : SGBehavioral₁ S A B) : Prop :=
  ∀ n h, IsProbDist (π₁ n h)
lemma isSGBehavioral₁_def [∀ s, Fintype (A s)] (π₁ : SGBehavioral₁ S A B) :
    IsSGBehavioral₁ π₁ = ∀ n h, IsProbDist (π₁ n h) := rfl
@[simp, grind =] lemma isSGBehavioral₁_iff [∀ s, Fintype (A s)] {π₁ : SGBehavioral₁ S A B} :
    IsSGBehavioral₁ π₁ ↔ ∀ n h, IsProbDist (π₁ n h) := Iff.rfl

/-- Validity predicate for a player-II behavioral strategy. -/
def IsSGBehavioral₂ [∀ s, Fintype (B s)] (π₂ : SGBehavioral₂ S A B) : Prop :=
  ∀ n h, IsProbDist (π₂ n h)
lemma isSGBehavioral₂_def [∀ s, Fintype (B s)] (π₂ : SGBehavioral₂ S A B) :
    IsSGBehavioral₂ π₂ = ∀ n h, IsProbDist (π₂ n h) := rfl
@[simp, grind =] lemma isSGBehavioral₂_iff [∀ s, Fintype (B s)] {π₂ : SGBehavioral₂ S A B} :
    IsSGBehavioral₂ π₂ ↔ ∀ n h, IsProbDist (π₂ n h) := Iff.rfl

/-- Embedding of a player-I semi-Markov strategy `σ₁` into behavioral strategies. -/
def sgSemiMarkovToBehavioral₁ (σ₁ : S → ∀ s, ℕ → A s → ℝ) : SGBehavioral₁ S A B :=
  fun n h ↦ σ₁ (h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩).val (sgCurrState h) n
lemma sgSemiMarkovToBehavioral₁_def (σ₁ : S → ∀ s, ℕ → A s → ℝ) :
    sgSemiMarkovToBehavioral₁ (B := B) σ₁ =
      fun n h ↦ σ₁ (h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩).val (sgCurrState h) n := rfl
@[simp, grind =] lemma sgSemiMarkovToBehavioral₁_apply (σ₁ : S → ∀ s, ℕ → A s → ℝ) (n : ℕ)
    (h : ∀ i : Finset.Iic n, SGTrajCoord S A B i) (a : A (sgCurrState h)) :
    sgSemiMarkovToBehavioral₁ (B := B) σ₁ n h a =
      σ₁ (h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩).val (sgCurrState h) n a := rfl

/-- Embedding of a player-II semi-Markov strategy `σ₂` into behavioral strategies. -/
def sgSemiMarkovToBehavioral₂ (σ₂ : S → ∀ s, ℕ → B s → ℝ) : SGBehavioral₂ S A B :=
  fun n h ↦ σ₂ (h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩).val (sgCurrState h) n
lemma sgSemiMarkovToBehavioral₂_def (σ₂ : S → ∀ s, ℕ → B s → ℝ) :
    sgSemiMarkovToBehavioral₂ (A := A) σ₂ =
      fun n h ↦ σ₂ (h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩).val (sgCurrState h) n := rfl
@[simp, grind =] lemma sgSemiMarkovToBehavioral₂_apply (σ₂ : S → ∀ s, ℕ → B s → ℝ) (n : ℕ)
    (h : ∀ i : Finset.Iic n, SGTrajCoord S A B i) (b : B (sgCurrState h)) :
    sgSemiMarkovToBehavioral₂ (A := A) σ₂ n h b =
      σ₂ (h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩).val (sgCurrState h) n b := rfl

/-- Validity predicate for a player-I stationary strategy `f₁ ∈ F₁ˢ` (reusing the canonical
`ProbabilityTheory.IsStateDepPolicy` carrier). -/
abbrev IsSGStationary₁ [∀ s, Fintype (A s)] (f₁ : ∀ s, A s → ℝ) : Prop := IsStateDepPolicy f₁
lemma isSGStationary₁_def [∀ s, Fintype (A s)] (f₁ : ∀ s, A s → ℝ) :
    IsSGStationary₁ f₁ = ∀ s, IsProbDist (f₁ s) := rfl
lemma isSGStationary₁_iff [∀ s, Fintype (A s)] {f₁ : ∀ s, A s → ℝ} :
    IsSGStationary₁ f₁ ↔ ∀ s, IsProbDist (f₁ s) := Iff.rfl

/-- Validity predicate for a player-II stationary strategy `f₂ ∈ F₂ˢ` (reusing the canonical
`ProbabilityTheory.IsStateDepPolicy` carrier). -/
abbrev IsSGStationary₂ [∀ s, Fintype (B s)] (f₂ : ∀ s, B s → ℝ) : Prop := IsStateDepPolicy f₂
lemma isSGStationary₂_def [∀ s, Fintype (B s)] (f₂ : ∀ s, B s → ℝ) :
    IsSGStationary₂ f₂ = ∀ s, IsProbDist (f₂ s) := rfl
lemma isSGStationary₂_iff [∀ s, Fintype (B s)] {f₂ : ∀ s, B s → ℝ} :
    IsSGStationary₂ f₂ ↔ ∀ s, IsProbDist (f₂ s) := Iff.rfl

/-- Embedding of a player-I stationary strategy `f₁` into behavioral strategies. -/
def sgStationaryToBehavioral₁ (f₁ : ∀ s, A s → ℝ) : SGBehavioral₁ S A B :=
  fun _ h ↦ f₁ (sgCurrState h)
lemma sgStationaryToBehavioral₁_def (f₁ : ∀ s, A s → ℝ) :
    sgStationaryToBehavioral₁ (B := B) f₁ = fun _ h ↦ f₁ (sgCurrState h) := rfl
@[simp, grind =] lemma sgStationaryToBehavioral₁_apply (f₁ : ∀ s, A s → ℝ) (n : ℕ)
    (h : ∀ i : Finset.Iic n, SGTrajCoord S A B i) (a : A (sgCurrState h)) :
    sgStationaryToBehavioral₁ (B := B) f₁ n h a = f₁ (sgCurrState h) a := rfl

/-- Embedding of a player-II stationary strategy `f₂` into behavioral strategies. -/
def sgStationaryToBehavioral₂ (f₂ : ∀ s, B s → ℝ) : SGBehavioral₂ S A B :=
  fun _ h ↦ f₂ (sgCurrState h)
lemma sgStationaryToBehavioral₂_def (f₂ : ∀ s, B s → ℝ) :
    sgStationaryToBehavioral₂ (A := A) f₂ = fun _ h ↦ f₂ (sgCurrState h) := rfl
@[simp, grind =] lemma sgStationaryToBehavioral₂_apply (f₂ : ∀ s, B s → ℝ) (n : ℕ)
    (h : ∀ i : Finset.Iic n, SGTrajCoord S A B i) (b : B (sgCurrState h)) :
    sgStationaryToBehavioral₂ (A := A) f₂ n h b = f₂ (sgCurrState h) b := rfl

/-- Embedding of a player-I semi-stationary strategy `ξ₁` into behavioral strategies. -/
def sgSemiStationaryToBehavioral₁ (ξ₁ : S → ∀ s, A s → ℝ) : SGBehavioral₁ S A B :=
  fun n h ↦ ξ₁ (h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩).val (sgCurrState h)
lemma sgSemiStationaryToBehavioral₁_def (ξ₁ : S → ∀ s, A s → ℝ) :
    sgSemiStationaryToBehavioral₁ (B := B) ξ₁ =
      fun n h ↦ ξ₁ (h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩).val (sgCurrState h) := rfl
@[simp, grind =] lemma sgSemiStationaryToBehavioral₁_apply (ξ₁ : S → ∀ s, A s → ℝ) (n : ℕ)
    (h : ∀ i : Finset.Iic n, SGTrajCoord S A B i) (a : A (sgCurrState h)) :
    sgSemiStationaryToBehavioral₁ (B := B) ξ₁ n h a =
      ξ₁ (h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩).val (sgCurrState h) a := rfl

/-- Embedding of a player-II semi-stationary strategy `ξ₂` into behavioral strategies. -/
def sgSemiStationaryToBehavioral₂ (ξ₂ : S → ∀ s, B s → ℝ) : SGBehavioral₂ S A B :=
  fun n h ↦ ξ₂ (h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩).val (sgCurrState h)
lemma sgSemiStationaryToBehavioral₂_def (ξ₂ : S → ∀ s, B s → ℝ) :
    sgSemiStationaryToBehavioral₂ (A := A) ξ₂ =
      fun n h ↦ ξ₂ (h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩).val (sgCurrState h) := rfl
@[simp, grind =] lemma sgSemiStationaryToBehavioral₂_apply (ξ₂ : S → ∀ s, B s → ℝ) (n : ℕ)
    (h : ∀ i : Finset.Iic n, SGTrajCoord S A B i) (b : B (sgCurrState h)) :
    sgSemiStationaryToBehavioral₂ (A := A) ξ₂ n h b =
      ξ₂ (h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩).val (sgCurrState h) b := rfl

/-- Pure stationary strategy `d : ∀ s, A s` viewed as a point-mass stationary distribution
(reusing the canonical `ProbabilityTheory.stateDepPurePolicy` carrier). -/
noncomputable abbrev sgPureStationary (d : ∀ s, A s) : ∀ s, A s → ℝ :=
  stateDepPurePolicy d
lemma sgPureStationary_def (d : ∀ s, A s) :
    sgPureStationary d = fun s a ↦ by classical exact if d s = a then 1 else 0 := rfl
lemma sgPureStationary_apply_self (d : ∀ s, A s) (s : S) :
    sgPureStationary d s (d s) = 1 := stateDepPurePolicy_apply_self d s
lemma sgPureStationary_apply_of_ne (d : ∀ s, A s) {s : S} {a : A s} (h : d s ≠ a) :
    sgPureStationary d s a = 0 := stateDepPurePolicy_apply_of_ne d s h
lemma sum_sgPureStationary_mul (d : ∀ s, A s) (s : S) [Fintype (A s)] (φ : A s → ℝ) :
    ∑ a : A s, sgPureStationary d s a * φ a = φ (d s) := by
  classical simp

/-- Embedding of a pure stationary strategy `f : ∀ s, A s` for player I into behavioral
strategies. -/
noncomputable def sgPureToBehavioral₁ (f : ∀ s, A s) : SGBehavioral₁ S A B :=
  sgStationaryToBehavioral₁ (sgPureStationary f)
lemma sgPureToBehavioral₁_def (f : ∀ s, A s) :
    sgPureToBehavioral₁ (B := B) f = sgStationaryToBehavioral₁ (sgPureStationary f) := rfl
/-- Embedding of a pure stationary strategy `g : ∀ s, B s` for player II into behavioral
strategies. -/
noncomputable def sgPureToBehavioral₂ (g : ∀ s, B s) : SGBehavioral₂ S A B :=
  sgStationaryToBehavioral₂ (sgPureStationary g)
lemma sgPureToBehavioral₂_def (g : ∀ s, B s) :
    sgPureToBehavioral₂ (A := A) g = sgStationaryToBehavioral₂ (sgPureStationary g) := rfl

/-- Embedding of a pure semi-stationary strategy `ξ₁ : S → ∀ s, A s` for player I into behavioral
strategies. -/
noncomputable def sgPureSemiStationaryToBehavioral₁ (ξ₁ : S → ∀ s, A s) : SGBehavioral₁ S A B :=
  sgSemiStationaryToBehavioral₁ (fun s₀ ↦ sgPureStationary (ξ₁ s₀))
lemma sgPureSemiStationaryToBehavioral₁_def (ξ₁ : S → ∀ s, A s) :
    sgPureSemiStationaryToBehavioral₁ (B := B) ξ₁ =
      sgSemiStationaryToBehavioral₁ (fun s₀ ↦ sgPureStationary (ξ₁ s₀)) := rfl
/-- Embedding of a pure semi-stationary strategy `ξ₂ : S → ∀ s, B s` for player II into behavioral
strategies. -/
noncomputable def sgPureSemiStationaryToBehavioral₂ (ξ₂ : S → ∀ s, B s) : SGBehavioral₂ S A B :=
  sgSemiStationaryToBehavioral₂ (fun s₀ ↦ sgPureStationary (ξ₂ s₀))
lemma sgPureSemiStationaryToBehavioral₂_def (ξ₂ : S → ∀ s, B s) :
    sgPureSemiStationaryToBehavioral₂ (A := A) ξ₂ =
      sgSemiStationaryToBehavioral₂ (fun s₀ ↦ sgPureStationary (ξ₂ s₀)) := rfl

/-- Perfect-information state-space decomposition `(S₁, S₂)` for action families `(A, B)`:
`S = S₁ ∪ S₂` with `S₁` and `S₂` disjoint, `|B(s)| = 1` on `S₁`, and `|A(s)| = 1` on `S₂`. -/
def IsPerfectInfoSGDecomp [∀ s, Fintype (A s)] [∀ s, Fintype (B s)] (S₁ S₂ : Set S) : Prop :=
  S₁ ∪ S₂ = Set.univ ∧ Disjoint S₁ S₂ ∧
    (∀ s ∈ S₁, Fintype.card (B s) = 1) ∧ (∀ s ∈ S₂, Fintype.card (A s) = 1)
lemma isPerfectInfoSGDecomp_def [∀ s, Fintype (A s)] [∀ s, Fintype (B s)] (S₁ S₂ : Set S) :
    IsPerfectInfoSGDecomp (A := A) (B := B) S₁ S₂ =
      (S₁ ∪ S₂ = Set.univ ∧ Disjoint S₁ S₂ ∧
        (∀ s ∈ S₁, Fintype.card (B s) = 1) ∧ (∀ s ∈ S₂, Fintype.card (A s) = 1)) := rfl
@[simp, grind =] lemma isPerfectInfoSGDecomp_iff [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    {S₁ S₂ : Set S} : IsPerfectInfoSGDecomp (A := A) (B := B) S₁ S₂ ↔
      S₁ ∪ S₂ = Set.univ ∧ Disjoint S₁ S₂ ∧
        (∀ s ∈ S₁, Fintype.card (B s) = 1) ∧ (∀ s ∈ S₂, Fintype.card (A s) = 1) := Iff.rfl

/-- A two-person stochastic game with state-dependent finite action families `A` and `B` has
perfect information if the state space admits a perfect-information partition `(S₁, S₂)`. -/
def IsPerfectInfoSG (A B : S → Type u) [∀ s, Fintype (A s)] [∀ s, Fintype (B s)] : Prop :=
  ∃ S₁ S₂ : Set S, IsPerfectInfoSGDecomp (A := A) (B := B) S₁ S₂
lemma isPerfectInfoSG_def (A B : S → Type u) [∀ s, Fintype (A s)] [∀ s, Fintype (B s)] :
    IsPerfectInfoSG A B = ∃ S₁ S₂ : Set S, IsPerfectInfoSGDecomp (A := A) (B := B) S₁ S₂ := rfl
@[simp, grind =] lemma isPerfectInfoSG_iff [∀ s, Fintype (A s)] [∀ s, Fintype (B s)] :
    IsPerfectInfoSG A B ↔ ∃ S₁ S₂ : Set S, IsPerfectInfoSGDecomp (A := A) (B := B) S₁ S₂ :=
  Iff.rfl

end StrategiesAndPerfectInformation

/-! ### 3. Trajectory kernels, limiting average payoff, stationary matrices, and values -/

section TrajectoryAndStationaryDefs

universe u
variable {S : Type u} [Fintype S] {A B : S → Type u} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
  {q : ∀ s, A s → B s → S → ℝ} {π₁ : SGBehavioral₁ S A B} {π₂ : SGBehavioral₂ S A B}

/-- One-step probability mass function on `SGTrajCoord S A B (n + 1)` given epoch `n` and finite
history `h`, sampling `a ~ π₁ n h`, `b ~ π₂ n h`, and `s' ~ q (sgCurrState h) a b`. -/
noncomputable def sgStepPMF (hq : IsSGTransitionLaw q) (hπ₁ : IsSGBehavioral₁ π₁)
    (hπ₂ : IsSGBehavioral₂ π₂) (n : ℕ) (h : ∀ i : Finset.Iic n, SGTrajCoord S A B i) :
    PMF (SGTrajCoord S A B (n + 1)) :=
  let u := sgCurrState h
  (hπ₁ n h).toPMF.bind fun a ↦
    (hπ₂ n h).toPMF.bind fun b ↦
      (hq.isProbDist u a b).toPMF.map fun s' ↦ ⟨(⟨u, (a, b)⟩, s')⟩
lemma sgStepPMF_def (hq : IsSGTransitionLaw q) (hπ₁ : IsSGBehavioral₁ π₁)
    (hπ₂ : IsSGBehavioral₂ π₂) (n : ℕ) (h : ∀ i : Finset.Iic n, SGTrajCoord S A B i) :
    sgStepPMF hq hπ₁ hπ₂ n h =
      let u := sgCurrState h
      (hπ₁ n h).toPMF.bind fun a ↦
        (hπ₂ n h).toPMF.bind fun b ↦
          (hq.isProbDist u a b).toPMF.map fun s' ↦ ⟨(⟨u, (a, b)⟩, s')⟩ := rfl

/-- One-step Markov kernel at epoch `n` mapping finite trajectory prefixes to the distribution of
the `(n + 1)`-st coordinate. -/
noncomputable def sgStepKernel (hq : IsSGTransitionLaw q) (hπ₁ : IsSGBehavioral₁ π₁)
    (hπ₂ : IsSGBehavioral₂ π₂) (n : ℕ) :
    Kernel (∀ i : Finset.Iic n, SGTrajCoord S A B i) (SGTrajCoord S A B (n + 1)) :=
  ⟨fun h ↦ (sgStepPMF hq hπ₁ hπ₂ n h).toMeasure, .of_discrete⟩
lemma sgStepKernel_def (hq : IsSGTransitionLaw q) (hπ₁ : IsSGBehavioral₁ π₁)
    (hπ₂ : IsSGBehavioral₂ π₂) (n : ℕ) : sgStepKernel hq hπ₁ hπ₂ n =
      ⟨fun h ↦ (sgStepPMF hq hπ₁ hπ₂ n h).toMeasure, .of_discrete⟩ := rfl
lemma sgStepKernel_apply (hq : IsSGTransitionLaw q) (hπ₁ : IsSGBehavioral₁ π₁)
    (hπ₂ : IsSGBehavioral₂ π₂) (n : ℕ) (h : ∀ i : Finset.Iic n, SGTrajCoord S A B i) :
    sgStepKernel hq hπ₁ hπ₂ n h = (sgStepPMF hq hπ₁ hπ₂ n h).toMeasure := rfl
/-- Every epoch kernel `sgStepKernel hq hπ₁ hπ₂ n` is a Markov kernel. -/
instance instIsMarkovKernelSGStepKernel (hq : IsSGTransitionLaw q) (hπ₁ : IsSGBehavioral₁ π₁)
    (hπ₂ : IsSGBehavioral₂ π₂) (n : ℕ) : IsMarkovKernel (sgStepKernel hq hπ₁ hπ₂ n) :=
  ⟨fun h ↦ PMF.toMeasure.isProbabilityMeasure (sgStepPMF hq hπ₁ hπ₂ n h)⟩

/-- Infinite-horizon trajectory probability measure `P_{π₁, π₂}(· | X₀ = s)` on
`∀ n, SGTrajCoord S A B n` constructed via `ProbabilityTheory.Kernel.trajMeasure`. -/
noncomputable def sgTrajMeasure (hq : IsSGTransitionLaw q) (hπ₁ : IsSGBehavioral₁ π₁)
    (hπ₂ : IsSGBehavioral₂ π₂) (s : S) : Measure (∀ n, SGTrajCoord S A B n) :=
  Kernel.trajMeasure (Measure.dirac ⟨s⟩) (sgStepKernel hq hπ₁ hπ₂)
lemma sgTrajMeasure_def (hq : IsSGTransitionLaw q) (hπ₁ : IsSGBehavioral₁ π₁)
    (hπ₂ : IsSGBehavioral₂ π₂) (s : S) : sgTrajMeasure hq hπ₁ hπ₂ s =
      Kernel.trajMeasure (Measure.dirac ⟨s⟩) (sgStepKernel hq hπ₁ hπ₂) := rfl
/-- `sgTrajMeasure hq hπ₁ hπ₂ s` is a probability measure for every initial state `s`. -/
instance instIsProbabilityMeasureSGTrajMeasure (hq : IsSGTransitionLaw q)
    (hπ₁ : IsSGBehavioral₁ π₁) (hπ₂ : IsSGBehavioral₂ π₂) (s : S) :
    IsProbabilityMeasure (sgTrajMeasure hq hπ₁ hπ₂ s) := by
  rw [sgTrajMeasure_def]; infer_instance

/-- Limiting average (undiscounted) expected payoff `φ(s, π₁, π₂)` for player I starting from
initial state `s` under behavioral strategy pair `(π₁, π₂)` (Equation (2.1)). -/
noncomputable def sgLimitingAvgPayoff (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ) (s : S)
    (hπ₁ : IsSGBehavioral₁ π₁) (hπ₂ : IsSGBehavioral₂ π₂) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
    ∫ ω, sgEpochReward r m ω ∂(sgTrajMeasure hq hπ₁ hπ₂ s)) Filter.atTop
lemma sgLimitingAvgPayoff_def (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ) (s : S)
    (hπ₁ : IsSGBehavioral₁ π₁) (hπ₂ : IsSGBehavioral₂ π₂) :
    sgLimitingAvgPayoff hq r s hπ₁ hπ₂ =
      Filter.liminf (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
        ∫ ω, sgEpochReward r m ω ∂(sgTrajMeasure hq hπ₁ hπ₂ s)) Filter.atTop := rfl

/-- Explicit nonnegative uniform reward bound `∑ s, ∑ a, ∑ b, |r s a b|` on a finite stochastic
game. -/
def sgUniformRewardBound (r : ∀ s, A s → B s → ℝ) : ℝ :=
  ∑ s : S, ∑ a : A s, ∑ b : B s, |r s a b|
lemma sgUniformRewardBound_def (r : ∀ s, A s → B s → ℝ) :
    sgUniformRewardBound r = ∑ s : S, ∑ a : A s, ∑ b : B s, |r s a b| := rfl
lemma sgUniformRewardBound_nonneg (r : ∀ s, A s → B s → ℝ) : 0 ≤ sgUniformRewardBound r :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
lemma abs_le_sgUniformRewardBound (r : ∀ s, A s → B s → ℝ) (s : S) (a : A s) (b : B s) :
    |r s a b| ≤ sgUniformRewardBound r :=
  (Finset.single_le_sum (f := fun b' ↦ |r s a b'|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)).trans
    ((Finset.single_le_sum (f := fun a' ↦ ∑ b' : B s, |r s a' b'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (f := fun s' ↦ ∑ a' : A s', ∑ b' : B s', |r s' a' b'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ s)))

/-- Transition probability matrix `Q(f₁, f₂)` induced by stationary strategies `f₁` and `f₂`
(Definition 2). -/
def sgPolicyMatrix (q : ∀ s, A s → B s → S → ℝ) (f₁ : ∀ s, A s → ℝ) (f₂ : ∀ s, B s → ℝ) :
    Matrix S S ℝ := Matrix.of fun s s' ↦ ∑ a : A s, ∑ b : B s, f₁ s a * f₂ s b * q s a b s'
omit [Fintype S] in
lemma sgPolicyMatrix_def (q : ∀ s, A s → B s → S → ℝ) (f₁ : ∀ s, A s → ℝ) (f₂ : ∀ s, B s → ℝ) :
    sgPolicyMatrix q f₁ f₂ =
      Matrix.of fun s s' ↦ ∑ a : A s, ∑ b : B s, f₁ s a * f₂ s b * q s a b s' := rfl
omit [Fintype S] in
@[simp, grind =] lemma sgPolicyMatrix_apply (q : ∀ s, A s → B s → S → ℝ) (f₁ : ∀ s, A s → ℝ)
    (f₂ : ∀ s, B s → ℝ) (s s' : S) :
    sgPolicyMatrix q f₁ f₂ s s' = ∑ a : A s, ∑ b : B s, f₁ s a * f₂ s b * q s a b s' := rfl

/-- Expected one-step reward vector `r(f₁, f₂)` induced by stationary strategies `f₁` and `f₂`. -/
def sgPolicyReward (r : ∀ s, A s → B s → ℝ) (f₁ : ∀ s, A s → ℝ) (f₂ : ∀ s, B s → ℝ) (s : S) : ℝ :=
  ∑ a : A s, ∑ b : B s, f₁ s a * f₂ s b * r s a b
omit [Fintype S] in
lemma sgPolicyReward_def (r : ∀ s, A s → B s → ℝ) (f₁ : ∀ s, A s → ℝ) (f₂ : ∀ s, B s → ℝ) :
    sgPolicyReward r f₁ f₂ = fun s ↦ ∑ a : A s, ∑ b : B s, f₁ s a * f₂ s b * r s a b := rfl
omit [Fintype S] in
@[simp, grind =] lemma sgPolicyReward_apply (r : ∀ s, A s → B s → ℝ) (f₁ : ∀ s, A s → ℝ)
    (f₂ : ∀ s, B s → ℝ) (s : S) :
    sgPolicyReward r f₁ f₂ s = ∑ a : A s, ∑ b : B s, f₁ s a * f₂ s b * r s a b := rfl

/-- Maximin lower value `sup_{π₁ ∈ Π₁} inf_{π₂ ∈ Π₂} φ(s, π₁, π₂)` at initial state `s`. -/
noncomputable def sgLowerValue (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ) (s : S) : ℝ :=
  sSup {v : ℝ | ∃ (π₁ : SGBehavioral₁ S A B) (hπ₁ : IsSGBehavioral₁ π₁),
    v = sInf {w : ℝ | ∃ (π₂ : SGBehavioral₂ S A B) (hπ₂ : IsSGBehavioral₂ π₂),
      w = sgLimitingAvgPayoff hq r s hπ₁ hπ₂}}
lemma sgLowerValue_def (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ) (s : S) :
    sgLowerValue hq r s = sSup {v : ℝ | ∃ (π₁ : SGBehavioral₁ S A B) (hπ₁ : IsSGBehavioral₁ π₁),
      v = sInf {w : ℝ | ∃ (π₂ : SGBehavioral₂ S A B) (hπ₂ : IsSGBehavioral₂ π₂),
        w = sgLimitingAvgPayoff hq r s hπ₁ hπ₂}} := rfl

/-- Minimax upper value `inf_{π₂ ∈ Π₂} sup_{π₁ ∈ Π₁} φ(s, π₁, π₂)` at initial state `s`. -/
noncomputable def sgUpperValue (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ) (s : S) : ℝ :=
  sInf {v : ℝ | ∃ (π₂ : SGBehavioral₂ S A B) (hπ₂ : IsSGBehavioral₂ π₂),
    v = sSup {w : ℝ | ∃ (π₁ : SGBehavioral₁ S A B) (hπ₁ : IsSGBehavioral₁ π₁),
      w = sgLimitingAvgPayoff hq r s hπ₁ hπ₂}}
lemma sgUpperValue_def (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ) (s : S) :
    sgUpperValue hq r s = sInf {v : ℝ | ∃ (π₂ : SGBehavioral₂ S A B) (hπ₂ : IsSGBehavioral₂ π₂),
      v = sSup {w : ℝ | ∃ (π₁ : SGBehavioral₁ S A B) (hπ₁ : IsSGBehavioral₁ π₁),
        w = sgLimitingAvgPayoff hq r s hπ₁ hπ₂}} := rfl

/-- Value vector condition (Definition 3): `sgLowerValue hq r s = φ s` and
`sgUpperValue hq r s = φ s` for every initial state `s ∈ S`. -/
def HasSGValueVector (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ) (φ : S → ℝ) : Prop :=
  ∀ s : S, sgLowerValue hq r s = φ s ∧ sgUpperValue hq r s = φ s
lemma hasSGValueVector_def (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ) (φ : S → ℝ) :
    HasSGValueVector hq r φ = ∀ s : S, sgLowerValue hq r s = φ s ∧ sgUpperValue hq r s = φ s := rfl
@[simp, grind =] lemma hasSGValueVector_iff (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ)
    {φ : S → ℝ} : HasSGValueVector hq r φ ↔
      ∀ s : S, sgLowerValue hq r s = φ s ∧ sgUpperValue hq r s = φ s := Iff.rfl

/-- Optimal behavioral strategy pair condition (Definition 3):
`φ(s, π₁, π₂*) ≤ φ(s) ≤ φ(s, π₁*, π₂)` for all `s ∈ S` and all `(π₁, π₂) ∈ Π₁ × Π₂`. -/
def IsSGOptimalStrategyPair (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ)
    {π₁star : SGBehavioral₁ S A B} {π₂star : SGBehavioral₂ S A B}
    (hπ₁star : IsSGBehavioral₁ π₁star) (hπ₂star : IsSGBehavioral₂ π₂star) (φ : S → ℝ) : Prop :=
  ∀ s : S,
    (∀ (π₁ : SGBehavioral₁ S A B) (hπ₁ : IsSGBehavioral₁ π₁),
      sgLimitingAvgPayoff hq r s hπ₁ hπ₂star ≤ φ s) ∧
    (∀ (π₂ : SGBehavioral₂ S A B) (hπ₂ : IsSGBehavioral₂ π₂),
      φ s ≤ sgLimitingAvgPayoff hq r s hπ₁star hπ₂)
lemma isSGOptimalStrategyPair_def (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ)
    {π₁star : SGBehavioral₁ S A B} {π₂star : SGBehavioral₂ S A B}
    (hπ₁star : IsSGBehavioral₁ π₁star) (hπ₂star : IsSGBehavioral₂ π₂star) (φ : S → ℝ) :
    IsSGOptimalStrategyPair hq r hπ₁star hπ₂star φ = ∀ s : S,
      (∀ (π₁ : SGBehavioral₁ S A B) (hπ₁ : IsSGBehavioral₁ π₁),
        sgLimitingAvgPayoff hq r s hπ₁ hπ₂star ≤ φ s) ∧
      (∀ (π₂ : SGBehavioral₂ S A B) (hπ₂ : IsSGBehavioral₂ π₂),
        φ s ≤ sgLimitingAvgPayoff hq r s hπ₁star hπ₂) := rfl
@[simp, grind =] lemma isSGOptimalStrategyPair_iff (hq : IsSGTransitionLaw q)
    (r : ∀ s, A s → B s → ℝ) {π₁star : SGBehavioral₁ S A B} {π₂star : SGBehavioral₂ S A B}
    (hπ₁star : IsSGBehavioral₁ π₁star) (hπ₂star : IsSGBehavioral₂ π₂star) {φ : S → ℝ} :
    IsSGOptimalStrategyPair hq r hπ₁star hπ₂star φ ↔ ∀ s : S,
      (∀ (π₁ : SGBehavioral₁ S A B) (hπ₁ : IsSGBehavioral₁ π₁),
        sgLimitingAvgPayoff hq r s hπ₁ hπ₂star ≤ φ s) ∧
      (∀ (π₂ : SGBehavioral₂ S A B) (hπ₂ : IsSGBehavioral₂ π₂),
        φ s ≤ sgLimitingAvgPayoff hq r s hπ₁star hπ₂) := Iff.rfl

end TrajectoryAndStationaryDefs

/-! ### 4. Single-controller undiscounted Markov decision process definitions -/

section MDPDefs

universe u
variable {S : Type u} {A : S → Type u}

/-- Single-controller Markov decision process transition law `q : ∀ s, A s → S → ℝ` (reusing the
canonical `ProbabilityTheory.IsStateDepMDPKernel` carrier). -/
abbrev IsMDPTransitionLaw [Fintype S] (q : ∀ s, A s → S → ℝ) : Prop :=
  IsStateDepMDPKernel q
lemma isMDPTransitionLaw_def [Fintype S] (q : ∀ s, A s → S → ℝ) :
    IsMDPTransitionLaw q = ∀ s (a : A s), (∀ s', 0 ≤ q s a s') ∧ ∑ s', q s a s' = 1 := rfl
lemma isMDPTransitionLaw_iff [Fintype S] {q : ∀ s, A s → S → ℝ} :
    IsMDPTransitionLaw q ↔ ∀ s (a : A s), (∀ s', 0 ≤ q s a s') ∧ ∑ s', q s a s' = 1 := Iff.rfl

/-- Coordinate family of an infinite MDP trajectory in `S × ((Σ s, A s) × S)^∞`. -/
abbrev MDPTrajCoord (S : Type u) (A : S → Type u) : ℕ → Type u
  | 0 => DiscreteSample S
  | _ + 1 => DiscreteSample ((Σ s : S, A s) × S)
/-- Unconditional discrete measurable space on every MDP trajectory coordinate. -/
instance instMeasurableSpaceMDPTrajCoord (S : Type u) (A : S → Type u) :
    ∀ n, MeasurableSpace (MDPTrajCoord S A n)
  | 0 => DiscreteSample.instMeasurableSpace S
  | _ + 1 => DiscreteSample.instMeasurableSpace ((Σ s : S, A s) × S)
/-- Every MDP trajectory coordinate carries a `DiscreteMeasurableSpace`. -/
instance instDiscreteMeasurableSpaceMDPTrajCoord (S : Type u) (A : S → Type u) :
    ∀ n, DiscreteMeasurableSpace (MDPTrajCoord S A n)
  | 0 => DiscreteSample.instDiscreteMeasurableSpace S
  | _ + 1 => DiscreteSample.instDiscreteMeasurableSpace ((Σ s : S, A s) × S)
/-- Every MDP trajectory coordinate has measurable singletons. -/
instance instMeasurableSingletonClassMDPTrajCoord (S : Type u) (A : S → Type u) (n : ℕ) :
    MeasurableSingletonClass (MDPTrajCoord S A n) := inferInstance
/-- Finite-type structure on `MDPTrajCoord S A n` when `S` and `A s` are finite. -/
instance instFintypeMDPTrajCoord [Fintype S] [∀ s, Fintype (A s)] :
    ∀ n, Fintype (MDPTrajCoord S A n)
  | 0 => inferInstanceAs (Fintype (DiscreteSample S))
  | _ + 1 => inferInstanceAs (Fintype (DiscreteSample ((Σ s : S, A s) × S)))

/-- Current state extracted from a finite MDP trajectory prefix up to epoch `n`. -/
def mdpCurrState : ∀ {n : ℕ}, (∀ i : Finset.Iic n, MDPTrajCoord S A i) → S
  | 0, h => (h ⟨0, Finset.mem_Iic.mpr le_rfl⟩).val
  | k + 1, h => (h ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩).val.2
@[simp, grind =] lemma mdpCurrState_zero (h : ∀ i : Finset.Iic (0 : ℕ), MDPTrajCoord S A i.1) :
    mdpCurrState h = (h ⟨0, Finset.mem_Iic.mpr le_rfl⟩).val := rfl
@[simp, grind =] lemma mdpCurrState_succ {k : ℕ}
    (h : ∀ i : Finset.Iic (k + 1), MDPTrajCoord S A i.1) :
    mdpCurrState h = (h ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩).val.2 := rfl

/-- Ambient behavioral strategy type `Π` of the decision maker in an undiscounted MDP. -/
abbrev MDPBehavioralStrategy (S : Type u) (A : S → Type u) : Type u :=
  ∀ (n : ℕ) (h : ∀ i : Finset.Iic n, MDPTrajCoord S A i), A (mdpCurrState h) → ℝ

/-- Validity predicate for an MDP behavioral strategy `π`. -/
def IsMDPBehavioral [∀ s, Fintype (A s)] (π : MDPBehavioralStrategy S A) : Prop :=
  ∀ n h, IsProbDist (π n h)
lemma isMDPBehavioral_def [∀ s, Fintype (A s)] (π : MDPBehavioralStrategy S A) :
    IsMDPBehavioral π = ∀ n h, IsProbDist (π n h) := rfl
@[simp, grind =] lemma isMDPBehavioral_iff [∀ s, Fintype (A s)] {π : MDPBehavioralStrategy S A} :
    IsMDPBehavioral π ↔ ∀ n h, IsProbDist (π n h) := Iff.rfl

/-- Stage reward observable at index `m` along an infinite MDP trajectory `ω`. -/
def mdpEpochReward (r : ∀ s, A s → ℝ) : ℕ → (∀ n, MDPTrajCoord S A n) → ℝ
  | 0, _ => 0
  | k + 1, ω => r (ω (k + 1)).val.1.1 (ω (k + 1)).val.1.2
@[simp, grind =] lemma mdpEpochReward_zero (r : ∀ s, A s → ℝ) (ω : ∀ n, MDPTrajCoord S A n) :
    mdpEpochReward r 0 ω = 0 := rfl
@[simp, grind =] lemma mdpEpochReward_succ (r : ∀ s, A s → ℝ) (k : ℕ)
    (ω : ∀ n, MDPTrajCoord S A n) :
    mdpEpochReward r (k + 1) ω = r (ω (k + 1)).val.1.1 (ω (k + 1)).val.1.2 := rfl

/-- Coordinatewise embedding of an MDP coordinate into a dummy-player-II SG coordinate. -/
def mdpCoordToSG : ∀ n : ℕ, MDPTrajCoord S A n → SGTrajCoord S A (fun _ ↦ PUnit.{u + 1}) n
  | 0, z => z
  | _ + 1, z => ⟨(⟨z.val.1.1, (z.val.1.2, PUnit.unit)⟩, z.val.2)⟩
/-- Coordinatewise projection from a dummy-player-II SG coordinate to an MDP coordinate. -/
def mdpCoordFromSG : ∀ n : ℕ, SGTrajCoord S A (fun _ ↦ PUnit.{u + 1}) n → MDPTrajCoord S A n
  | 0, z => z
  | _ + 1, z => ⟨(⟨z.val.1.1, z.val.1.2.1⟩, z.val.2)⟩

/-- Coordinatewise measurable equivalence between `MDPTrajCoord S A n` and
`SGTrajCoord S A (fun _ ↦ PUnit) n`. -/
def mdpCoordEquivSG (n : ℕ) :
    MDPTrajCoord S A n ≃ᵐ SGTrajCoord S A (fun _ ↦ PUnit.{u + 1}) n where
  toFun := mdpCoordToSG n
  invFun := mdpCoordFromSG n
  left_inv z := by cases n <;> rfl
  right_inv z := by cases n <;> rfl
  measurable_toFun := .of_discrete
  measurable_invFun := .of_discrete
@[simp] lemma mdpCoordEquivSG_apply (n : ℕ) (z : MDPTrajCoord S A n) :
    mdpCoordEquivSG n z = mdpCoordToSG n z := rfl
@[simp] lemma mdpCoordEquivSG_symm_apply (n : ℕ)
    (z : SGTrajCoord S A (fun _ ↦ PUnit.{u + 1}) n) :
    (mdpCoordEquivSG n).symm z = mdpCoordFromSG n z := rfl

/-- Full-trajectory measurable equivalence between `∀ n, MDPTrajCoord S A n` and
`∀ n, SGTrajCoord S A (fun _ ↦ PUnit) n`. -/
def mdpTrajEquivSG :
    (∀ n, MDPTrajCoord S A n) ≃ᵐ (∀ n, SGTrajCoord S A (fun _ ↦ PUnit.{u + 1}) n) :=
  MeasurableEquiv.piCongrRight fun n ↦ mdpCoordEquivSG (S := S) (A := A) n
@[simp] lemma mdpTrajEquivSG_symm_apply
    (ω : ∀ n, SGTrajCoord S A (fun _ ↦ PUnit.{u + 1}) n) (n : ℕ) :
    (mdpTrajEquivSG (S := S) (A := A)).symm ω n = mdpCoordFromSG n (ω n) := rfl

/-- Finite-prefix equivalence between MDP prefixes and dummy-player-II stochastic game prefixes. -/
def mdpPrefixEquivSG (n : ℕ) :
    (∀ i : Finset.Iic n, MDPTrajCoord S A i) ≃
      (∀ i : Finset.Iic n, SGTrajCoord S A (fun _ ↦ PUnit.{u + 1}) i) :=
  Equiv.piCongrRight fun i ↦ (mdpCoordEquivSG (S := S) (A := A) i.1).toEquiv
@[simp] lemma mdpPrefixEquivSG_apply (n : ℕ) (h : ∀ i : Finset.Iic n, MDPTrajCoord S A i)
    (i : Finset.Iic n) : mdpPrefixEquivSG n h i = mdpCoordToSG i.1 (h i) := rfl
@[simp] lemma mdpPrefixEquivSG_symm_apply (n : ℕ)
    (h : ∀ i : Finset.Iic n, SGTrajCoord S A (fun _ ↦ PUnit.{u + 1}) i) (i : Finset.Iic n) :
    (mdpPrefixEquivSG n).symm h i = mdpCoordFromSG i.1 (h i) := rfl
lemma sgCurrState_mdpPrefixEquivSG {n : ℕ} (h : ∀ i : Finset.Iic n, MDPTrajCoord S A i) :
    sgCurrState (mdpPrefixEquivSG n h) = mdpCurrState h := by cases n <;> rfl
lemma mdpCurrState_mdpPrefixEquivSG_symm {n : ℕ}
    (h : ∀ i : Finset.Iic n, SGTrajCoord S A (fun _ ↦ PUnit.{u + 1}) i) :
    mdpCurrState ((mdpPrefixEquivSG n).symm h) = sgCurrState h := by cases n <;> rfl

/-- Lift of an MDP transition law `q` to a stochastic game transition law with dummy player II. -/
theorem isSGTransitionLaw_of_mdp [Fintype S] {q : ∀ s, A s → S → ℝ} (hq : IsMDPTransitionLaw q) :
    IsSGTransitionLaw (B := fun _ ↦ PUnit.{u + 1}) (fun s a _ s' ↦ q s a s') :=
  fun s a _ ↦ hq s a
/-- Unique dummy player-II behavioral strategy on `B = fun _ ↦ PUnit`. -/
def sgUnitBehavioral₂ : SGBehavioral₂ S A (fun _ ↦ PUnit.{u + 1}) := fun _ _ _ ↦ 1
@[simp] lemma sgUnitBehavioral₂_apply (n : ℕ)
    (h : ∀ i : Finset.Iic n, SGTrajCoord S A (fun _ ↦ PUnit.{u + 1}) i) (u : PUnit.{u + 1}) :
    sgUnitBehavioral₂ (S := S) (A := A) n h u = 1 := rfl
/-- `sgUnitBehavioral₂` is a valid player-II behavioral strategy. -/
theorem isSGBehavioral₂_unit : IsSGBehavioral₂ (sgUnitBehavioral₂ (S := S) (A := A)) :=
  fun _ _ ↦ isProbDist_const_one

/-- Transfer of an MDP behavioral strategy `π` to a player-I behavioral strategy on dummy `B`. -/
def mdpBehavioralToSG₁ (π : MDPBehavioralStrategy S A) :
    SGBehavioral₁ S A (fun _ ↦ PUnit.{u + 1}) :=
  fun n h ↦
    π n ((mdpPrefixEquivSG n).symm h) ∘
      Equiv.cast (congrArg A (mdpCurrState_mdpPrefixEquivSG_symm h).symm)
@[simp] lemma mdpBehavioralToSG₁_apply (π : MDPBehavioralStrategy S A) (n : ℕ)
    (h : ∀ i : Finset.Iic n, SGTrajCoord S A (fun _ ↦ PUnit.{u + 1}) i) (a : A (sgCurrState h)) :
    mdpBehavioralToSG₁ π n h a =
      π n ((mdpPrefixEquivSG n).symm h)
        (Equiv.cast (congrArg A (mdpCurrState_mdpPrefixEquivSG_symm h).symm) a) := rfl
/-- Transferring a valid MDP behavioral strategy `π` preserves validity. -/
theorem isSGBehavioral₁_mdp [∀ s, Fintype (A s)] {π : MDPBehavioralStrategy S A}
    (hπ : IsMDPBehavioral π) : IsSGBehavioral₁ (mdpBehavioralToSG₁ π) :=
  fun n h ↦ (hπ n ((mdpPrefixEquivSG n).symm h)).comp_equiv (Equiv.cast _)

/-- Transfer of a player-I behavioral strategy on dummy `B` to an MDP behavioral strategy. -/
def sgBehavioral₁ToMDP (π₁ : SGBehavioral₁ S A (fun _ ↦ PUnit.{u + 1})) :
    MDPBehavioralStrategy S A :=
  fun n h ↦
    π₁ n (mdpPrefixEquivSG n h) ∘ Equiv.cast (congrArg A (sgCurrState_mdpPrefixEquivSG h).symm)
@[simp] lemma sgBehavioral₁ToMDP_apply (π₁ : SGBehavioral₁ S A (fun _ ↦ PUnit.{u + 1})) (n : ℕ)
    (h : ∀ i : Finset.Iic n, MDPTrajCoord S A i) (a : A (mdpCurrState h)) :
    sgBehavioral₁ToMDP π₁ n h a =
      π₁ n (mdpPrefixEquivSG n h)
        (Equiv.cast (congrArg A (sgCurrState_mdpPrefixEquivSG h).symm) a) := rfl
/-- Transferring a valid player-I behavioral strategy on dummy `B` yields a valid MDP strategy. -/
theorem isMDPBehavioral_of_sg [∀ s, Fintype (A s)]
    {π₁ : SGBehavioral₁ S A (fun _ ↦ PUnit.{u + 1})} (hπ₁ : IsSGBehavioral₁ π₁) :
    IsMDPBehavioral (sgBehavioral₁ToMDP π₁) :=
  fun n h ↦ (hπ₁ n (mdpPrefixEquivSG n h)).comp_equiv (Equiv.cast _)

/-- Infinite-horizon trajectory probability measure `P_π(· | X₀ = s)` of an undiscounted MDP on
`∀ n, MDPTrajCoord S A n`. -/
noncomputable def mdpTrajMeasure [Fintype S] [∀ s, Fintype (A s)] {q : ∀ s, A s → S → ℝ}
    (hq : IsMDPTransitionLaw q) {π : MDPBehavioralStrategy S A} (hπ : IsMDPBehavioral π) (s : S) :
    Measure (∀ n, MDPTrajCoord S A n) :=
  (sgTrajMeasure (isSGTransitionLaw_of_mdp hq) (isSGBehavioral₁_mdp hπ) isSGBehavioral₂_unit s).map
    (mdpTrajEquivSG (S := S) (A := A)).symm
lemma mdpTrajMeasure_def [Fintype S] [∀ s, Fintype (A s)] {q : ∀ s, A s → S → ℝ}
    (hq : IsMDPTransitionLaw q) {π : MDPBehavioralStrategy S A} (hπ : IsMDPBehavioral π) (s : S) :
    mdpTrajMeasure hq hπ s = (sgTrajMeasure (isSGTransitionLaw_of_mdp hq)
      (isSGBehavioral₁_mdp hπ) isSGBehavioral₂_unit s).map
      (mdpTrajEquivSG (S := S) (A := A)).symm := rfl
/-- `mdpTrajMeasure hq hπ s` is a probability measure for every initial state `s`. -/
instance instIsProbabilityMeasureMDPTrajMeasure [Fintype S] [∀ s, Fintype (A s)]
    {q : ∀ s, A s → S → ℝ} (hq : IsMDPTransitionLaw q) {π : MDPBehavioralStrategy S A}
    (hπ : IsMDPBehavioral π) (s : S) : IsProbabilityMeasure (mdpTrajMeasure hq hπ s) := by
  rw [mdpTrajMeasure_def]; infer_instance

/-- Limiting average (undiscounted) expected payoff `φ̂(s, π)` of an MDP starting from state `s`
under behavioral strategy `π` (Equation (2.3)). -/
noncomputable def mdpLimitingAvgPayoff [Fintype S] [∀ s, Fintype (A s)] {q : ∀ s, A s → S → ℝ}
    (hq : IsMDPTransitionLaw q) (r : ∀ s, A s → ℝ) (s : S)
    {π : MDPBehavioralStrategy S A} (hπ : IsMDPBehavioral π) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
    ∫ ω, mdpEpochReward r m ω ∂(mdpTrajMeasure hq hπ s)) Filter.atTop
lemma mdpLimitingAvgPayoff_def [Fintype S] [∀ s, Fintype (A s)] {q : ∀ s, A s → S → ℝ}
    (hq : IsMDPTransitionLaw q) (r : ∀ s, A s → ℝ) (s : S)
    {π : MDPBehavioralStrategy S A} (hπ : IsMDPBehavioral π) :
    mdpLimitingAvgPayoff hq r s hπ =
      Filter.liminf (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
        ∫ ω, mdpEpochReward r m ω ∂(mdpTrajMeasure hq hπ s)) Filter.atTop := rfl

end MDPDefs

end Papers.arxiv_2302_07151
