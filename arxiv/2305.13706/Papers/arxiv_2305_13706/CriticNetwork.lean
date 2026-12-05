module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiazheng Chen, Wanchun Liu, Daniel Quevedo,
   Yonghui Li, Branka Vucetic, "Semantic-aware Transmission Scheduling: a Monotonicity-driven
   Deep Reinforcement Learning Approach", arXiv:2305.13706 (v1),
   https://arxiv.org/abs/2305.13706. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Calculus.MeanValue
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Backpropagation
public import Papers.arxiv_2305_13706.ChannelScheduling

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Partially Monotonic Critic Neural Networks

Formalizes Section V of Chen, Liu, Quevedo, Li, and Vucetic (`arXiv:2305.13706v1`) under standard
Lean axioms:
- Canonical real-vector encodings `encodeState` and `encodeAction` for joint MDP states
  `SchedulingState N M hHat` and scheduling actions `SchedulingAction N M`, together with
  componentwise monotonicity (`encodeState_mono`, `encodeState_updateAoI_mono`,
  `encodeState_updateChannel_mono`).
- **Network architecture-enabled monotonicity** (`\label{sec: MA-DDPG}`,
  `\label{eq: network constraint}`): the three-layer separated-branch critic
  `MonotoneArchitectureCritic N M Us Ua`, its weight-sign constraint `SatisfiesWeightConstraint`,
  the sign-projection operator `projectWeights`, the main antitonicity theorem
  `maCritic_antitone_state`, strict state antitonicity `maCritic_strictAnti_state`, its discrete
  scheduling-state corollary `maCritic_antitone_schedulingState`, and strict negativity under
  sigmoid activation `maCritic_neg_of_sigmoid`.
- **Regularization-based monotonicity** (`\label{eq: derivation}`, `\label{eq: MD error}`,
  `\label{eq: J set}`): the deep critic wrapper `DeepCriticNetwork N M`, Type I positive
  partial-derivative penalty `typeIPenalty`, backpropagation adjoint identity
  `partialDerivCoord_eq_adjointAt` (and `partialDerivCoord_sigmoid_eq_adjointAt`),
  coordinatewise antitonicity `antitone_coord_of_partialDerivCoord_nonpos`, Type II positive
  one-step increment penalty `typeIIPenalty` and unit-step antitonicity
  `antitone_nat_step_of_stateIncrement_nonpos`, the action-dependent effective coordinate set
  `effectiveIndexSet`, and the regularized critic loss functions `typeILoss`, `typeIILoss`, and
  `batchLoss`.

## Main declarations

- `Papers.«arxiv-2305.13706».encodeState`, `Papers.«arxiv-2305.13706».encodeState_mono`,
  `Papers.«arxiv-2305.13706».encodeState_updateAoI_succ`,
  `Papers.«arxiv-2305.13706».encodeState_updateChannel_succ`,
  `Papers.«arxiv-2305.13706».encodeAction`.
- `Papers.«arxiv-2305.13706».MonotoneArchitectureCritic`,
  `Papers.«arxiv-2305.13706».MonotoneArchitectureCritic.eval`,
  `Papers.«arxiv-2305.13706».MonotoneArchitectureCritic.SatisfiesWeightConstraint`,
  `Papers.«arxiv-2305.13706».MonotoneArchitectureCritic.projectWeights`,
  `Papers.«arxiv-2305.13706».MonotoneArchitectureCritic.maCritic_antitone_state`,
  `Papers.«arxiv-2305.13706».MonotoneArchitectureCritic.maCritic_strictAnti_state`,
  `Papers.«arxiv-2305.13706».MonotoneArchitectureCritic.maCritic_antitone_schedulingState`,
  `Papers.«arxiv-2305.13706».MonotoneArchitectureCritic.stateBranch_nonpos`,
  `Papers.«arxiv-2305.13706».MonotoneArchitectureCritic.maCritic_neg_of_sigmoid`,
  `Papers.«arxiv-2305.13706».MonotoneArchitectureCritic.maCritic_nonpos_of_sigmoid`,
  `Papers.«arxiv-2305.13706».MonotoneArchitectureCritic.toDeepCriticNetwork`,
  `Papers.«arxiv-2305.13706».MonotoneArchitectureCritic.toDeepCriticNetwork_eval`.
- `Papers.«arxiv-2305.13706».DeepCriticNetwork`,
  `Papers.«arxiv-2305.13706».DeepCriticNetwork.differentiable_eval`,
  `Papers.«arxiv-2305.13706».DeepCriticNetwork.differentiable_eval_sigmoid`,
  `Papers.«arxiv-2305.13706».DeepCriticNetwork.partialDerivCoord_eq_adjointAt`,
  `Papers.«arxiv-2305.13706».DeepCriticNetwork.partialDerivCoord_sigmoid_eq_adjointAt`,
  `Papers.«arxiv-2305.13706».DeepCriticNetwork.antitone_coord_of_typeIPenalty_eq_zero`,
  `Papers.«arxiv-2305.13706».partialDerivCoord`, `Papers.«arxiv-2305.13706».typeIPenalty`,
  `Papers.«arxiv-2305.13706».antitone_coord_of_partialDerivCoord_nonpos`,
  `Papers.«arxiv-2305.13706».stateIncrement`, `Papers.«arxiv-2305.13706».typeIIPenalty`,
  `Papers.«arxiv-2305.13706».antitone_nat_step_of_stateIncrement_nonpos`,
  `Papers.«arxiv-2305.13706».channelCoordIndex`, `Papers.«arxiv-2305.13706».effectiveIndexSet`,
  `Papers.«arxiv-2305.13706».card_effectiveIndexSet`,
  `Papers.«arxiv-2305.13706».antitone_schedulingState_of_typeIIPenalty_eq_zero`,
  `Papers.«arxiv-2305.13706».typeILoss`, `Papers.«arxiv-2305.13706».typeIILoss`,
  `Papers.«arxiv-2305.13706».batchLoss`.
-/

public section

namespace Papers.arxiv_2305_13706

open Finset
open scoped BigOperators

/-! ### 1. State and action vector encodings -/

section VectorEncodings

/-- Index in `Fin (N * (M + 1))` corresponding to device `n`'s AoI coordinate. -/
@[expose] def aoiCoordIndex {N M : ℕ} (n : Fin N) : Fin (N * (M + 1)) :=
  ⟨n.1, by nlinarith [n.2]⟩

lemma aoiCoordIndex_def {N M : ℕ} (n : Fin N) :
    aoiCoordIndex (M := M) n = ⟨n.1, by nlinarith [n.2]⟩ := rfl

@[simp, grind =]
lemma val_aoiCoordIndex {N M : ℕ} (n : Fin N) :
    (aoiCoordIndex (M := M) n).1 = n.1 := rfl

lemma aoiCoordIndex_lt {N M : ℕ} (n : Fin N) :
    (aoiCoordIndex (M := M) n).1 < N := n.2

/-- Index in `Fin (N * (M + 1))` corresponding to channel state entry `(n, m)`. -/
@[expose] def channelCoordIndex {N M : ℕ} (n : Fin N) (m : Fin M) : Fin (N * (M + 1)) :=
  ⟨N + (n.1 * M + m.1), by nlinarith [n.2, m.2]⟩

lemma channelCoordIndex_def {N M : ℕ} (n : Fin N) (m : Fin M) :
    channelCoordIndex n m = ⟨N + (n.1 * M + m.1), by nlinarith [n.2, m.2]⟩ := rfl

@[simp, grind =]
lemma val_channelCoordIndex {N M : ℕ} (n : Fin N) (m : Fin M) :
    (channelCoordIndex n m).1 = N + (n.1 * M + m.1) := rfl

lemma le_val_channelCoordIndex {N M : ℕ} (n : Fin N) (m : Fin M) :
    N ≤ (channelCoordIndex n m).1 := by
  simp

lemma channelCoordIndex_injective {N M : ℕ} :
    Function.Injective (fun p : Fin N × Fin M ↦ channelCoordIndex p.1 p.2) := by
  rintro ⟨n₁, m₁⟩ ⟨n₂, m₂⟩ h
  have hval : N + (n₁.1 * M + m₁.1) = N + (n₂.1 * M + m₂.1) := congrArg Fin.val h
  have hlin : n₁.1 * M + m₁.1 = n₂.1 * M + m₂.1 := by omega
  have hM : 0 < M := Nat.zero_lt_of_lt m₁.2
  have hn : n₁.1 = n₂.1 := by
    have hdiv := congrArg (· / M) hlin
    rw [Nat.add_comm (n₁.1 * M), Nat.add_comm (n₂.1 * M),
      Nat.add_mul_div_right _ _ hM, Nat.add_mul_div_right _ _ hM,
      Nat.div_eq_of_lt m₁.2, Nat.div_eq_of_lt m₂.2] at hdiv
    omega
  have hm : m₁.1 = m₂.1 := by
    have hmod := congrArg (· % M) hlin
    rw [Nat.add_comm (n₁.1 * M), Nat.add_comm (n₂.1 * M),
      Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt m₁.2, Nat.mod_eq_of_lt m₂.2] at hmod
    exact hmod
  exact Prod.ext (Fin.ext hn) (Fin.ext hm)

lemma aoiCoordIndex_ne_channelCoordIndex {N M : ℕ} (n₁ n₂ : Fin N) (m : Fin M) :
    aoiCoordIndex n₁ ≠ channelCoordIndex n₂ m := by
  intro h
  have hval := congrArg Fin.val h
  simp only [val_aoiCoordIndex, val_channelCoordIndex] at hval
  omega

/-- Canonical real-vector encoding of a joint MDP state `s = (τ, H)` into `Fin (N * (M + 1)) → ℝ`,
placing the `N` AoI coordinates first and the `N * M` channel coordinates after them. -/
@[expose] def encodeState {N M hHat : ℕ} (s : SchedulingState N M hHat) :
    Fin (N * (M + 1)) → ℝ :=
  fun i ↦
    if h : i.1 < N then
      ((s.1 ⟨i.1, h⟩ : ℕ) : ℝ)
    else
      have hM : 0 < M := by
        by_contra hM0
        have hM' : M = 0 := Nat.eq_zero_of_not_pos hM0
        have hi : i.1 < N := by simpa [hM'] using i.2
        exact h hi
      have hk : i.1 - N < M * N := by
        have hi : i.1 < N + M * N := by
          calc
            i.1 < N * (M + 1) := i.2
            _ = N + M * N := by ring
        omega
      let n : Fin N := ⟨(i.1 - N) / M, Nat.div_lt_of_lt_mul hk⟩
      let m : Fin M := ⟨(i.1 - N) % M, Nat.mod_lt _ hM⟩
      ((s.2 n m : ℕ) : ℝ)

lemma encodeState_def {N M hHat : ℕ} (s : SchedulingState N M hHat) :
    encodeState s = fun (i : Fin (N * (M + 1))) ↦
      if h : i.1 < N then
        ((s.1 ⟨i.1, h⟩ : ℕ) : ℝ)
      else
        have hM : 0 < M := by
          by_contra hM0
          have hM' : M = 0 := Nat.eq_zero_of_not_pos hM0
          have hi : i.1 < N := by simpa [hM'] using i.2
          exact h hi
        have hk : i.1 - N < M * N := by
          have hi : i.1 < N + M * N := by
            calc
              i.1 < N * (M + 1) := i.2
              _ = N + M * N := by ring
          omega
        let n : Fin N := ⟨(i.1 - N) / M, Nat.div_lt_of_lt_mul hk⟩
        let m : Fin M := ⟨(i.1 - N) % M, Nat.mod_lt _ hM⟩
        ((s.2 n m : ℕ) : ℝ) := rfl

@[simp, grind =]
lemma encodeState_apply_aoi {N M hHat : ℕ} (s : SchedulingState N M hHat) (n : Fin N) :
    encodeState s (aoiCoordIndex n) = ((s.1 n : ℕ) : ℝ) := by
  simp [encodeState_def, n.2]

@[simp, grind =]
lemma encodeState_apply_channel {N M hHat : ℕ} (s : SchedulingState N M hHat)
    (n : Fin N) (m : Fin M) :
    encodeState s (channelCoordIndex n m) = ((s.2 n m : ℕ) : ℝ) := by
  have hnot : ¬ (channelCoordIndex n m).1 < N := by
    simp
  have hM : 0 < M := Nat.zero_lt_of_lt m.2
  simp only [encodeState_def, hnot, ↓reduceDIte]
  simp only [val_channelCoordIndex, Nat.add_sub_cancel_left, Nat.add_comm (n.1 * M),
    Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt m.2, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt m.2, Fin.eta]

/-- Componentwise order preservation of `encodeState`. -/
theorem encodeState_mono {N M hHat : ℕ} {s₁ s₂ : SchedulingState N M hHat}
    (hs : s₁.1 ≤ s₂.1 ∧ s₁.2 ≤ s₂.2) :
    encodeState s₁ ≤ encodeState s₂ := by
  intro i
  simp only [encodeState_def]
  split_ifs with hi
  · exact Nat.cast_le.mpr (hs.1 ⟨i.1, hi⟩)
  · exact Nat.cast_le.mpr (hs.2 _ _)

/-- Increasing a single device's AoI coordinate increases `encodeState` componentwise. -/
theorem encodeState_updateAoI_mono {N M hHat : ℕ} (τ : AoIState N)
    (H : ChannelState N M hHat) (n : Fin N) {τn' : ℕ+} (hτ : τ n ≤ τn') :
    encodeState (τ, H) ≤ encodeState (updateAoI τ n τn', H) :=
  encodeState_mono ⟨le_updateAoI τ n hτ, le_rfl⟩

/-- Increasing a single channel entry increases `encodeState` componentwise. -/
theorem encodeState_updateChannel_mono {N M hHat : ℕ} (τ : AoIState N)
    (H : ChannelState N M hHat) (n : Fin N) (m : Fin M) {h' : Fin hHat} (hh : H n m ≤ h') :
    encodeState (τ, H) ≤ encodeState (τ, updateChannel H n m h') := by
  refine encodeState_mono ⟨le_rfl, fun k j ↦ ?_⟩
  by_cases hk : k = n
  · subst hk
    by_cases hj : j = m
    · subst hj
      simpa using hh
    · simp [hj]
  · simp [hk]

private lemma eq_aoiCoordIndex_or_channelCoordIndex {N M : ℕ} (i : Fin (N * (M + 1))) :
    (∃ n : Fin N, i = aoiCoordIndex n) ∨
      (∃ (n : Fin N) (m : Fin M), i = channelCoordIndex n m) := by
  by_cases hi : i.1 < N
  · exact Or.inl ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
  · have hM : 0 < M := by
      by_contra hM0
      have hM' : M = 0 := Nat.eq_zero_of_not_pos hM0
      have hi' : i.1 < N := by simpa [hM'] using i.2
      exact hi hi'
    have hk : i.1 - N < M * N := by
      have hi' : i.1 < N + M * N := by
        calc
          i.1 < N * (M + 1) := i.2
          _ = N + M * N := by ring
      omega
    refine Or.inr ⟨⟨(i.1 - N) / M, Nat.div_lt_of_lt_mul hk⟩,
      ⟨(i.1 - N) % M, Nat.mod_lt _ hM⟩, Fin.ext ?_⟩
    simp only [val_channelCoordIndex]
    have hdiv : (i.1 - N) / M * M + (i.1 - N) % M = i.1 - N := by
      rw [mul_comm]
      exact Nat.div_add_mod (i.1 - N) M
    omega

/-- Incrementing device `n`'s AoI by `1` shifts `encodeState` by the unit basis vector
`Pi.single (aoiCoordIndex n) 1` (`\label{eq: MD error}`). -/
theorem encodeState_updateAoI_succ {N M hHat : ℕ} (τ : AoIState N)
    (H : ChannelState N M hHat) (n : Fin N) :
    encodeState (updateAoI τ n (τ n + 1), H) =
      encodeState (τ, H) + Pi.single (aoiCoordIndex n) 1 := by
  ext i
  rcases eq_aoiCoordIndex_or_channelCoordIndex i with ⟨n', rfl⟩ | ⟨n', m', rfl⟩
  · simp only [Pi.add_apply, encodeState_apply_aoi]
    by_cases hn : n' = n
    · rcases hn with rfl
      simp [PNat.add_coe]
    · have hne : aoiCoordIndex (M := M) n' ≠ aoiCoordIndex (M := M) n :=
        fun h ↦ hn (Fin.ext (by simpa using congrArg Fin.val h))
      simp [hn, hne]
  · simp [(aoiCoordIndex_ne_channelCoordIndex n n' m').symm]

/-- Incrementing channel entry `(n, m)` by `1` shifts `encodeState` by the unit basis vector
`Pi.single (channelCoordIndex n m) 1` (`\label{eq: MD error}`). -/
theorem encodeState_updateChannel_succ {N M hHat : ℕ} (τ : AoIState N)
    (H : ChannelState N M hHat) (n : Fin N) (m : Fin M) (hh : (H n m).1 + 1 < hHat) :
    encodeState (τ, updateChannel H n m ⟨(H n m).1 + 1, hh⟩) =
      encodeState (τ, H) + Pi.single (channelCoordIndex n m) 1 := by
  ext i
  rcases eq_aoiCoordIndex_or_channelCoordIndex i with ⟨n', rfl⟩ | ⟨n', m', rfl⟩
  · simp [aoiCoordIndex_ne_channelCoordIndex]
  · simp only [Pi.add_apply, encodeState_apply_channel]
    by_cases hn : n' = n
    · rw [hn]
      by_cases hm : m' = m
      · rw [hm]
        simp
      · have hne : channelCoordIndex n m' ≠ channelCoordIndex n m :=
          fun h ↦ hm (Prod.ext_iff.mp (@channelCoordIndex_injective N M (n, m') (n, m) h)).2
        simp [hm, hne]
    · have hne : channelCoordIndex n' m' ≠ channelCoordIndex n m :=
        fun h ↦ hn (Prod.ext_iff.mp (@channelCoordIndex_injective N M (n', m') (n, m) h)).1
      simp [hn, hne]

/-- Canonical real-vector encoding of a scheduling action `a : SchedulingAction N M` into
`Fin N → ℝ`. -/
@[expose] def encodeAction {N M : ℕ} (a : SchedulingAction N M) : Fin N → ℝ :=
  fun n ↦ ((a n : ℕ) : ℝ)

lemma encodeAction_def {N M : ℕ} (a : SchedulingAction N M) :
    encodeAction a = fun n ↦ ((a n : ℕ) : ℝ) := rfl

@[simp, grind =]
lemma encodeAction_apply {N M : ℕ} (a : SchedulingAction N M) (n : Fin N) :
    encodeAction a n = ((a n : ℕ) : ℝ) := rfl

end VectorEncodings

/-! ### 2. Network architecture-enabled monotonicity (MA-DDPG) -/

section ArchitectureMonotonicity

/-- Three-layer separated-branch critic neural network architecture (`\label{sec: MA-DDPG}`),
combining a `Us`-unit hidden branch over the `N * (M + 1)`-dimensional state input and a
`Ua`-unit hidden branch over the `N`-dimensional action input at a scalar output node. -/
@[ext]
structure MonotoneArchitectureCritic (N M Us Ua : ℕ) where
  /-- Input-to-hidden affine layer for the state branch. -/
  stateLayer : NeuralNetwork.AffineLayer (N * (M + 1)) Us
  /-- Input-to-hidden affine layer for the action branch. -/
  actionLayer : NeuralNetwork.AffineLayer N Ua
  /-- Hidden-to-output weights for the state branch. -/
  stateOutWeight : Fin Us → ℝ
  /-- Hidden-to-output weights for the action branch. -/
  actionOutWeight : Fin Ua → ℝ
  /-- Output bias at the scalar critic output neuron. -/
  outBias : ℝ

namespace MonotoneArchitectureCritic

variable {N M Us Ua : ℕ}

/-- Scalar critic output `Q(s, a; β)` evaluated with scalar hidden activation `σ`. -/
@[expose] def eval (c : MonotoneArchitectureCritic N M Us Ua) (σ : ℝ → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) : ℝ :=
  ∑ j : Fin Us, c.stateOutWeight j * σ (c.stateLayer.eval sVec j) +
    ∑ k : Fin Ua, c.actionOutWeight k * σ (c.actionLayer.eval aVec k) + c.outBias

lemma eval_def (c : MonotoneArchitectureCritic N M Us Ua) (σ : ℝ → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) :
    c.eval σ sVec aVec =
      ∑ j : Fin Us, c.stateOutWeight j * σ (c.stateLayer.eval sVec j) +
        ∑ k : Fin Ua, c.actionOutWeight k * σ (c.actionLayer.eval aVec k) + c.outBias := rfl

@[simp, grind =]
lemma eval_apply (c : MonotoneArchitectureCritic N M Us Ua) (σ : ℝ → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) :
    c.eval σ sVec aVec =
      ∑ j : Fin Us, c.stateOutWeight j * σ (c.stateLayer.eval sVec j) +
        ∑ k : Fin Ua, c.actionOutWeight k * σ (c.actionLayer.eval aVec k) + c.outBias := rfl

/-- Opposite-sign weight condition on the state branch (`\label{eq: network constraint}`): for
every state input coordinate `i` and state hidden unit `j`, the product of input-to-hidden and
hidden-to-output weights is non-positive. -/
@[expose] def SatisfiesWeightConstraint (c : MonotoneArchitectureCritic N M Us Ua) : Prop :=
  ∀ (i : Fin (N * (M + 1))) (j : Fin Us), c.stateLayer.weight j i * c.stateOutWeight j ≤ 0

lemma satisfiesWeightConstraint_def (c : MonotoneArchitectureCritic N M Us Ua) :
    c.SatisfiesWeightConstraint ↔
      ∀ (i : Fin (N * (M + 1))) (j : Fin Us),
        c.stateLayer.weight j i * c.stateOutWeight j ≤ 0 := Iff.rfl

@[simp, grind =]
lemma satisfiesWeightConstraint_iff (c : MonotoneArchitectureCritic N M Us Ua) :
    c.SatisfiesWeightConstraint ↔
      ∀ (i : Fin (N * (M + 1))) (j : Fin Us),
        c.stateLayer.weight j i * c.stateOutWeight j ≤ 0 := Iff.rfl

/-- Projected-gradient sign projection clamping state input weights to `[0, ∞)` and state
output weights to `(-∞, 0]` (`\label{sec: MA-DDPG}`). -/
@[expose] def projectWeights (c : MonotoneArchitectureCritic N M Us Ua) :
    MonotoneArchitectureCritic N M Us Ua where
  stateLayer :=
    { weight := fun j i ↦ max 0 (c.stateLayer.weight j i)
      bias := c.stateLayer.bias }
  actionLayer := c.actionLayer
  stateOutWeight := fun j ↦ min 0 (c.stateOutWeight j)
  actionOutWeight := c.actionOutWeight
  outBias := c.outBias

lemma projectWeights_def (c : MonotoneArchitectureCritic N M Us Ua) :
    c.projectWeights =
      { stateLayer :=
          { weight := fun j i ↦ max 0 (c.stateLayer.weight j i)
            bias := c.stateLayer.bias }
        actionLayer := c.actionLayer
        stateOutWeight := fun j ↦ min 0 (c.stateOutWeight j)
        actionOutWeight := c.actionOutWeight
        outBias := c.outBias } := rfl

@[simp, grind =]
lemma projectWeights_stateLayer_weight (c : MonotoneArchitectureCritic N M Us Ua)
    (j : Fin Us) (i : Fin (N * (M + 1))) :
    c.projectWeights.stateLayer.weight j i = max 0 (c.stateLayer.weight j i) := rfl

@[simp, grind =]
lemma projectWeights_stateLayer_bias (c : MonotoneArchitectureCritic N M Us Ua) (j : Fin Us) :
    c.projectWeights.stateLayer.bias j = c.stateLayer.bias j := rfl

@[simp, grind =]
lemma projectWeights_actionLayer (c : MonotoneArchitectureCritic N M Us Ua) :
    c.projectWeights.actionLayer = c.actionLayer := rfl

@[simp, grind =]
lemma projectWeights_stateOutWeight (c : MonotoneArchitectureCritic N M Us Ua) (j : Fin Us) :
    c.projectWeights.stateOutWeight j = min 0 (c.stateOutWeight j) := rfl

@[simp, grind =]
lemma projectWeights_actionOutWeight (c : MonotoneArchitectureCritic N M Us Ua) (k : Fin Ua) :
    c.projectWeights.actionOutWeight k = c.actionOutWeight k := rfl

@[simp, grind =]
lemma projectWeights_outBias (c : MonotoneArchitectureCritic N M Us Ua) :
    c.projectWeights.outBias = c.outBias := rfl

/-- The sign-projected critic `c.projectWeights` always satisfies the weight constraint
`\label{eq: network constraint}`. -/
theorem projectWeights_satisfiesWeightConstraint (c : MonotoneArchitectureCritic N M Us Ua) :
    c.projectWeights.SatisfiesWeightConstraint := by
  intro i j
  exact mul_nonpos_of_nonneg_of_nonpos (le_max_left 0 _) (min_le_left 0 _)

/-- Main MA-DDPG monotonicity theorem (`\label{sec: MA-DDPG}`, `\label{eq: network constraint}`):
if the activation function `σ` is non-decreasing and `c.SatisfiesWeightConstraint` holds, then
for every fixed action vector `aVec`, `sVec ↦ c.eval σ sVec aVec` is antitone (monotonically
non-increasing) in the state vector `sVec`. -/
theorem maCritic_antitone_state (c : MonotoneArchitectureCritic N M Us Ua)
    {σ : ℝ → ℝ} (hσ : Monotone σ) (hc : c.SatisfiesWeightConstraint)
    (aVec : Fin N → ℝ) :
    Antitone (fun sVec ↦ c.eval σ sVec aVec) := by
  intro sVec sVec' hs
  rw [← sub_nonpos]
  have hdiff : c.eval σ sVec' aVec - c.eval σ sVec aVec =
      ∑ j : Fin Us,
        c.stateOutWeight j * (σ (c.stateLayer.eval sVec' j) - σ (c.stateLayer.eval sVec j)) := by
    simp only [eval_def]
    have hcancel :
        (∑ j : Fin Us, c.stateOutWeight j * σ (c.stateLayer.eval sVec' j) +
          ∑ k : Fin Ua, c.actionOutWeight k * σ (c.actionLayer.eval aVec k) + c.outBias) -
        (∑ j : Fin Us, c.stateOutWeight j * σ (c.stateLayer.eval sVec j) +
          ∑ k : Fin Ua, c.actionOutWeight k * σ (c.actionLayer.eval aVec k) + c.outBias) =
        ∑ j : Fin Us, c.stateOutWeight j * σ (c.stateLayer.eval sVec' j) -
          ∑ j : Fin Us, c.stateOutWeight j * σ (c.stateLayer.eval sVec j) := by ring
    rw [hcancel, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
  rw [hdiff]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  rcases lt_trichotomy (c.stateOutWeight j) 0 with hw | hw | hw
  · have hpre : c.stateLayer.eval sVec j ≤ c.stateLayer.eval sVec' j := by
      simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
        add_le_add_iff_right]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hwi : 0 ≤ c.stateLayer.weight j i := by nlinarith [hc i j]
      exact mul_le_mul_of_nonneg_left (hs i) hwi
    have hact : 0 ≤ σ (c.stateLayer.eval sVec' j) - σ (c.stateLayer.eval sVec j) :=
      sub_nonneg.mpr (hσ hpre)
    exact mul_nonpos_of_nonpos_of_nonneg hw.le hact
  · simp [hw]
  · have hpre : c.stateLayer.eval sVec' j ≤ c.stateLayer.eval sVec j := by
      simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
        add_le_add_iff_right]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hwi : c.stateLayer.weight j i ≤ 0 := by nlinarith [hc i j]
      exact mul_le_mul_of_nonpos_left (hs i) hwi
    have hact : σ (c.stateLayer.eval sVec' j) - σ (c.stateLayer.eval sVec j) ≤ 0 :=
      sub_nonpos.mpr (hσ hpre)
    exact mul_nonpos_of_nonneg_of_nonpos hw.le hact

/-- Strict state antitonicity of `MonotoneArchitectureCritic.eval` (`\label{sec: MA-DDPG}`,
`\label{eq: network constraint}`): when `0 < Us`, every state output weight is strictly negative,
every state input weight is strictly positive, and `σ` is strictly increasing, strictly larger
state vectors (`sVec ≤ sVec' ∧ sVec ≠ sVec'`) yield strictly smaller critic values. -/
theorem maCritic_strictAnti_state (c : MonotoneArchitectureCritic N M Us Ua)
    (hUs : 0 < Us) (hwOut : ∀ j : Fin Us, c.stateOutWeight j < 0)
    (hwIn : ∀ (j : Fin Us) (i : Fin (N * (M + 1))), 0 < c.stateLayer.weight j i)
    {σ : ℝ → ℝ} (hσ : StrictMono σ) (aVec : Fin N → ℝ)
    {sVec sVec' : Fin (N * (M + 1)) → ℝ} (hs : sVec ≤ sVec' ∧ sVec ≠ sVec') :
    c.eval σ sVec' aVec < c.eval σ sVec aVec := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hs.2
  have hi₀_lt : sVec i₀ < sVec' i₀ := lt_of_le_of_ne (hs.1 i₀) hi₀
  have hunit : ∀ j : Fin Us,
      c.stateOutWeight j * σ (c.stateLayer.eval sVec' j) <
        c.stateOutWeight j * σ (c.stateLayer.eval sVec j) := by
    intro j
    have hpre : c.stateLayer.eval sVec j < c.stateLayer.eval sVec' j := by
      simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
        add_lt_add_iff_right]
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · exact mul_le_mul_of_nonneg_left (hs.1 i) (hwIn j i).le
      · exact mul_lt_mul_of_pos_left hi₀_lt (hwIn j i₀)
    exact mul_lt_mul_of_neg_left (hσ hpre) (hwOut j)
  have hne : (Finset.univ : Finset (Fin Us)).Nonempty := ⟨⟨0, hUs⟩, Finset.mem_univ _⟩
  have hsum : ∑ j : Fin Us, c.stateOutWeight j * σ (c.stateLayer.eval sVec' j) <
      ∑ j : Fin Us, c.stateOutWeight j * σ (c.stateLayer.eval sVec j) :=
    Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hunit j
  simp only [eval_def]
  linarith

/-- Antitonicity of `MonotoneArchitectureCritic.eval` on encoded discrete scheduling states
`SchedulingState N M hHat`. -/
theorem maCritic_antitone_schedulingState (c : MonotoneArchitectureCritic N M Us Ua)
    {σ : ℝ → ℝ} (hσ : Monotone σ) (hc : c.SatisfiesWeightConstraint)
    {hHat : ℕ} {s s' : SchedulingState N M hHat} (hs : s.1 ≤ s'.1 ∧ s.2 ≤ s'.2)
    (a : SchedulingAction N M) :
    c.eval σ (encodeState s') (encodeAction a) ≤ c.eval σ (encodeState s) (encodeAction a) :=
  c.maCritic_antitone_state hσ hc (encodeAction a) (encodeState_mono hs)

/-- Under sigmoid activation and non-positive state output weights (`\label{sec: MA-DDPG}`),
whenever the action branch plus output bias is strictly negative, the critic output is strictly
negative for every state vector. -/
theorem maCritic_neg_of_sigmoid (c : MonotoneArchitectureCritic N M Us Ua)
    (hwOut : ∀ j : Fin Us, c.stateOutWeight j ≤ 0) (hbias : c.outBias ≤ 0)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (hact : ∑ k : Fin Ua,
      c.actionOutWeight k * Real.sigmoid (c.actionLayer.eval aVec k) < 0) :
    c.eval Real.sigmoid sVec aVec < 0 := by
  have hstate : ∑ j : Fin Us,
      c.stateOutWeight j * Real.sigmoid (c.stateLayer.eval sVec j) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonpos_of_nonneg (hwOut j) (Real.sigmoid_nonneg _)
  rw [eval_def]
  linarith

/-- Non-positivity of the state hidden-to-output branch under non-positive state output weights
and non-negative activation (`\label{sec: MA-DDPG}`). -/
theorem stateBranch_nonpos (c : MonotoneArchitectureCritic N M Us Ua)
    (hwOut : ∀ j : Fin Us, c.stateOutWeight j ≤ 0)
    {σ : ℝ → ℝ} (hσ : ∀ x, 0 ≤ σ x) (sVec : Fin (N * (M + 1)) → ℝ) :
    ∑ j : Fin Us, c.stateOutWeight j * σ (c.stateLayer.eval sVec j) ≤ 0 :=
  Finset.sum_nonpos fun j _ ↦
    mul_nonpos_of_nonpos_of_nonneg (hwOut j) (hσ (c.stateLayer.eval sVec j))

/-- Under sigmoid activation and non-positive state output weights (`\label{sec: MA-DDPG}`),
whenever the action branch plus output bias is non-positive, the critic output is non-positive
for every state vector. -/
theorem maCritic_nonpos_of_sigmoid (c : MonotoneArchitectureCritic N M Us Ua)
    (hwOut : ∀ j : Fin Us, c.stateOutWeight j ≤ 0)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (hact : (∑ k : Fin Ua,
      c.actionOutWeight k * Real.sigmoid (c.actionLayer.eval aVec k)) + c.outBias ≤ 0) :
    c.eval Real.sigmoid sVec aVec ≤ 0 := by
  have hstate := c.stateBranch_nonpos hwOut Real.sigmoid_nonneg sVec
  rw [eval_def]
  linarith

end MonotoneArchitectureCritic

end ArchitectureMonotonicity

/-! ### 3. Regularization-based monotonicity (MRI-DDPG and MRII-DDPG) -/

section RegularizationMonotonicity

private lemma state_action_dim (N M : ℕ) : N * (M + 1) + N = 2 * N + N * M := by ring

/-- Concatenation of a length-`N * (M + 1)` state vector and a length-`N` action vector into a
joint critic input vector of dimension `2 * N + N * M`. -/
@[expose] def concatStateAction {N M : ℕ} (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) :
    Fin (2 * N + N * M) → ℝ :=
  fun i ↦
    if h : i.1 < N * (M + 1) then
      sVec ⟨i.1, h⟩
    else
      aVec ⟨i.1 - N * (M + 1), by
        have hdim : N * (M + 1) + N = 2 * N + N * M := by ring
        have hi : i.1 < 2 * N + N * M := i.2
        omega⟩

lemma concatStateAction_def {N M : ℕ} (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) :
    concatStateAction sVec aVec = fun (i : Fin (2 * N + N * M)) ↦
      if h : i.1 < N * (M + 1) then
        sVec ⟨i.1, h⟩
      else
        aVec ⟨i.1 - N * (M + 1), by
          have : N * (M + 1) + N = 2 * N + N * M := by ring
          have _ := i.2; omega⟩ := rfl

@[simp, grind =]
lemma concatStateAction_left {N M : ℕ} (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (i : Fin (N * (M + 1))) :
    concatStateAction sVec aVec ⟨i.1, by nlinarith [i.2]⟩ = sVec i := by
  simp [concatStateAction_def, i.2]

@[simp, grind =]
lemma concatStateAction_right {N M : ℕ} (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (n : Fin N) :
    concatStateAction sVec aVec ⟨N * (M + 1) + n.1, by nlinarith [n.2]⟩ = aVec n := by
  have hnot : ¬ N * (M + 1) + n.1 < N * (M + 1) := by omega
  simp [concatStateAction_def, hnot]

/-- Multi-layer fully connected critic neural network with input dimension `2 * N + N * M` and
scalar output dimension `1`. -/
@[ext]
structure DeepCriticNetwork (N M : ℕ) where
  /-- Underlying feedforward artificial neural network. -/
  net : NeuralNetwork.ANN
  /-- Input dimension equals concatenated state-action dimension `2 * N + N * M`. -/
  inDim_eq : net.inDim = 2 * N + N * M
  /-- Output dimension equals `1`. -/
  outDim_eq : net.outDim = 1

namespace DeepCriticNetwork

variable {N M : ℕ}

/-- Scalar critic Q-value realized by `critic` with activation `σ` on `(sVec, aVec)`. -/
@[expose] def eval (critic : DeepCriticNetwork N M) (σ : ℝ → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) : ℝ :=
  critic.net.realizeAt σ critic.inDim_eq critic.outDim_eq (concatStateAction sVec aVec) 0

lemma eval_def (critic : DeepCriticNetwork N M) (σ : ℝ → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) :
    critic.eval σ sVec aVec =
      critic.net.realizeAt σ critic.inDim_eq critic.outDim_eq
        (concatStateAction sVec aVec) 0 := rfl

@[simp, grind =]
lemma eval_apply (critic : DeepCriticNetwork N M) (σ : ℝ → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) :
    critic.eval σ sVec aVec =
      critic.net.realizeAt σ critic.inDim_eq critic.outDim_eq
        (concatStateAction sVec aVec) 0 := rfl

/-- Continuity of `DeepCriticNetwork.eval` for any continuous activation function `σ`. -/
theorem continuous_eval (critic : DeepCriticNetwork N M) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (fun p : (Fin (N * (M + 1)) → ℝ) × (Fin N → ℝ) ↦ critic.eval σ p.1 p.2) := by
  have _ := state_action_dim N M
  have hcat : Continuous (fun p : (Fin (N * (M + 1)) → ℝ) × (Fin N → ℝ) ↦
      concatStateAction p.1 p.2) := by
    refine continuous_pi fun i ↦ ?_
    simp only [concatStateAction_def]
    split_ifs with hi
    · exact (continuous_apply (⟨i.1, hi⟩ : Fin (N * (M + 1)))).comp continuous_fst
    · exact (continuous_apply (⟨i.1 - N * (M + 1), by omega⟩ : Fin N)).comp continuous_snd
  exact (continuous_apply (0 : Fin 1)).comp
    ((critic.net.continuous_realizeAt hσ critic.inDim_eq critic.outDim_eq).comp hcat)

private lemma differentiable_affineLayer_eval {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    Differentiable ℝ L.eval := by
  refine differentiable_pi.mpr fun i ↦ ?_
  change Differentiable ℝ fun x : Fin m → ℝ ↦ (∑ j : Fin m, L.weight i j * x j) + L.bias i
  fun_prop

private lemma differentiable_realize {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) :
    Differentiable ℝ (c.realize σ) := by
  induction c with
  | single L => exact differentiable_affineLayer_eval L
  | @cons _ k _ head tail ih =>
    have hact : Differentiable ℝ (NeuralNetwork.multidimAct σ (d := k)) :=
      differentiable_pi.mpr fun i ↦ hσ.comp (differentiable_apply i)
    exact ih.comp (hact.comp (differentiable_affineLayer_eval head))

/-- Differentiability of `DeepCriticNetwork.eval` for any differentiable activation function `σ`.
-/
theorem differentiable_eval (critic : DeepCriticNetwork N M) {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) :
    Differentiable ℝ (fun p : (Fin (N * (M + 1)) → ℝ) × (Fin N → ℝ) ↦
      critic.eval σ p.1 p.2) := by
  have _ := state_action_dim N M
  have hfst : Differentiable ℝ (fun p : (Fin (N * (M + 1)) → ℝ) × (Fin N → ℝ) ↦ p.1) :=
    differentiable_fst
  have hsnd : Differentiable ℝ (fun p : (Fin (N * (M + 1)) → ℝ) × (Fin N → ℝ) ↦ p.2) :=
    differentiable_snd
  have hcat : Differentiable ℝ (fun p : (Fin (N * (M + 1)) → ℝ) × (Fin N → ℝ) ↦
      concatStateAction p.1 p.2) := by
    refine differentiable_pi.mpr fun i ↦ ?_
    simp only [concatStateAction_def]
    split_ifs with hi
    · exact (differentiable_apply (⟨i.1, hi⟩ : Fin (N * (M + 1)))).comp hfst
    · exact (differentiable_apply (⟨i.1 - N * (M + 1), by omega⟩ : Fin N)).comp hsnd
  have hcast : Differentiable ℝ (NeuralNetwork.castVec critic.inDim_eq) :=
    differentiable_pi.mpr fun i ↦ differentiable_apply (i.cast critic.inDim_eq)
  have hnet : Differentiable ℝ (critic.net.realize σ) :=
    differentiable_realize critic.net.chain hσ
  simp only [eval_def, NeuralNetwork.ANN.realizeAt_apply]
  exact (differentiable_apply ((0 : Fin 1).cast critic.outDim_eq.symm)).comp
    (hnet.comp (hcast.comp hcat))

/-- Differentiability of `DeepCriticNetwork.eval` under sigmoid activation. -/
theorem differentiable_eval_sigmoid (critic : DeepCriticNetwork N M) :
    Differentiable ℝ (fun p : (Fin (N * (M + 1)) → ℝ) × (Fin N → ℝ) ↦
      critic.eval Real.sigmoid p.1 p.2) :=
  critic.differentiable_eval differentiable_sigmoid

end DeepCriticNetwork

namespace MonotoneArchitectureCritic

variable {N M Us Ua : ℕ}

/-- Embedding of a separated-branch `MonotoneArchitectureCritic N M Us Ua` as a 2-layer
`DeepCriticNetwork N M` with input dimension `2 * N + N * M`, hidden dimension `Us + Ua`,
output dimension `1`, and zero cross-branch weights (`\label{sec: MA-DDPG}`). -/
@[expose] def toDeepCriticNetwork (c : MonotoneArchitectureCritic N M Us Ua) :
    DeepCriticNetwork N M :=
  let hdim : N * (M + 1) + N = 2 * N + N * M := by ring
  let hiddenLayer : NeuralNetwork.AffineLayer (2 * N + N * M) (Us + Ua) :=
    { weight := Fin.addCases (motive := fun _ ↦ Fin (2 * N + N * M) → ℝ)
        (fun j i ↦ Fin.addCases (motive := fun _ ↦ ℝ)
          (fun i_s ↦ c.stateLayer.weight j i_s) (fun _ ↦ 0) (i.cast hdim.symm))
        (fun k i ↦ Fin.addCases (motive := fun _ ↦ ℝ)
          (fun _ ↦ 0) (fun i_a ↦ c.actionLayer.weight k i_a) (i.cast hdim.symm))
      bias := Fin.addCases (motive := fun _ ↦ ℝ) c.stateLayer.bias c.actionLayer.bias }
  let outLayer : NeuralNetwork.AffineLayer (Us + Ua) 1 :=
    { weight := fun _ ↦ Fin.addCases (motive := fun _ ↦ ℝ) c.stateOutWeight c.actionOutWeight
      bias := fun _ ↦ c.outBias }
  { net := ⟨2 * N + N * M, 1,
      NeuralNetwork.ANNChain.cons hiddenLayer (NeuralNetwork.ANNChain.single outLayer)⟩
    inDim_eq := rfl
    outDim_eq := rfl }

/-- Evaluating `c.toDeepCriticNetwork` on `(sVec, aVec)` with activation `σ` agrees identically
with `c.eval σ sVec aVec`. -/
theorem toDeepCriticNetwork_eval (c : MonotoneArchitectureCritic N M Us Ua) (σ : ℝ → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) :
    c.toDeepCriticNetwork.eval σ sVec aVec = c.eval σ sVec aVec := by
  have hdim := state_action_dim N M
  let x : Fin (2 * N + N * M) → ℝ := concatStateAction sVec aVec
  have hcastL : ∀ i_s : Fin (N * (M + 1)),
      x ((Fin.castAdd N i_s).cast hdim) = sVec i_s := fun i_s ↦
    concatStateAction_left sVec aVec i_s
  have hcastR : ∀ i_a : Fin N,
      x ((Fin.natAdd (N * (M + 1)) i_a).cast hdim) = aVec i_a := fun i_a ↦
    concatStateAction_right sVec aVec i_a
  rw [DeepCriticNetwork.eval_def]
  dsimp only [toDeepCriticNetwork]
  rw [NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_mk,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply]
  simp only [Matrix.mulVec, dotProduct, NeuralNetwork.multidimAct_apply, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right]
  have hstate : ∀ j : Fin Us,
      ((∑ i : Fin (2 * N + N * M),
        Fin.addCases (motive := fun _ ↦ ℝ) (fun i_s ↦ c.stateLayer.weight j i_s) (fun _ ↦ 0)
          (i.cast hdim.symm) * x i) + c.stateLayer.bias j) = c.stateLayer.eval sVec j := by
    intro j
    rw [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
      ← Fintype.sum_equiv (Fin.castOrderIso hdim).toEquiv _ _ (fun _ ↦ rfl), Fin.sum_univ_add]
    simp [Fin.cast_cast, Fin.addCases_left, Fin.addCases_right, hcastL]
  have hact : ∀ k : Fin Ua,
      ((∑ i : Fin (2 * N + N * M),
        Fin.addCases (motive := fun _ ↦ ℝ) (fun _ ↦ 0) (fun i_a ↦ c.actionLayer.weight k i_a)
          (i.cast hdim.symm) * x i) + c.actionLayer.bias k) = c.actionLayer.eval aVec k := by
    intro k
    rw [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
      ← Fintype.sum_equiv (Fin.castOrderIso hdim).toEquiv _ _ (fun _ ↦ rfl), Fin.sum_univ_add]
    simp [Fin.cast_cast, Fin.addCases_left, Fin.addCases_right, hcastR]
  simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    Fin.addCases_left, Fin.addCases_right]
  have hsumS : (∑ j : Fin Us, c.stateOutWeight j *
      σ ((∑ i : Fin (2 * N + N * M),
        Fin.addCases (motive := fun _ ↦ ℝ) (fun i_s ↦ c.stateLayer.weight j i_s) (fun _ ↦ 0)
          (i.cast hdim.symm) * x i) + c.stateLayer.bias j)) =
      ∑ j : Fin Us, c.stateOutWeight j * σ (c.stateLayer.eval sVec j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hstate j]
  have hsumA : (∑ k : Fin Ua, c.actionOutWeight k *
      σ ((∑ i : Fin (2 * N + N * M),
        Fin.addCases (motive := fun _ ↦ ℝ) (fun _ ↦ 0) (fun i_a ↦ c.actionLayer.weight k i_a)
          (i.cast hdim.symm) * x i) + c.actionLayer.bias k)) =
      ∑ k : Fin Ua, c.actionOutWeight k * σ (c.actionLayer.eval aVec k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hact k]
  change (∑ j : Fin Us, c.stateOutWeight j *
      σ ((∑ i : Fin (2 * N + N * M),
        Fin.addCases (motive := fun _ ↦ ℝ) (fun i_s ↦ c.stateLayer.weight j i_s) (fun _ ↦ 0)
          (i.cast hdim.symm) * x i) + c.stateLayer.bias j)) +
      (∑ k : Fin Ua, c.actionOutWeight k *
      σ ((∑ i : Fin (2 * N + N * M),
        Fin.addCases (motive := fun _ ↦ ℝ) (fun _ ↦ 0) (fun i_a ↦ c.actionLayer.weight k i_a)
          (i.cast hdim.symm) * x i) + c.actionLayer.bias k)) + c.outBias = c.eval σ sVec aVec
  rw [hsumS, hsumA, eval_def]

end MonotoneArchitectureCritic

/-- Partial derivative `∇_{s_j} Q(s, a)` of a critic function `Q` along the `j`-th state
coordinate (`\label{eq: derivation}`). -/
@[expose] noncomputable def partialDerivCoord {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (j : Fin (N * (M + 1))) : ℝ :=
  fderiv ℝ (fun x ↦ Q x aVec) sVec (Pi.single j 1)

lemma partialDerivCoord_def {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (j : Fin (N * (M + 1))) :
    partialDerivCoord Q sVec aVec j = fderiv ℝ (fun x ↦ Q x aVec) sVec (Pi.single j 1) := rfl

@[simp, grind =]
lemma partialDerivCoord_apply {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (j : Fin (N * (M + 1))) :
    partialDerivCoord Q sVec aVec j = fderiv ℝ (fun x ↦ Q x aVec) sVec (Pi.single j 1) := rfl

/-- Type I positive derivative penalty `max(0, ∇_{s_j} Q(s, a))` (`\label{eq: derivation}`). -/
@[expose] noncomputable def typeIPenalty {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (j : Fin (N * (M + 1))) : ℝ :=
  max 0 (partialDerivCoord Q sVec aVec j)

lemma typeIPenalty_def {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (j : Fin (N * (M + 1))) :
    typeIPenalty Q sVec aVec j = max 0 (partialDerivCoord Q sVec aVec j) := rfl

@[simp, grind =]
lemma typeIPenalty_apply {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (j : Fin (N * (M + 1))) :
    typeIPenalty Q sVec aVec j = max 0 (partialDerivCoord Q sVec aVec j) := rfl

lemma typeIPenalty_nonneg {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (j : Fin (N * (M + 1))) :
    0 ≤ typeIPenalty Q sVec aVec j :=
  le_max_left 0 _

theorem typeIPenalty_eq_zero_iff {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (j : Fin (N * (M + 1))) :
    typeIPenalty Q sVec aVec j = 0 ↔ partialDerivCoord Q sVec aVec j ≤ 0 :=
  max_eq_left_iff

/-- If `x ↦ Q x aVec` is differentiable everywhere and has non-positive partial derivative
along coordinate `j` at every state `x`, then `t ↦ Q (Function.update sVec j t) aVec` is
antitone on `ℝ`. -/
theorem antitone_coord_of_partialDerivCoord_nonpos {N M : ℕ}
    {Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ}
    {aVec : Fin N → ℝ} {j : Fin (N * (M + 1))}
    (hdiff : Differentiable ℝ (fun x ↦ Q x aVec))
    (hderiv : ∀ x : Fin (N * (M + 1)) → ℝ, partialDerivCoord Q x aVec j ≤ 0)
    (sVec : Fin (N * (M + 1)) → ℝ) :
    Antitone (fun t : ℝ ↦ Q (Function.update sVec j t) aVec) := by
  have hupd : ∀ t : ℝ, Function.update sVec j t =
      Function.update sVec j 0 + t • Pi.single j 1 := by
    intro t; ext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  have hline : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ Function.update sVec j r) (Pi.single j 1) t := by
    intro t
    have h1 : HasDerivAt (fun r : ℝ ↦ Function.update sVec j 0 + r • Pi.single j 1)
        ((1 : ℝ) • Pi.single j 1) t :=
      ((hasDerivAt_id t).smul_const (Pi.single j 1)).const_add _
    rw [one_smul] at h1
    simpa only [← hupd] using h1
  have hg : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ Q (Function.update sVec j r) aVec)
      (partialDerivCoord Q (Function.update sVec j t) aVec j) t := fun t ↦
    (hdiff (Function.update sVec j t)).hasFDerivAt.comp_hasDerivAt t (hline t)
  exact antitone_of_hasDerivAt_nonpos hg fun t ↦ hderiv (Function.update sVec j t)

namespace DeepCriticNetwork

/-- If `critic.eval σ` has vanishing Type I derivative penalty along state coordinate `j`
everywhere for a differentiable activation `σ`, then
`t ↦ critic.eval σ (Function.update sVec j t) aVec` is antitone on `ℝ` (`\label{eq: derivation}`).
-/
theorem antitone_coord_of_typeIPenalty_eq_zero {N M : ℕ} (critic : DeepCriticNetwork N M)
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {aVec : Fin N → ℝ} {j : Fin (N * (M + 1))}
    (hpen : ∀ x, typeIPenalty (critic.eval σ) x aVec j = 0)
    (sVec : Fin (N * (M + 1)) → ℝ) :
    Antitone (fun t : ℝ ↦ critic.eval σ (Function.update sVec j t) aVec) := by
  have hdiff : Differentiable ℝ (fun x : Fin (N * (M + 1)) → ℝ ↦ critic.eval σ x aVec) :=
    (critic.differentiable_eval hσ).comp (differentiable_id.prodMk (differentiable_const aVec))
  have hderiv : ∀ x : Fin (N * (M + 1)) → ℝ,
      partialDerivCoord (critic.eval σ) x aVec j ≤ 0 :=
    fun x ↦ (typeIPenalty_eq_zero_iff (critic.eval σ) x aVec j).mp (hpen x)
  exact antitone_coord_of_partialDerivCoord_nonpos hdiff hderiv sVec

/-- Exact backpropagation identity for the Type I partial derivative `\label{eq: derivation}`:
for any feedforward critic network `c : NeuralNetwork.ANNChain (2 * N + N * M) 1` and
differentiable activation `σ : ℝ → ℝ`, the state partial derivative `partialDerivCoord` along
coordinate `j` equals the level-`0` reverse-mode adjoint sensitivity `c.adjointAt` initialized
with output sensitivity `1`. -/
theorem partialDerivCoord_eq_adjointAt {N M : ℕ}
    (c : NeuralNetwork.ANNChain (2 * N + N * M) 1) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) (j : Fin (N * (M + 1))) :
    let critic : DeepCriticNetwork N M := ⟨⟨2 * N + N * M, 1, c⟩, rfl, rfl⟩
    partialDerivCoord (critic.eval σ) sVec aVec j =
      c.adjointAt (c.hiddenAct σ) (fun _ ↦ 1) (concatStateAction sVec aVec) 0
        ⟨j.1, by nlinarith [c.dimAt_zero, j.2]⟩ := by
  let critic : DeepCriticNetwork N M := ⟨⟨2 * N + N * M, 1, c⟩, rfl, rfl⟩
  let j' : Fin (2 * N + N * M) := ⟨j.1, by nlinarith [j.2]⟩
  let j0 : Fin (c.dimAt 0) := j'
  let x0 : Fin (c.dimAt 0) → ℝ := concatStateAction sVec aVec
  let Φ : (Fin 1 → ℝ) → ℝ := fun u ↦ u 0
  have hΦ : HasFDerivAt Φ (NeuralNetwork.dotCLM (fun _ : Fin 1 ↦ (1 : ℝ)))
      (c.realizeLayerwise (c.hiddenAct σ) x0) := by
    have hΦ_eq : Φ = ⇑(NeuralNetwork.dotCLM (fun _ : Fin 1 ↦ (1 : ℝ))) :=
      funext fun u ↦ by simp [Φ, NeuralNetwork.dotCLM_apply, dotProduct]
    rw [hΦ_eq]; exact (NeuralNetwork.dotCLM _).hasFDerivAt
  have hσ' : ∀ l < c.length, ∀ i : Fin (c.dimAt (l + 1)),
      DifferentiableAt ℝ (c.hiddenAct σ l) (c.preActAt (c.hiddenAct σ) x0 l i) := by
    intro l _ _
    rw [NeuralNetwork.ANNChain.hiddenAct_def]
    split_ifs
    · exact hσ _
    · exact differentiableAt_id
  have hcat : ∀ t : ℝ, concatStateAction (sVec + t • Pi.single j 1) aVec =
      concatStateAction sVec aVec + t • Pi.single j' (1 : ℝ) := by
    intro t; ext i
    simp only [concatStateAction_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with hi
    · by_cases hij' : i = j'
      · subst hij'
        have hsub : (⟨j'.1, hi⟩ : Fin (N * (M + 1))) = j := Fin.ext rfl
        simp [hsub]
      · have hsub : (⟨i.1, hi⟩ : Fin (N * (M + 1))) ≠ j :=
          fun h ↦ hij' (Fin.ext (congrArg (Fin.val (n := N * (M + 1))) h))
        simp [hij', hsub]
    · have hij' : i ≠ j' := fun h ↦ hi (h ▸ j.2)
      simp [hij']
  have hval : ∀ t : ℝ, critic.eval σ (sVec + t • Pi.single j 1) aVec =
      c.tailLossFrom (c.hiddenAct σ) Φ 0 (c.postActAt (c.hiddenAct σ) x0 0 +
        t • Pi.single j0 1) := by
    intro t
    have hcat0 : concatStateAction (sVec + t • Pi.single j 1) aVec =
        x0 + t • Pi.single j0 (1 : ℝ) := hcat t
    rw [DeepCriticNetwork.eval_def, NeuralNetwork.ANN.realizeAt_rfl,
      NeuralNetwork.ANN.realize_mk, ← NeuralNetwork.ANNChain.realizeLayerwise_hiddenAct, hcat0]
    exact (congrArg Φ (c.tailRealizeFrom_zero (c.hiddenAct σ)
      (x0 + t • Pi.single j0 (1 : ℝ)))).symm
  have hdiff : Differentiable ℝ (fun x : Fin (N * (M + 1)) → ℝ ↦ critic.eval σ x aVec) :=
    (critic.differentiable_eval hσ).comp (differentiable_id.prodMk (differentiable_const aVec))
  have hline : HasDerivAt (fun t : ℝ ↦ sVec + t • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add sVec
  have hderiv : HasDerivAt (fun t : ℝ ↦ critic.eval σ (sVec + t • Pi.single j 1) aVec)
      (partialDerivCoord (critic.eval σ) sVec aVec j) 0 := by
    have h1 : HasFDerivAt (fun x : Fin (N * (M + 1)) → ℝ ↦ critic.eval σ x aVec)
        (fderiv ℝ (fun x ↦ critic.eval σ x aVec) sVec) (sVec + (0 : ℝ) • Pi.single j 1) := by
      simpa using (hdiff sVec).hasFDerivAt
    exact h1.comp_hasDerivAt 0 hline
  dsimp only
  rw [← hderiv.deriv]
  simp_rw [hval]
  exact c.partialDeriv_tailLossFrom_eq_adjointAt (c.hiddenAct σ) Φ (fun _ ↦ 1)
    x0 hΦ hσ' (Nat.zero_le _) j0

/-- Specialization of `DeepCriticNetwork.partialDerivCoord_eq_adjointAt` to `Real.sigmoid`. -/
theorem partialDerivCoord_sigmoid_eq_adjointAt {N M : ℕ}
    (c : NeuralNetwork.ANNChain (2 * N + N * M) 1)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) (j : Fin (N * (M + 1))) :
    let critic : DeepCriticNetwork N M := ⟨⟨2 * N + N * M, 1, c⟩, rfl, rfl⟩
    partialDerivCoord (critic.eval Real.sigmoid) sVec aVec j =
      c.adjointAt (c.hiddenAct Real.sigmoid) (fun _ ↦ 1) (concatStateAction sVec aVec) 0
        ⟨j.1, by nlinarith [c.dimAt_zero, j.2]⟩ :=
  partialDerivCoord_eq_adjointAt c differentiable_sigmoid sVec aVec j

end DeepCriticNetwork

/-- One-step state increment `Q(s + e_j, a) - Q(s, a)` along coordinate `j`
(`\label{eq: MD error}`). -/
@[expose] def stateIncrement {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (j : Fin (N * (M + 1))) : ℝ :=
  Q (sVec + Pi.single j 1) aVec - Q sVec aVec

lemma stateIncrement_def {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (j : Fin (N * (M + 1))) :
    stateIncrement Q sVec aVec j = Q (sVec + Pi.single j 1) aVec - Q sVec aVec := rfl

@[simp, grind =]
lemma stateIncrement_apply {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (j : Fin (N * (M + 1))) :
    stateIncrement Q sVec aVec j = Q (sVec + Pi.single j 1) aVec - Q sVec aVec := rfl

/-- Type II positive increment penalty `max(0, Q(s + e_j, a) - Q(s, a))`
(`\label{eq: MD error}`). -/
@[expose] def typeIIPenalty {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (j : Fin (N * (M + 1))) : ℝ :=
  max 0 (stateIncrement Q sVec aVec j)

lemma typeIIPenalty_def {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (j : Fin (N * (M + 1))) :
    typeIIPenalty Q sVec aVec j = max 0 (stateIncrement Q sVec aVec j) := rfl

@[simp, grind =]
lemma typeIIPenalty_apply {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (j : Fin (N * (M + 1))) :
    typeIIPenalty Q sVec aVec j = max 0 (stateIncrement Q sVec aVec j) := rfl

lemma typeIIPenalty_nonneg {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (j : Fin (N * (M + 1))) :
    0 ≤ typeIIPenalty Q sVec aVec j :=
  le_max_left 0 _

theorem typeIIPenalty_eq_zero_iff {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ)
    (j : Fin (N * (M + 1))) :
    typeIIPenalty Q sVec aVec j = 0 ↔ stateIncrement Q sVec aVec j ≤ 0 :=
  max_eq_left_iff

/-- If every unit increment along coordinate `j` is non-positive, then `Q` is antitone along
non-negative integer steps `k ↦ sVec + k • Pi.single j 1`. -/
theorem antitone_nat_step_of_stateIncrement_nonpos {N M : ℕ}
    {Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ}
    {aVec : Fin N → ℝ} {j : Fin (N * (M + 1))}
    (hinc : ∀ x : Fin (N * (M + 1)) → ℝ, stateIncrement Q x aVec j ≤ 0)
    (sVec : Fin (N * (M + 1)) → ℝ) :
    Antitone (fun k : ℕ ↦ Q (sVec + (k : ℝ) • Pi.single j 1) aVec) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hstep : sVec + ((k + 1 : ℕ) : ℝ) • Pi.single j 1 =
      (sVec + (k : ℝ) • Pi.single j 1) + Pi.single j 1 := by
    push_cast
    rw [add_smul, one_smul, add_assoc]
  rw [hstep, ← sub_nonpos]
  exact hinc (sVec + (k : ℝ) • Pi.single j 1)

/-- Effective state coordinate index set `\mathcal{J}_i` for action `a` (`\label{eq: J set}`),
containing all `N` AoI coordinates together with the channel coordinates `(n, m)` actively
utilized by `a` (`a n = m.succ`). -/
@[expose] def effectiveIndexSet {N M : ℕ} (a : SchedulingAction N M) :
    Finset (Fin (N * (M + 1))) :=
  (Finset.univ.filter fun i : Fin (N * (M + 1)) ↦ i.1 < N) ∪
    ((Finset.univ.filter fun p : Fin N × Fin M ↦ a p.1 = p.2.succ).image
      fun p ↦ channelCoordIndex p.1 p.2)

lemma effectiveIndexSet_def {N M : ℕ} (a : SchedulingAction N M) :
    effectiveIndexSet a =
      (Finset.univ.filter fun i : Fin (N * (M + 1)) ↦ i.1 < N) ∪
        ((Finset.univ.filter fun p : Fin N × Fin M ↦ a p.1 = p.2.succ).image
          fun p ↦ channelCoordIndex p.1 p.2) := rfl

/-- Every AoI coordinate (`i.1 < N`) belongs to `effectiveIndexSet a`. -/
theorem mem_effectiveIndexSet_aoi {N M : ℕ} (a : SchedulingAction N M)
    {i : Fin (N * (M + 1))} (hi : i.1 < N) :
    i ∈ effectiveIndexSet a := by
  rw [effectiveIndexSet_def]
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- A channel coordinate `channelCoordIndex n m` belongs to `effectiveIndexSet a` if and only if
device `n` is scheduled on channel `m` (`a n = m.succ`). -/
@[simp, grind =]
theorem mem_effectiveIndexSet_channel_iff {N M : ℕ} (a : SchedulingAction N M)
    (n : Fin N) (m : Fin M) :
    channelCoordIndex n m ∈ effectiveIndexSet a ↔ a n = m.succ := by
  rw [effectiveIndexSet_def, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  have hnot : ¬ (channelCoordIndex n m).1 < N := by
    simp
  simp only [Finset.mem_univ, true_and, hnot, false_or, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, hpeq⟩
    have hp' : p = (n, m) := channelCoordIndex_injective hpeq
    subst hp'
    exact hp
  · intro ha
    exact ⟨(n, m), ha, rfl⟩

/-- The effective coordinate index set `effectiveIndexSet a` has cardinality `N + M`
(`\label{eq: J set}`). -/
theorem card_effectiveIndexSet {N M : ℕ} (a : SchedulingAction N M) :
    (effectiveIndexSet a).card = N + M := by
  classical
  let aoiSet : Finset (Fin (N * (M + 1))) :=
    Finset.univ.filter fun i : Fin (N * (M + 1)) ↦ i.1 < N
  let actSet : Finset (Fin (N * (M + 1))) :=
    (Finset.univ.filter fun p : Fin N × Fin M ↦ a p.1 = p.2.succ).image
      fun p ↦ channelCoordIndex p.1 p.2
  have hdisj : Disjoint aoiSet actSet := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have hi_lt : i.1 < N := (Finset.mem_filter.mp hiA).2
    rcases Finset.mem_image.mp hiB with ⟨p, _, rfl⟩
    have hi_ge : N ≤ (channelCoordIndex p.1 p.2).1 := le_val_channelCoordIndex p.1 p.2
    omega
  have haoi_eq : aoiSet = (Finset.univ : Finset (Fin N)).image (aoiCoordIndex (M := M)) := by
    ext i
    simp only [aoiSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
    · rintro ⟨n, rfl⟩
      exact n.2
  have haoi_inj : Function.Injective (aoiCoordIndex (M := M) (N := N)) :=
    fun n₁ n₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  have haoi_card : aoiSet.card = N := by
    rw [haoi_eq, Finset.card_image_of_injective Finset.univ haoi_inj, Finset.card_fin]
  have hact_filt : (Finset.univ.filter fun p : Fin N × Fin M ↦ a p.1 = p.2.succ) =
      (Finset.univ : Finset (Fin M)).image (fun m : Fin M ↦ (a.assignedDevice m, m)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hp
      exact ⟨p.2, Prod.ext ((a.assignedDevice_eq_iff p.2 p.1).mpr hp) rfl⟩
    · rintro ⟨m, rfl⟩
      exact a.apply_assignedDevice m
  have hf_inj : Function.Injective (fun m : Fin M ↦ (a.assignedDevice m, m)) :=
    fun m₁ m₂ h ↦ (Prod.ext_iff.mp h).2
  have hact_card : actSet.card = M := by
    dsimp [actSet]
    rw [Finset.card_image_of_injective _ channelCoordIndex_injective,
      hact_filt, Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_fin]
  rw [effectiveIndexSet_def]
  change (aoiSet ∪ actSet).card = N + M
  rw [Finset.card_union_of_disjoint hdisj, haoi_card, hact_card]

private lemma antitone_updateAoI_of_typeIIPenalty_eq_zero {N M hHat : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (a : SchedulingAction N M)
    (hpen : ∀ (s : SchedulingState N M hHat) (j : Fin (N * (M + 1))),
      j ∈ effectiveIndexSet a → typeIIPenalty Q (encodeState s) (encodeAction a) j = 0)
    (τ : AoIState N) (H : ChannelState N M hHat) (n : Fin N)
    {τn' : ℕ+} (hτ : τ n ≤ τn') :
    Q (encodeState (updateAoI τ n τn', H)) (encodeAction a) ≤
      Q (encodeState (τ, H)) (encodeAction a) := by
  let τStep : ℕ → AoIState N :=
    fun k ↦ updateAoI τ n ⟨(τ n : ℕ) + k, Nat.add_pos_left (τ n).2 k⟩
  have hstep : ∀ k : ℕ,
      Q (encodeState (τStep (k + 1), H)) (encodeAction a) ≤
        Q (encodeState (τStep k, H)) (encodeAction a) := by
    intro k
    let τk : ℕ+ := ⟨(τ n : ℕ) + k, Nat.add_pos_left (τ n).2 k⟩
    have hτk_eq : τStep k = updateAoI τ n τk := rfl
    have hτk1_eq : τStep (k + 1) = updateAoI (τStep k) n (τStep k n + 1) := by
      rw [hτk_eq, updateAoI_self, updateAoI_updateAoI_self]
      congr 1
    rw [hτk1_eq, encodeState_updateAoI_succ (τStep k) H n, ← sub_nonpos]
    have hmem : aoiCoordIndex (M := M) n ∈ effectiveIndexSet a :=
      mem_effectiveIndexSet_aoi a n.2
    exact (typeIIPenalty_eq_zero_iff Q (encodeState (τStep k, H)) (encodeAction a)
      (aoiCoordIndex n)).mp (hpen (τStep k, H) (aoiCoordIndex n) hmem)
  have hanti : Antitone (fun k : ℕ ↦ Q (encodeState (τStep k, H)) (encodeAction a)) :=
    antitone_nat_of_succ_le hstep
  have h0 : τStep 0 = τ := by
    have hval : (⟨(τ n : ℕ) + 0, Nat.add_pos_left (τ n).2 0⟩ : ℕ+) = τ n :=
      Subtype.ext (Nat.add_zero _)
    change updateAoI τ n ⟨(τ n : ℕ) + 0, Nat.add_pos_left (τ n).2 0⟩ = τ
    rw [hval, updateAoI_same]
  have hd : τStep ((τn' : ℕ) - (τ n : ℕ)) = updateAoI τ n τn' := by
    dsimp [τStep]
    rw [show (⟨(τ n : ℕ) + ((τn' : ℕ) - (τ n : ℕ)),
        Nat.add_pos_left (τ n).2 ((τn' : ℕ) - (τ n : ℕ))⟩ : ℕ+) = τn' from
      Subtype.ext (Nat.add_sub_of_le hτ)]
  simpa only [h0, hd] using hanti (Nat.zero_le ((τn' : ℕ) - (τ n : ℕ)))

private lemma antitone_fin_blend {n : ℕ} {α : Type*} (R : (Fin n → α) → ℝ)
    (f g : Fin n → α)
    (hstep : ∀ (h : Fin n → α) (k : Fin n), h k = f k →
      R (Function.update h k (g k)) ≤ R h) :
    R g ≤ R f := by
  let blend : ℕ → Fin n → α := fun k i ↦ if i.1 < k then g i else f i
  have hind : ∀ k ≤ n, R (blend k) ≤ R f := by
    intro k hk
    induction k with
    | zero => rw [show blend 0 = f from funext fun i ↦ by simp [blend]]
    | succ k ih =>
      let idx : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      have hupd : blend (k + 1) = Function.update (blend k) idx (g idx) := by
        ext i
        by_cases hi : i = idx
        · rcases hi with rfl; simp [blend, idx]
        · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
          simp only [Function.update_of_ne hi, blend]
          split_ifs <;> first | rfl | omega
      rw [hupd]
      exact (hstep (blend k) idx (by simp [blend, idx])).trans (ih (Nat.le_of_succ_le hk))
  rw [← show blend n = g from funext fun i ↦ by simp [blend, i.2]]
  exact hind n le_rfl

private lemma antitone_aoi_of_typeIIPenalty_eq_zero {N M hHat : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (a : SchedulingAction N M)
    (hpen : ∀ (s : SchedulingState N M hHat) (j : Fin (N * (M + 1))),
      j ∈ effectiveIndexSet a → typeIIPenalty Q (encodeState s) (encodeAction a) j = 0)
    {τ₁ τ₂ : AoIState N} (H : ChannelState N M hHat) (hτ : τ₁ ≤ τ₂) :
    Q (encodeState (τ₂, H)) (encodeAction a) ≤
      Q (encodeState (τ₁, H)) (encodeAction a) :=
  antitone_fin_blend (fun τ ↦ Q (encodeState (τ, H)) (encodeAction a)) τ₁ τ₂ fun τ k hk ↦
    antitone_updateAoI_of_typeIIPenalty_eq_zero Q a hpen τ H k (hk.symm ▸ hτ k)

private lemma antitone_updateChannel_of_typeIIPenalty_eq_zero {N M hHat : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (a : SchedulingAction N M)
    (hpen : ∀ (s : SchedulingState N M hHat) (j : Fin (N * (M + 1))),
      j ∈ effectiveIndexSet a → typeIIPenalty Q (encodeState s) (encodeAction a) j = 0)
    (hinact : ∀ (s : SchedulingState N M hHat) (n : Fin N) (m : Fin M) (h' : Fin hHat),
      a n ≠ m.succ →
      Q (encodeState (s.1, updateChannel s.2 n m h')) (encodeAction a) =
        Q (encodeState s) (encodeAction a))
    (τ : AoIState N) (H : ChannelState N M hHat) (n : Fin N) (m : Fin M)
    {h' : Fin hHat} (hh : H n m ≤ h') :
    Q (encodeState (τ, updateChannel H n m h')) (encodeAction a) ≤
      Q (encodeState (τ, H)) (encodeAction a) := by
  by_cases ha : a n = m.succ
  · let d : ℕ := h'.1 - (H n m).1
    let valStep : ℕ → Fin hHat := fun k ↦
      ⟨min ((H n m).1 + k) h'.1, lt_of_le_of_lt (Nat.min_le_right _ _) h'.2⟩
    let HStep : ℕ → ChannelState N M hHat := fun k ↦ updateChannel H n m (valStep k)
    have hstep : ∀ k ≤ d,
        Q (encodeState (τ, HStep k)) (encodeAction a) ≤
          Q (encodeState (τ, HStep 0)) (encodeAction a) := by
      intro k hk
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        have hk_lt : (H n m).1 + k < h'.1 := by have : (H n m).1 ≤ h'.1 := hh; omega
        have hk1_le : (H n m).1 + (k + 1) ≤ h'.1 := by omega
        let valK : Fin hHat := ⟨(H n m).1 + k, lt_trans hk_lt h'.2⟩
        have hvalK : valStep k = valK := Fin.ext (Nat.min_eq_left hk_lt.le)
        have hHk_at : (HStep k) n m = valK := by simp [HStep, hvalK]
        have hsucc_lt : ((HStep k) n m).1 + 1 < hHat := by
          rw [hHk_at]; exact lt_of_le_of_lt hk1_le h'.2
        have hHk1_eq : HStep (k + 1) =
            updateChannel (HStep k) n m ⟨((HStep k) n m).1 + 1, hsucc_lt⟩ := by
          ext r c
          by_cases hr : r = n <;> by_cases hc : c = m
          · subst hr; subst hc
            simp [HStep, valStep, Nat.min_eq_left hk1_le, Nat.min_eq_left hk_lt.le]
            omega
          · simp [HStep, hr, hc]
          · simp [HStep, hr]
          · simp [HStep, hr]
        have hinc_le : Q (encodeState (τ, HStep (k + 1))) (encodeAction a) ≤
            Q (encodeState (τ, HStep k)) (encodeAction a) := by
          rw [hHk1_eq, encodeState_updateChannel_succ τ (HStep k) n m hsucc_lt, ← sub_nonpos]
          exact (typeIIPenalty_eq_zero_iff Q (encodeState (τ, HStep k)) (encodeAction a)
            (channelCoordIndex n m)).mp
            (hpen (τ, HStep k) (channelCoordIndex n m)
              ((mem_effectiveIndexSet_channel_iff a n m).mpr ha))
        exact hinc_le.trans (ih (Nat.le_of_succ_le hk))
    have h0 : HStep 0 = H := by
      have hfin0 : valStep 0 = H n m :=
        Fin.ext (by simp [valStep, Nat.min_eq_left (hh : (H n m).1 ≤ h'.1)])
      simp [HStep, hfin0, updateChannel_same]
    have hd : HStep d = updateChannel H n m h' := by
      have hfind : valStep d = h' := by
        ext; simp [valStep, d, Nat.add_sub_of_le (hh : (H n m).1 ≤ h'.1)]
      simp [HStep, hfind]
    simpa only [h0, hd] using hstep d le_rfl
  · exact le_of_eq (hinact (τ, H) n m h' ha)

private lemma antitone_channel_of_typeIIPenalty_eq_zero {N M hHat : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (a : SchedulingAction N M)
    (hpen : ∀ (s : SchedulingState N M hHat) (j : Fin (N * (M + 1))),
      j ∈ effectiveIndexSet a → typeIIPenalty Q (encodeState s) (encodeAction a) j = 0)
    (hinact : ∀ (s : SchedulingState N M hHat) (n : Fin N) (m : Fin M) (h' : Fin hHat),
      a n ≠ m.succ →
      Q (encodeState (s.1, updateChannel s.2 n m h')) (encodeAction a) =
        Q (encodeState s) (encodeAction a))
    (τ : AoIState N) {H₁ H₂ : ChannelState N M hHat} (hH : H₁ ≤ H₂) :
    Q (encodeState (τ, H₂)) (encodeAction a) ≤
      Q (encodeState (τ, H₁)) (encodeAction a) := by
  have hrow : ∀ (H : ChannelState N M hHat) (n : Fin N) {r₁ r₂ : Fin M → Fin hHat},
      r₁ ≤ r₂ →
      Q (encodeState (τ, Function.update H n r₂)) (encodeAction a) ≤
        Q (encodeState (τ, Function.update H n r₁)) (encodeAction a) := by
    intro H n r₁ r₂ hr
    refine antitone_fin_blend
      (fun r ↦ Q (encodeState (τ, Function.update H n r)) (encodeAction a))
      r₁ r₂ fun r m hm ↦ ?_
    have hupd : Function.update H n (Function.update r m (r₂ m)) =
        updateChannel (Function.update H n r) n m (r₂ m) := by
      ext i j
      by_cases hi : i = n
      · rcases hi with rfl
        by_cases hj : j = m
        · rcases hj with rfl
          simp
        · simp [hj]
      · simp [hi]
    have hcoord : (Function.update H n r) n m ≤ r₂ m := by
      simpa [hm] using hr m
    rw [hupd]
    exact antitone_updateChannel_of_typeIIPenalty_eq_zero Q a hpen hinact τ
      (Function.update H n r) n m hcoord
  refine antitone_fin_blend
    (fun H ↦ Q (encodeState (τ, H)) (encodeAction a)) H₁ H₂ fun H n hn ↦ ?_
  have h0 : Function.update H n (H₁ n) = H := by
    ext i j
    by_cases hi : i = n
    · rcases hi with rfl
      simp [hn]
    · simp [hi]
  simpa only [h0] using hrow H n (hH n)

/-- If a critic function `Q` has vanishing Type II increment penalty over `effectiveIndexSet a`
and is invariant under updates to unscheduled channels (`a n ≠ m.succ`), then `Q` is antitone
on the entire discrete MDP state space `SchedulingState N M hHat` (`\label{eq: MD error}`,
`\label{eq: J set}`). -/
theorem antitone_schedulingState_of_typeIIPenalty_eq_zero {N M hHat : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (a : SchedulingAction N M)
    (hpen : ∀ (s : SchedulingState N M hHat) (j : Fin (N * (M + 1))),
      j ∈ effectiveIndexSet a → typeIIPenalty Q (encodeState s) (encodeAction a) j = 0)
    (hinact : ∀ (s : SchedulingState N M hHat) (n : Fin N) (m : Fin M) (h' : Fin hHat),
      a n ≠ m.succ →
      Q (encodeState (s.1, updateChannel s.2 n m h')) (encodeAction a) =
        Q (encodeState s) (encodeAction a))
    {s s' : SchedulingState N M hHat} (hs : s.1 ≤ s'.1 ∧ s.2 ≤ s'.2) :
    Q (encodeState s') (encodeAction a) ≤ Q (encodeState s) (encodeAction a) := by
  have haoi : Q (encodeState (s'.1, s.2)) (encodeAction a) ≤
      Q (encodeState (s.1, s.2)) (encodeAction a) :=
    antitone_aoi_of_typeIIPenalty_eq_zero Q a hpen s.2 hs.1
  have hch : Q (encodeState (s'.1, s'.2)) (encodeAction a) ≤
      Q (encodeState (s'.1, s.2)) (encodeAction a) :=
    antitone_channel_of_typeIIPenalty_eq_zero Q a hpen hinact s'.1 hs.2
  exact hch.trans haoi

/-- Type I monotonicity-regularized critic loss combining squared TD error and positive
partial-derivative penalties over sampled indices `Jbar`. -/
@[expose] noncomputable def typeILoss {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) (target : ℝ)
    (Jbar : Finset (Fin (N * (M + 1)))) : ℝ :=
  (target - Q sVec aVec) ^ 2 + ∑ j ∈ Jbar, typeIPenalty Q sVec aVec j

lemma typeILoss_def {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) (target : ℝ)
    (Jbar : Finset (Fin (N * (M + 1)))) :
    typeILoss Q sVec aVec target Jbar =
      (target - Q sVec aVec) ^ 2 + ∑ j ∈ Jbar, typeIPenalty Q sVec aVec j := rfl

@[simp, grind =]
lemma typeILoss_apply {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) (target : ℝ)
    (Jbar : Finset (Fin (N * (M + 1)))) :
    typeILoss Q sVec aVec target Jbar =
      (target - Q sVec aVec) ^ 2 + ∑ j ∈ Jbar, typeIPenalty Q sVec aVec j := rfl

/-- Type II monotonicity-regularized critic loss combining squared TD error and positive
one-step increment penalties over sampled indices `Jbar`. -/
@[expose] def typeIILoss {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) (target : ℝ)
    (Jbar : Finset (Fin (N * (M + 1)))) : ℝ :=
  (target - Q sVec aVec) ^ 2 + ∑ j ∈ Jbar, typeIIPenalty Q sVec aVec j

lemma typeIILoss_def {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) (target : ℝ)
    (Jbar : Finset (Fin (N * (M + 1)))) :
    typeIILoss Q sVec aVec target Jbar =
      (target - Q sVec aVec) ^ 2 + ∑ j ∈ Jbar, typeIIPenalty Q sVec aVec j := rfl

@[simp, grind =]
lemma typeIILoss_apply {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) (target : ℝ)
    (Jbar : Finset (Fin (N * (M + 1)))) :
    typeIILoss Q sVec aVec target Jbar =
      (target - Q sVec aVec) ^ 2 + ∑ j ∈ Jbar, typeIIPenalty Q sVec aVec j := rfl

/-- Mini-batch empirical mean loss over a finite index set `S`. -/
@[expose] noncomputable def batchLoss {ι : Type*} (S : Finset ι) (loss : ι → ℝ) : ℝ :=
  (∑ i ∈ S, loss i) / (S.card : ℝ)

lemma batchLoss_def {ι : Type*} (S : Finset ι) (loss : ι → ℝ) :
    batchLoss S loss = (∑ i ∈ S, loss i) / (S.card : ℝ) := rfl

@[simp, grind =]
lemma batchLoss_apply {ι : Type*} (S : Finset ι) (loss : ι → ℝ) :
    batchLoss S loss = (∑ i ∈ S, loss i) / (S.card : ℝ) := rfl

theorem typeILoss_nonneg {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) (target : ℝ)
    (Jbar : Finset (Fin (N * (M + 1)))) :
    0 ≤ typeILoss Q sVec aVec target Jbar :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦ typeIPenalty_nonneg Q sVec aVec j)

theorem typeIILoss_nonneg {N M : ℕ}
    (Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ)
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) (target : ℝ)
    (Jbar : Finset (Fin (N * (M + 1)))) :
    0 ≤ typeIILoss Q sVec aVec target Jbar :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦ typeIIPenalty_nonneg Q sVec aVec j)

theorem batchLoss_nonneg {ι : Type*} (S : Finset ι) {loss : ι → ℝ}
    (hloss : ∀ i ∈ S, 0 ≤ loss i) :
    0 ≤ batchLoss S loss :=
  div_nonneg (Finset.sum_nonneg hloss) (Nat.cast_nonneg _)

/-- Vanishing of Type I regularized loss when the Bellman target holds (`Q sVec aVec = target`)
and all sampled partial derivatives are non-positive. -/
theorem typeILoss_eq_zero_of_bellman_and_nonpos {N M : ℕ}
    {Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ}
    {sVec : Fin (N * (M + 1)) → ℝ} {aVec : Fin N → ℝ} {target : ℝ}
    {Jbar : Finset (Fin (N * (M + 1)))}
    (hbell : Q sVec aVec = target)
    (hderiv : ∀ j ∈ Jbar, partialDerivCoord Q sVec aVec j ≤ 0) :
    typeILoss Q sVec aVec target Jbar = 0 := by
  rw [typeILoss_def, hbell, sub_self, sq, mul_zero, zero_add]
  exact Finset.sum_eq_zero fun j hj ↦ (typeIPenalty_eq_zero_iff Q sVec aVec j).mpr (hderiv j hj)

/-- Vanishing of Type II regularized loss when the Bellman target holds (`Q sVec aVec = target`)
and all sampled unit state increments are non-positive. -/
theorem typeIILoss_eq_zero_of_bellman_and_nonpos {N M : ℕ}
    {Q : (Fin (N * (M + 1)) → ℝ) → (Fin N → ℝ) → ℝ}
    {sVec : Fin (N * (M + 1)) → ℝ} {aVec : Fin N → ℝ} {target : ℝ}
    {Jbar : Finset (Fin (N * (M + 1)))}
    (hbell : Q sVec aVec = target)
    (hinc : ∀ j ∈ Jbar, stateIncrement Q sVec aVec j ≤ 0) :
    typeIILoss Q sVec aVec target Jbar = 0 := by
  rw [typeIILoss_def, hbell, sub_self, sq, mul_zero, zero_add]
  exact Finset.sum_eq_zero fun j hj ↦ (typeIIPenalty_eq_zero_iff Q sVec aVec j).mpr (hinc j hj)

end RegularizationMonotonicity

end Papers.arxiv_2305_13706
