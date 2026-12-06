module

/- Source paper attribution (adapted work):
   Adapted from: Anas Mifrani, "A Counterexample and a Corrective to the Vector Extension of the
   Bellman Equations of a Markov Decision Process", arXiv:2306.16937 (2023-06-29),
   https://arxiv.org/abs/2306.16937. Copyright © 2023 Anas Mifrani, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied.
-/

public import PaperLib.Order.UpperLower.CompactKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite-Horizon Vector-Valued Markov Decision Processes

This module introduces the foundational carriers and operators for finite-horizon vector-valued
Markov decision processes (`Papers.arxiv_2306_16937.VectorMDP`):

- **Process model**: finite nonempty state space `S`, ambient topological action space `A` with
  nonempty compact available action sets `avail s`, horizon `N ≥ 2` (0-indexed epochs `t : Fin N`,
  with `N - 1` decision epochs `Fin (N - 1)` and terminal epoch `lastEpoch`), continuous vector
  rewards `Fin m → ℝ`, terminal state rewards, and continuous state transition probabilities forming
  probability mass functions `transitionPMF`.
- **Markovian and state-history policies**: `MarkovRule`, `MarkovPolicy` ($P_W$), `HistoryRule`,
  `HistoryPolicy` ($P$), canonical embedding `toHistoryPolicy : P_W → P` with injectivity, strict
  containment for `N ≥ 3` on nontrivial state/action spaces, and equality for `N = 2`.
- **Trajectory probability laws and expected returns**: exact trajectory distributions
  `historyTrajPMF` on `Fin N → S`, expected total vector rewards `historyExpectedReward` and
  `markovExpectedReward`, Bochner integral bridge `historyExpectedReward_eq_integral`, backward
  Bellman recursions, and reachable return sets `markovReturnSet` ($V_t(s)$) and
  `historyReturnSet` ($V'_t(h_t)$).
- **White's functional equations and sufficiency properties**: Markovian and history-dependent
  Bellman sets (`whiteBellmanSet`, `whitePreSet`, `whiteSet` $U_t(s)$; `historyWhiteBellmanSet`,
  `historyWhitePreSet`, `historyWhiteSet` $U'_t(h_t)$), uniqueness of solutions
  (`IsWhiteSolution`, `IsHistoryWhiteSolution`), feasibility properties `(P)` (`HasPropertyP`) and
  `(P')` (`HasPropertyP'`), and deterministic transition dynamics (`IsDeterministic`).

## Main declarations

- `Papers.arxiv_2306_16937.VectorMDP`, `Papers.arxiv_2306_16937.VectorMDP.availAction`,
  `Papers.arxiv_2306_16937.VectorMDP.transitionPMF`.
- `Papers.arxiv_2306_16937.StateHistory`, `Papers.arxiv_2306_16937.VectorMDP.MarkovRule`,
  `Papers.arxiv_2306_16937.VectorMDP.MarkovPolicy`, `Papers.arxiv_2306_16937.VectorMDP.HistoryRule`,
  `Papers.arxiv_2306_16937.VectorMDP.HistoryPolicy`,
  `Papers.arxiv_2306_16937.VectorMDP.toHistoryPolicy`.
- `Papers.arxiv_2306_16937.VectorMDP.historyTrajPMF`,
  `Papers.arxiv_2306_16937.VectorMDP.historyExpectedReward`,
  `Papers.arxiv_2306_16937.VectorMDP.markovExpectedReward`,
  `Papers.arxiv_2306_16937.VectorMDP.markovReturnSet`,
  `Papers.arxiv_2306_16937.VectorMDP.historyReturnSet`.
- `Papers.arxiv_2306_16937.VectorMDP.whiteBellmanSet`,
  `Papers.arxiv_2306_16937.VectorMDP.whiteSet`, `Papers.arxiv_2306_16937.VectorMDP.whitePreSet`,
  `Papers.arxiv_2306_16937.VectorMDP.IsWhiteSolution`.
- `Papers.arxiv_2306_16937.VectorMDP.historyWhiteBellmanSet`,
  `Papers.arxiv_2306_16937.VectorMDP.historyWhiteSet`,
  `Papers.arxiv_2306_16937.VectorMDP.historyWhitePreSet`,
  `Papers.arxiv_2306_16937.VectorMDP.IsHistoryWhiteSolution`.
- `Papers.arxiv_2306_16937.VectorMDP.HasPropertyP`,
  `Papers.arxiv_2306_16937.VectorMDP.HasPropertyP'`,
  `Papers.arxiv_2306_16937.VectorMDP.IsDeterministic`.

## Source correspondence

- `main.tex` (Introduction, Eqs. (1)–(6), Eqs. (9)–(10);
  Section 4 Assumption 1; Section 5 Eqs. (19)–(26) and Proposition 3):
  - Eqs. (1)–(3): `VectorMDP.markovExpectedReward`, `VectorMDP.markovExpectedReward_step`,
    `VectorMDP.markovExpectedReward_lastEpoch`, `VectorMDP.markovReturnSet`.
  - Eqs. (5)–(6) (cited as `(4)` and `(5)` in prose): `VectorMDP.whiteBellmanSet`,
    `VectorMDP.whiteSet`, `VectorMDP.IsWhiteSolution`, `VectorMDP.IsWhiteSolution.eq_whiteSet`.
  - Eqs. (9)–(10): `VectorMDP.whitePreSet`, `VectorMDP.HasPropertyP`.
  - Assumption 1: `VectorMDP.IsDeterministic`.
  - Proposition 3: `VectorMDP.toHistoryPolicy_injective`,
    `VectorMDP.range_toHistoryPolicy_ssubset`,
    `VectorMDP.range_toHistoryPolicy_eq_univ_of_horizon_eq_two`.
  - Eqs. (19)–(26): `VectorMDP.historyTrajPMF`, `VectorMDP.historyExpectedReward`,
    `VectorMDP.historyExpectedReward_eq_integral`, `VectorMDP.historyExpectedReward_step`,
    `VectorMDP.historyExpectedReward_lastEpoch`, `VectorMDP.historyReturnSet`,
    `VectorMDP.historyWhiteSet`, `VectorMDP.historyWhitePreSet`, `VectorMDP.HasPropertyP'`.

## Formalization Notes

None in this module (Proposition 3 is stated in the paper as $P_W \subset P$; we prove canonical
inclusion unconditionally and strict inclusion for `N ≥ 3`, `|S| ≥ 2`, and some nontrivial
action set).
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2306_16937

/-- State histories of length `k + 1` at 0-indexed epoch `k`. -/
abbrev StateHistory (S : Type*) (k : ℕ) : Type _ := Fin (k + 1) → S

section HistoryHelpers

variable {S : Type*} {N : ℕ}

/-- Prefix `ω |_{0..k}` of a full state trajectory `ω : Fin N → S`. -/
@[expose] def historyPrefix (k : ℕ) (hk : k < N) (ω : Fin N → S) : StateHistory S k :=
  fun i ↦ ω ⟨i.val, by omega⟩

/-- Definitional unfolding of `historyPrefix`. -/
lemma historyPrefix_def (k : ℕ) (hk : k < N) (ω : Fin N → S) :
    historyPrefix k hk ω = fun i ↦ ω ⟨i.val, by omega⟩ := rfl

/-- Evaluation of `historyPrefix`. -/
@[simp, grind =]
lemma historyPrefix_apply (k : ℕ) (hk : k < N) (ω : Fin N → S) (i : Fin (k + 1)) :
    historyPrefix k hk ω i = ω ⟨i.val, by omega⟩ := rfl

/-- Padding a partial state history `h : StateHistory S t.val` to a full trajectory `Fin N → S`. -/
@[expose] def padHistory (t : Fin N) (h : StateHistory S t.val) : Fin N → S :=
  fun i ↦ if hi : i.val ≤ t.val then h ⟨i.val, Nat.lt_succ_of_le hi⟩ else h (Fin.last t.val)

/-- Definitional unfolding of `padHistory`. -/
lemma padHistory_def (t : Fin N) (h : StateHistory S t.val) :
    padHistory t h =
      fun i ↦ if hi : i.val ≤ t.val then h ⟨i.val, Nat.lt_succ_of_le hi⟩ else h (Fin.last t.val) :=
  rfl

/-- On indices `i ≤ t.val`, `padHistory t h` recovers `h`. -/
@[simp]
lemma padHistory_le {t : Fin N} (h : StateHistory S t.val) {i : Fin N} (hi : i.val ≤ t.val) :
    padHistory t h i = h ⟨i.val, Nat.lt_succ_of_le hi⟩ := by
  simp [padHistory, hi]

/-- Prefix of `padHistory t h` at epoch `t` equals `h`. -/
@[simp]
lemma historyPrefix_padHistory (t : Fin N) (h : StateHistory S t.val) :
    historyPrefix t.val t.isLt (padHistory t h) = h := by
  ext i; simp [padHistory_le, Nat.le_of_lt_succ i.isLt]

end HistoryHelpers

/-- A finite-horizon vector-valued Markov decision process with finite nonempty state space `S`,
topological action space `A`, objective dimension `m`, and horizon `N ≥ 2` (0-indexed epochs
`0, ..., N - 1`, with decisions at `0, ..., N - 2` and terminal epoch `N - 1`). -/
structure VectorMDP (S A : Type*) (m N : ℕ) [Fintype S] [TopologicalSpace A] where
  /-- Horizon contains at least two epochs (`N ≥ 2`). -/
  horizon_ge : 2 ≤ N
  /-- State space is nonempty. -/
  state_nonempty : Nonempty S
  /-- Available action subset `A_s` for each state `s : S`. -/
  avail : S → Set A
  /-- Each available action set `A_s` is compact. -/
  avail_compact : ∀ s, IsCompact (avail s)
  /-- Each available action set `A_s` is nonempty. -/
  avail_nonempty : ∀ s, (avail s).Nonempty
  /-- Stage reward vector `R_t(s, a) ∈ ℝ^m` for decision epochs `t : Fin (N - 1)`. -/
  reward : Fin (N - 1) → S → A → (Fin m → ℝ)
  /-- Stage rewards are continuous on `avail s`. -/
  reward_continuous : ∀ t s, ContinuousOn (fun a ↦ reward t s a) (avail s)
  /-- Terminal state-dependent reward `R_N(s) ∈ ℝ^m`. -/
  terminalReward : S → (Fin m → ℝ)
  /-- One-step transition probabilities `p_t(j | s, a)`. -/
  transition : Fin (N - 1) → S → A → S → ℝ
  /-- Transition probabilities are nonnegative on `avail s`. -/
  transition_nonneg : ∀ t s a j, a ∈ avail s → 0 ≤ transition t s a j
  /-- Transition probabilities sum to `1` over next states on `avail s`. -/
  transition_sum_one : ∀ t s a, a ∈ avail s → ∑ j : S, transition t s a j = 1
  /-- Transition probabilities are continuous on `avail s`. -/
  transition_continuous : ∀ t s j, ContinuousOn (fun a ↦ transition t s a j) (avail s)

namespace VectorMDP

section BasicAPI

variable {S A : Type*} {m N : ℕ} [Fintype S] [TopologicalSpace A]
variable (M : VectorMDP S A m N)

/-- The subtype of available actions `{a : A // a ∈ M.avail s}` in state `s`. -/
abbrev availAction (s : S) : Type _ := {a : A // a ∈ M.avail s}

/-- Compactness of each available action subtype `M.availAction s`. -/
scoped instance instCompactSpaceAvailAction (s : S) : CompactSpace (M.availAction s) :=
  isCompact_iff_compactSpace.mp (M.avail_compact s)

/-- Nonemptiness of each available action subtype `M.availAction s`. -/
scoped instance instNonemptyAvailAction (s : S) : Nonempty (M.availAction s) :=
  (M.avail_nonempty s).to_subtype

/-- The terminal epoch `N - 1` as an element of `Fin N`. -/
abbrev lastEpoch : Fin N := ⟨N - 1, Nat.sub_lt (by have h := M.horizon_ge; omega) Nat.zero_lt_one⟩

/-- Value of `M.lastEpoch` is `N - 1`. -/
lemma lastEpoch_val : M.lastEpoch.val = N - 1 := rfl

/-- Embedding a decision epoch `t : Fin (N - 1)` into `Fin N`. -/
abbrev epochCast (t : Fin (N - 1)) : Fin N := ⟨t.val, by have h := M.horizon_ge; omega⟩

/-- Value of `M.epochCast t` equals `t.val`. -/
lemma epochCast_val (t : Fin (N - 1)) : (M.epochCast t).val = t.val := rfl

/-- Every decision epoch precedes `M.lastEpoch`. -/
lemma epochCast_lt_lastEpoch (t : Fin (N - 1)) : M.epochCast t < M.lastEpoch := t.isLt

/-- Every decision epoch differs from `M.lastEpoch`. -/
lemma epochCast_ne_lastEpoch (t : Fin (N - 1)) : M.epochCast t ≠ M.lastEpoch :=
  ne_of_lt (M.epochCast_lt_lastEpoch t)

/-- The successor epoch of a decision epoch `t : Fin (N - 1)` inside `Fin N`. -/
abbrev succEpoch (t : Fin (N - 1)) : Fin N := ⟨t.val + 1, by have h := M.horizon_ge; omega⟩

/-- Value of `M.succEpoch t` equals `t.val + 1`. -/
lemma succEpoch_val (t : Fin (N - 1)) : (M.succEpoch t).val = t.val + 1 := rfl

/-- Every `t : Fin N` is either a decision epoch `M.epochCast t'` or `M.lastEpoch`. -/
lemma fin_eq_epochCast_or_lastEpoch (t : Fin N) :
    (∃ t' : Fin (N - 1), t = M.epochCast t') ∨ t = M.lastEpoch := by
  by_cases ht : t.val < N - 1
  · exact Or.inl ⟨⟨t.val, ht⟩, Fin.ext rfl⟩
  · right; apply Fin.ext; change t.val = N - 1; have hN := t.isLt; omega

/-- Transition probability mass function on `S` induced by `M.transition t s a.1`. -/
@[expose] def transitionPMF (t : Fin (N - 1)) (s : S) (a : M.availAction s) : PMF S :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (M.transition t s a.1 j)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ M.transition_nonneg t s a.1 j a.2),
      M.transition_sum_one t s a.1 a.2, ENNReal.ofReal_one]

/-- Definitional unfolding of `VectorMDP.transitionPMF`. -/
lemma transitionPMF_def (t : Fin (N - 1)) (s : S) (a : M.availAction s) :
    M.transitionPMF t s a =
      PMF.ofFintype (fun j ↦ ENNReal.ofReal (M.transition t s a.1 j)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ M.transition_nonneg t s a.1 j a.2),
          M.transition_sum_one t s a.1 a.2, ENNReal.ofReal_one]) := rfl

/-- Real mass of `M.transitionPMF t s a` at `j` equals `M.transition t s a.1 j`. -/
@[simp, grind =]
lemma transitionPMF_toReal (t : Fin (N - 1)) (s : S) (a : M.availAction s) (j : S) :
    (M.transitionPMF t s a j).toReal = M.transition t s a.1 j := by
  rw [transitionPMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (M.transition_nonneg t s a.1 j a.2)

/-- Deterministic dynamics predicate: at every decision epoch, state, and available action,
some next state occurs with probability `1`. -/
@[expose] def IsDeterministic : Prop :=
  ∀ (t : Fin (N - 1)) (s : S) (a : M.availAction s), ∃ sPlus : S, M.transition t s a.1 sPlus = 1

/-- Definitional unfolding of `VectorMDP.IsDeterministic`. -/
theorem isDeterministic_def :
    M.IsDeterministic = ∀ (t : Fin (N - 1)) (s : S) (a : M.availAction s),
      ∃ sPlus : S, M.transition t s a.1 sPlus = 1 := rfl

/-- Logical characterization of `VectorMDP.IsDeterministic`. -/
@[simp, grind =]
lemma isDeterministic_iff :
    M.IsDeterministic ↔ ∀ (t : Fin (N - 1)) (s : S) (a : M.availAction s),
      ∃ sPlus : S, M.transition t s a.1 sPlus = 1 := Iff.rfl

/-- If `M.transition t s a.1 sPlus = 1`, all other next states receive probability `0`. -/
lemma transition_eq_zero_of_eq_one {t : Fin (N - 1)} {s : S} {a : M.availAction s}
    {sPlus j : S} (h1 : M.transition t s a.1 sPlus = 1) (hj : j ≠ sPlus) :
    M.transition t s a.1 j = 0 := by
  classical
  have hsum := M.transition_sum_one t s a.1 a.2
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset S) (M.transition t s a.1)
    (Finset.mem_univ sPlus)
  rw [h1] at hsplit
  have hrest : ∑ x ∈ Finset.univ.erase sPlus, M.transition t s a.1 x = 0 := by linarith
  have hmem : j ∈ Finset.univ.erase sPlus := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ ↦ M.transition_nonneg t s a.1 x a.2)).mp hrest j hmem

end BasicAPI

/-! ### Markovian and state-history policies -/

section Policies

variable {S A : Type*} {m N : ℕ} [Fintype S] [TopologicalSpace A]
variable (M : VectorMDP S A m N)

/-- A Markovian decision rule assigning an available action to each state. -/
abbrev MarkovRule : Type _ := (s : S) → M.availAction s

/-- A Markovian policy (`P_W`) consisting of a Markovian rule for each decision epoch. -/
abbrev MarkovPolicy : Type _ := Fin (N - 1) → M.MarkovRule

/-- A `t`-decision rule assigning an available action at the current state to each state history
of length `t + 1`. -/
abbrev HistoryRule (t : Fin (N - 1)) : Type _ :=
  (h : StateHistory S t.val) → M.availAction (h (Fin.last t.val))

/-- A state-history policy (`P`) consisting of a `t`-decision rule for each decision epoch. -/
abbrev HistoryPolicy : Type _ := (t : Fin (N - 1)) → M.HistoryRule t

/-- Canonical embedding of Markovian policies `P_W` into state-history policies `P`. -/
@[expose] def toHistoryPolicy (π : M.MarkovPolicy) : M.HistoryPolicy :=
  fun t h ↦ π t (h (Fin.last t.val))

/-- Definitional unfolding of `VectorMDP.toHistoryPolicy`. -/
lemma toHistoryPolicy_def (π : M.MarkovPolicy) :
    M.toHistoryPolicy π = fun (t : Fin (N - 1)) (h : StateHistory S t.val) ↦
      π t (h (Fin.last t.val)) := rfl

/-- Evaluation formula for `VectorMDP.toHistoryPolicy`. -/
@[simp, grind =]
lemma toHistoryPolicy_apply (π : M.MarkovPolicy) (t : Fin (N - 1))
    (h : StateHistory S t.val) : M.toHistoryPolicy π t h = π t (h (Fin.last t.val)) := rfl

/-- The canonical embedding `M.toHistoryPolicy : M.MarkovPolicy → M.HistoryPolicy` is injective. -/
theorem toHistoryPolicy_injective : Function.Injective M.toHistoryPolicy := by
  intro π₁ π₂ h_eq
  funext t s
  have h := congrFun (congrFun h_eq t) (fun _ : Fin (t.val + 1) ↦ s)
  simpa [toHistoryPolicy_apply] using h

/-- When the horizon has two epochs (`N = 2`), Markovian and state-history policies coincide under
`M.toHistoryPolicy`. -/
theorem range_toHistoryPolicy_eq_univ_of_horizon_eq_two (hN : N = 2) :
    Set.range M.toHistoryPolicy = Set.univ := by
  subst hN
  ext π
  simp only [Set.mem_range, Set.mem_univ, iff_true]
  refine ⟨fun t s ↦ π t (fun _ ↦ s), ?_⟩
  funext t h
  have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by have := t.isLt; omega)
  subst ht0
  have hconst : h = (fun _ : Fin 1 ↦ h (Fin.last 0)) := by
    funext i; exact congrArg h (Fin.ext (by have := i.isLt; omega))
  apply Subtype.ext
  exact congrArg (fun f ↦ (π ⟨0, by omega⟩ f).1) hconst.symm

/-- When `3 ≤ N`, `|S| ≥ 2`, and some state admits at least two distinct available actions, the
range of `M.toHistoryPolicy` is a proper subset of `M.HistoryPolicy`. -/
theorem range_toHistoryPolicy_ssubset (hN : 3 ≤ N) (hS : 2 ≤ Fintype.card S)
    (hA : ∃ s : S, Nontrivial (M.availAction s)) :
    Set.range M.toHistoryPolicy ⊂ Set.univ := by
  classical
  rw [Set.ssubset_univ_iff]
  intro huniv
  obtain ⟨sStar, a₁, a₂, hne⟩ := hA
  have hSnt : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨s₀, s₁, hsne⟩ := hSnt
  let π₀ : M.MarkovPolicy := fun _ s ↦ Classical.arbitrary (M.availAction s)
  let t₁ : Fin (N - 1) := ⟨1, by omega⟩
  let pickVal : StateHistory S 1 → A := fun h ↦
    if h 0 = s₀ ∧ h 1 = sStar then a₁.1 else if h 1 = sStar then a₂.1 else (π₀ t₁ (h 1)).1
  have hpickMem : ∀ h : StateHistory S 1, pickVal h ∈ M.avail (h (Fin.last 1)) := by
    intro h
    dsimp only [pickVal]
    split_ifs with h0 h1
    · exact h0.2 ▸ a₁.2
    · exact h1 ▸ a₂.2
    · exact (π₀ t₁ (h 1)).2
  let hA_pick : M.HistoryRule t₁ := fun h ↦ ⟨pickVal h, hpickMem h⟩
  let π : M.HistoryPolicy := fun t ↦ if ht : t = t₁ then ht ▸ hA_pick else M.toHistoryPolicy π₀ t
  have hmem : π ∈ Set.range M.toHistoryPolicy := huniv ▸ Set.mem_univ π
  obtain ⟨σ, hσ⟩ := hmem
  let hist₀ : StateHistory S 1 := ![s₀, sStar]
  let hist₁ : StateHistory S 1 := ![s₁, sStar]
  have hev0 := congrArg Subtype.val (congrFun (congrFun hσ t₁) hist₀)
  have hev1 := congrArg Subtype.val (congrFun (congrFun hσ t₁) hist₁)
  have hpi : π t₁ = hA_pick := by
    dsimp only [π]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  have h_lhs : (π t₁ hist₀).1 = a₁.1 := by
    rw [hpi]
    change pickVal hist₀ = a₁.1
    simp [pickVal, hist₀]
  have h_rhs : (π t₁ hist₁).1 = a₂.1 := by
    rw [hpi]
    change pickVal hist₁ = a₂.1
    simp [pickVal, hist₁, hsne.symm]
  have h_sig0 : (M.toHistoryPolicy σ t₁ hist₀).1 = (σ t₁ sStar).1 := by
    have hl : hist₀ (Fin.last t₁.val) = sStar := rfl
    rw [toHistoryPolicy_apply, hl]
  have h_sig1 : (M.toHistoryPolicy σ t₁ hist₁).1 = (σ t₁ sStar).1 := by
    have hl : hist₁ (Fin.last t₁.val) = sStar := rfl
    rw [toHistoryPolicy_apply, hl]
  have ha_eq : a₁.1 = a₂.1 := by
    calc a₁.1 = (π t₁ hist₀).1 := h_lhs.symm
      _ = (M.toHistoryPolicy σ t₁ hist₀).1 := hev0.symm
      _ = (σ t₁ sStar).1 := h_sig0
      _ = (M.toHistoryPolicy σ t₁ hist₁).1 := h_sig1.symm
      _ = (π t₁ hist₁).1 := hev1
      _ = a₂.1 := h_rhs
  exact hne (Subtype.ext ha_eq)

end Policies

/-! ### Trajectory probability laws and expected total rewards -/

section Expectations

variable {S A : Type*} {m N : ℕ} [Fintype S] [TopologicalSpace A]
variable (M : VectorMDP S A m N)

/-- One-step trajectory transition PMF at decision epoch `k : Fin (N - 1)`. -/
@[expose] def stepTrajPMF (π : M.HistoryPolicy) (k : Fin (N - 1)) (ω : Fin N → S) :
    PMF (Fin N → S) :=
  (M.transitionPMF k (ω (M.epochCast k)) (π k (historyPrefix k.val (M.epochCast k).isLt ω))).map
    (fun j ↦ Function.update ω (M.succEpoch k) j)

/-- Definitional unfolding of `VectorMDP.stepTrajPMF`. -/
lemma stepTrajPMF_def (π : M.HistoryPolicy) (k : Fin (N - 1)) (ω : Fin N → S) :
    M.stepTrajPMF π k ω =
      (M.transitionPMF k (ω (M.epochCast k))
        (π k (historyPrefix k.val (M.epochCast k).isLt ω))).map
        (fun j ↦ Function.update ω (M.succEpoch k) j) := rfl

/-- Auxiliary `r`-step trajectory distribution starting from epoch `t` and prefix trajectory `ω`. -/
@[expose] def historyTrajPMFAux (π : M.HistoryPolicy) : ℕ → ℕ → (Fin N → S) → PMF (Fin N → S)
  | _, 0, ω => PMF.pure ω
  | t, r + 1, ω =>
    if ht : t < N - 1 then
      (M.stepTrajPMF π ⟨t, ht⟩ ω).bind (historyTrajPMFAux π (t + 1) r)
    else PMF.pure ω

/-- Conditional trajectory distribution `PMF (Fin N → S)` under history policy `π` from epoch `t`
given observed history `h : StateHistory S t.val`. -/
@[expose] def historyTrajPMF (π : M.HistoryPolicy) (t : Fin N) (h : StateHistory S t.val) :
    PMF (Fin N → S) :=
  M.historyTrajPMFAux π t.val (N - 1 - t.val) (padHistory t h)

/-- Definitional unfolding of `VectorMDP.historyTrajPMF`. -/
lemma historyTrajPMF_def (π : M.HistoryPolicy) (t : Fin N) (h : StateHistory S t.val) :
    M.historyTrajPMF π t h = M.historyTrajPMFAux π t.val (N - 1 - t.val) (padHistory t h) := rfl

/-- Support of `historyTrajPMFAux π t₀ r ω` preserves all coordinates `i ≤ t₀`. -/
lemma historyTrajPMFAux_support_eq {π : M.HistoryPolicy} :
    ∀ (r t₀ : ℕ) {ω ω' : Fin N → S},
      ω' ∈ (M.historyTrajPMFAux π t₀ r ω).support →
        ∀ i : Fin N, i.val ≤ t₀ → ω' i = ω i
  | 0, _, _, _, hsupp, _, _ => by
    simp only [historyTrajPMFAux, PMF.support_pure, Set.mem_singleton_iff] at hsupp
    rw [hsupp]
  | r + 1, t₀, ω, ω', hsupp, i, hi => by
    classical
    by_cases ht : t₀ < N - 1
    · simp only [historyTrajPMFAux, ht, ↓reduceDIte, PMF.support_bind, Set.mem_iUnion] at hsupp
      obtain ⟨ω₁, hω₁, hω'⟩ := hsupp
      simp only [stepTrajPMF, PMF.support_map, Set.mem_image] at hω₁
      obtain ⟨j, _, rfl⟩ := hω₁
      have hrec := historyTrajPMFAux_support_eq r (t₀ + 1) hω' i (by omega)
      rw [hrec]
      apply Function.update_of_ne
      intro h_eq
      have hv := congrArg Fin.val h_eq
      dsimp only [succEpoch] at hv
      omega
    · simp only [historyTrajPMFAux, ht, ↓reduceDIte, PMF.support_pure,
        Set.mem_singleton_iff] at hsupp
      rw [hsupp]

/-- Congruence of `historyTrajPMFAux` when `t₀ + r = N - 1` and the prefix `0..t₀` agrees. -/
lemma historyTrajPMFAux_congr_prefix :
    ∀ (r t₀ : ℕ) {π₁ π₂ : M.HistoryPolicy} {ω₁ ω₂ : Fin N → S},
      t₀ + r = N - 1 →
      (∀ (k : Fin (N - 1)) (_hk : t₀ ≤ k.val) (h : StateHistory S k.val),
        (∀ i : Fin (t₀ + 1), h ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ _hk)⟩ =
          ω₁ ⟨i.val, Nat.lt_of_lt_of_le i.isLt
            (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt _hk (Nat.lt_trans k.isLt
              (Nat.sub_lt (by have := M.horizon_ge; omega) Nat.zero_lt_one))))⟩) →
        π₁ k h = π₂ k h) →
      (∀ i : Fin N, i.val ≤ t₀ → ω₁ i = ω₂ i) →
      M.historyTrajPMFAux π₁ t₀ r ω₁ = M.historyTrajPMFAux π₂ t₀ r ω₂
  | 0, t₀, π₁, π₂, ω₁, ω₂, htr, _, hω => by
    have heq : ω₁ = ω₂ := by
      ext i
      exact hω i (by have := i.isLt; omega)
    simp [historyTrajPMFAux, heq]
  | r + 1, t₀, π₁, π₂, ω₁, ω₂, htr, hπ, hω => by
    classical
    have ht : t₀ < N - 1 := by omega
    simp only [historyTrajPMFAux, ht, ↓reduceDIte]
    have hs : ω₁ (M.epochCast ⟨t₀, ht⟩) = ω₂ (M.epochCast ⟨t₀, ht⟩) :=
      hω _ (by simp)
    have hp : historyPrefix t₀ (M.epochCast ⟨t₀, ht⟩).isLt ω₁ =
        historyPrefix t₀ (M.epochCast ⟨t₀, ht⟩).isLt ω₂ := by
      ext i; exact hω _ (by simp [Nat.le_of_lt_succ i.isLt])
    have hact₁ : π₁ ⟨t₀, ht⟩ (historyPrefix t₀ (M.epochCast ⟨t₀, ht⟩).isLt ω₁) =
        π₂ ⟨t₀, ht⟩ (historyPrefix t₀ (M.epochCast ⟨t₀, ht⟩).isLt ω₁) :=
      hπ ⟨t₀, ht⟩ le_rfl _ (fun _ ↦ rfl)
    have hact_val :
        (π₁ ⟨t₀, ht⟩ (historyPrefix t₀ (M.epochCast ⟨t₀, ht⟩).isLt ω₁)).1 =
          (π₂ ⟨t₀, ht⟩ (historyPrefix t₀ (M.epochCast ⟨t₀, ht⟩).isLt ω₂)).1 := by
      rw [hact₁, hp]
    have hpmf :
        M.transitionPMF ⟨t₀, ht⟩ (ω₁ (M.epochCast ⟨t₀, ht⟩))
          (π₁ ⟨t₀, ht⟩ (historyPrefix t₀ (M.epochCast ⟨t₀, ht⟩).isLt ω₁)) =
        M.transitionPMF ⟨t₀, ht⟩ (ω₂ (M.epochCast ⟨t₀, ht⟩))
          (π₂ ⟨t₀, ht⟩ (historyPrefix t₀ (M.epochCast ⟨t₀, ht⟩).isLt ω₂)) := by
      ext j
      simp only [transitionPMF, PMF.ofFintype_apply, hs, hact_val]
    simp only [stepTrajPMF, PMF.bind_map]
    rw [hpmf]
    congr 1
    funext j
    apply historyTrajPMFAux_congr_prefix r (t₀ + 1) (by omega)
    · intro k hk h hh
      refine hπ k (by omega) h fun i ↦ ?_
      have hi' := i.isLt
      have hn : i.val < N := by have := M.horizon_ge; omega
      have hupd : Function.update ω₁ (M.succEpoch ⟨t₀, ht⟩) j ⟨i.val, hn⟩ = ω₁ ⟨i.val, hn⟩ := by
        apply Function.update_of_ne
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only [succEpoch] at hv
        omega
      simpa only [← hupd] using hh ⟨i.val, by omega⟩
    · intro i hi
      by_cases his : i = M.succEpoch ⟨t₀, ht⟩
      · subst his; simp
      · change Function.update ω₁ (M.succEpoch ⟨t₀, ht⟩) j i =
          Function.update ω₂ (M.succEpoch ⟨t₀, ht⟩) j i
        rw [Function.update_of_ne his, Function.update_of_ne his]
        exact hω i (by
          have hv : i.val ≠ t₀ + 1 := fun hc ↦ his (Fin.ext hc)
          omega)

/-- Chapman–Kolmogorov decomposition of `historyTrajPMF` at any decision epoch `t : Fin (N - 1)`. -/
lemma historyTrajPMF_step (π : M.HistoryPolicy) (t : Fin (N - 1)) (h : StateHistory S t.val) :
    M.historyTrajPMF π (M.epochCast t) h =
      (M.transitionPMF t (h (Fin.last t.val)) (π t h)).bind fun j ↦
        M.historyTrajPMF π (M.succEpoch t) (Fin.snoc h j) := by
  classical
  have htr : N - 1 - t.val = (N - 1 - (t.val + 1)) + 1 := by
    have ht := t.isLt; omega
  have ht : t.val < N - 1 := t.isLt
  change M.historyTrajPMFAux π t.val (N - 1 - t.val) (padHistory (M.epochCast t) h) = _
  rw [htr, historyTrajPMFAux]
  simp only [ht, ↓reduceDIte, stepTrajPMF, PMF.bind_map]
  have hstep_eq :
      M.transitionPMF ⟨t.val, ht⟩ (padHistory (M.epochCast t) h (M.epochCast ⟨t.val, ht⟩))
        (π ⟨t.val, ht⟩ (historyPrefix t.val (M.epochCast ⟨t.val, ht⟩).isLt
          (padHistory (M.epochCast t) h))) =
      M.transitionPMF t (h (Fin.last t.val)) (π t h) := by
    change M.transitionPMF t (padHistory (M.epochCast t) h (M.epochCast t))
      (π t (historyPrefix t.val (M.epochCast t).isLt (padHistory (M.epochCast t) h))) = _
    have hpad : padHistory (M.epochCast t) h (M.epochCast t) = h (Fin.last t.val) :=
      padHistory_le (t := M.epochCast t) h le_rfl
    have hpre : historyPrefix t.val (M.epochCast t).isLt (padHistory (M.epochCast t) h) = h :=
      historyPrefix_padHistory (M.epochCast t) h
    have hact :
        (π t (historyPrefix t.val (M.epochCast t).isLt (padHistory (M.epochCast t) h))).1 =
          (π t h).1 := by rw [hpre]
    ext k
    simp only [transitionPMF, PMF.ofFintype_apply, hpad, hact]
  rw [hstep_eq]
  congr 1
  funext j
  apply M.historyTrajPMFAux_congr_prefix (N - 1 - (t.val + 1)) (t.val + 1)
  · have := t.isLt; omega
  · intro _ _ _ _; rfl
  · intro i hi
    by_cases heq : i.val = t.val + 1
    · have his : i = M.succEpoch t := Fin.ext heq
      change Function.update (padHistory (M.epochCast t) h) (M.succEpoch t) j i =
        padHistory (M.succEpoch t) (Fin.snoc h j) i
      rw [his, Function.update_self, padHistory_le (t := M.succEpoch t) (Fin.snoc h j) (by simp)]
      change j = Fin.snoc (α := fun _ ↦ S) h j (Fin.last (t.val + 1))
      exact (Fin.snoc_last (α := fun _ ↦ S) j h).symm
    · have his : i ≠ M.succEpoch t := fun hc ↦ heq (congrArg Fin.val hc)
      have hi_le : i.val ≤ t.val := by omega
      change Function.update (padHistory (M.epochCast t) h) (M.succEpoch t) j i =
        padHistory (M.succEpoch t) (Fin.snoc h j) i
      rw [Function.update_of_ne his, padHistory_le (t := M.epochCast t) h hi_le,
        padHistory_le (t := M.succEpoch t) (Fin.snoc h j) (by dsimp only [succEpoch]; omega)]
      exact (Fin.snoc_castSucc (α := fun _ ↦ S) j h ⟨i.val, Nat.lt_succ_of_le hi_le⟩).symm

/-- Cumulative vector reward accrued along trajectory `ω` from 0-indexed epoch `t` onward. -/
@[expose] def pathReward (π : M.HistoryPolicy) (t : ℕ) (ω : Fin N → S) : Fin m → ℝ :=
  (∑ k : Fin (N - 1), if t ≤ k.val then
    M.reward k (ω (M.epochCast k)) (π k (historyPrefix k.val (M.epochCast k).isLt ω)).1 else 0) +
  M.terminalReward (ω M.lastEpoch)

/-- Definitional unfolding of `VectorMDP.pathReward`. -/
lemma pathReward_def (π : M.HistoryPolicy) (t : ℕ) (ω : Fin N → S) :
    M.pathReward π t ω =
      (∑ k : Fin (N - 1), if t ≤ k.val then
        M.reward k (ω (M.epochCast k))
          (π k (historyPrefix k.val (M.epochCast k).isLt ω)).1 else 0) +
      M.terminalReward (ω M.lastEpoch) := rfl

/-- At the terminal epoch `N - 1`, `pathReward` equals `M.terminalReward (ω M.lastEpoch)`. -/
lemma pathReward_last (π : M.HistoryPolicy) (ω : Fin N → S) :
    M.pathReward π (N - 1) ω = M.terminalReward (ω M.lastEpoch) := by
  have hzero : ∀ k : Fin (N - 1), ¬ N - 1 ≤ k.val := fun k ↦ not_le.mpr k.isLt
  simp [pathReward, hzero]

/-- Splitting `pathReward` at a decision epoch `t : Fin (N - 1)` into stage reward plus tail. -/
lemma pathReward_step (π : M.HistoryPolicy) (t : Fin (N - 1)) (ω : Fin N → S) :
    M.pathReward π t.val ω =
      M.reward t (ω (M.epochCast t)) (π t (historyPrefix t.val (M.epochCast t).isLt ω)).1 +
        M.pathReward π (t.val + 1) ω := by
  classical
  simp only [pathReward]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (N - 1)))
    (fun k ↦ if t.val ≤ k.val then
      M.reward k (ω (M.epochCast k)) (π k (historyPrefix k.val (M.epochCast k).isLt ω)).1 else 0)
    (Finset.mem_univ t)
  simp only [le_rfl, ↓reduceIte] at hsplit
  have htail : ∑ k ∈ Finset.univ.erase t, (if t.val ≤ k.val then
      M.reward k (ω (M.epochCast k)) (π k (historyPrefix k.val (M.epochCast k).isLt ω)).1 else 0) =
      ∑ k : Fin (N - 1), (if t.val + 1 ≤ k.val then
        M.reward k (ω (M.epochCast k)) (π k (historyPrefix k.val (M.epochCast k).isLt ω)).1
        else 0) := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin (N - 1))) _ (Finset.mem_univ t)]
    have hzero : (if t.val + 1 ≤ t.val then
        M.reward t (ω (M.epochCast t)) (π t (historyPrefix t.val (M.epochCast t).isLt ω)).1
        else 0) = 0 := by simp
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : k ≠ t := Finset.ne_of_mem_erase hk
    have hkv : k.val ≠ t.val := fun h ↦ hne (Fin.ext h)
    by_cases h1 : t.val + 1 ≤ k.val
    · have h2 : t.val ≤ k.val := by omega
      simp [h1, h2]
    · have h2 : ¬ t.val ≤ k.val := by omega
      simp [h1, h2]
  rw [← hsplit, htail, add_assoc]

/-- Expected total vector reward `u_t^π(h_t)` for using history policy `π` from epoch `t` onward
given observed state history `h : StateHistory S t.val`. -/
@[expose] def historyExpectedReward (π : M.HistoryPolicy) (t : Fin N) (h : StateHistory S t.val) :
    Fin m → ℝ :=
  ∑ ω : Fin N → S, (M.historyTrajPMF π t h ω).toReal • M.pathReward π t.val ω

/-- Definitional unfolding of `VectorMDP.historyExpectedReward`. -/
lemma historyExpectedReward_def (π : M.HistoryPolicy) (t : Fin N) (h : StateHistory S t.val) :
    M.historyExpectedReward π t h =
      ∑ ω : Fin N → S, (M.historyTrajPMF π t h ω).toReal • M.pathReward π t.val ω := rfl

/-- Bridge to Bochner integration: `historyExpectedReward` equals the expectation (integral) of
`pathReward` against the trajectory probability measure `(M.historyTrajPMF π t h).toMeasure`. -/
theorem historyExpectedReward_eq_integral [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (π : M.HistoryPolicy) (t : Fin N) (h : StateHistory S t.val) :
    M.historyExpectedReward π t h =
      ∫ ω, M.pathReward π t.val ω ∂(M.historyTrajPMF π t h).toMeasure := by
  rw [MeasureTheory.integral_fintype (MeasureTheory.Integrable.of_finite)]
  rw [historyExpectedReward_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [MeasureTheory.Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω)]

/-- Terminal boundary condition for history-dependent expected rewards at `M.lastEpoch`:
`u_N^π(h_N) = R_N(h_N(last))`. -/
@[simp]
theorem historyExpectedReward_lastEpoch (π : M.HistoryPolicy)
    (h : StateHistory S M.lastEpoch.val) :
    M.historyExpectedReward π M.lastEpoch h = M.terminalReward (h (Fin.last M.lastEpoch.val)) := by
  classical
  change ∑ ω : Fin N → S,
      (M.historyTrajPMFAux π (N - 1) (N - 1 - (N - 1)) (padHistory M.lastEpoch h) ω).toReal •
        M.pathReward π (N - 1) ω = _
  rw [Nat.sub_self, historyTrajPMFAux]
  have hsum : (∑ ω : Fin N → S, ((PMF.pure (padHistory M.lastEpoch h)) ω).toReal •
      M.pathReward π (N - 1) ω) = M.pathReward π (N - 1) (padHistory M.lastEpoch h) := by
    rw [Finset.sum_eq_single (padHistory M.lastEpoch h)]
    · simp
    · intro ω _ hne
      simp [PMF.pure_apply, hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hsum, pathReward_last, padHistory_le (t := M.lastEpoch) h le_rfl]
  rfl

/-- Backward recursion for history-dependent expected total rewards at decision epochs. -/
theorem historyExpectedReward_step (π : M.HistoryPolicy) (t : Fin (N - 1))
    (h : StateHistory S t.val) :
    M.historyExpectedReward π (M.epochCast t) h =
      M.reward t (h (Fin.last t.val)) (π t h).1 +
        ∑ j : S, M.transition t (h (Fin.last t.val)) (π t h).1 j •
          M.historyExpectedReward π (M.succEpoch t) (Fin.snoc h j) := by
  classical
  change ∑ ω : Fin N → S,
      (M.historyTrajPMF π (M.epochCast t) h ω).toReal • M.pathReward π t.val ω = _
  rw [historyTrajPMF_step]
  have hbind : ∀ ω : Fin N → S,
      (((M.transitionPMF t (h (Fin.last t.val)) (π t h)).bind
        fun j ↦ M.historyTrajPMF π (M.succEpoch t) (Fin.snoc h j)) ω).toReal =
      ∑ j : S, (M.transitionPMF t (h (Fin.last t.val)) (π t h) j).toReal *
        (M.historyTrajPMF π (M.succEpoch t) (Fin.snoc h j) ω).toReal := by
    intro ω
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun j _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_mul]
  simp_rw [hbind, Finset.sum_smul, ← smul_smul]
  rw [Finset.sum_comm]
  have hinner : ∀ j : S,
      (∑ ω : Fin N → S, (M.transitionPMF t (h (Fin.last t.val)) (π t h) j).toReal •
        ((M.historyTrajPMF π (M.succEpoch t) (Fin.snoc h j) ω).toReal •
          M.pathReward π t.val ω)) =
      M.transition t (h (Fin.last t.val)) (π t h).1 j •
        (M.reward t (h (Fin.last t.val)) (π t h).1 +
          M.historyExpectedReward π (M.succEpoch t) (Fin.snoc h j)) := by
    intro j
    rw [← Finset.smul_sum, transitionPMF_toReal]
    congr 1
    have hsplit : ∀ ω : Fin N → S,
        (M.historyTrajPMF π (M.succEpoch t) (Fin.snoc h j) ω).toReal •
          M.pathReward π t.val ω =
        (M.historyTrajPMF π (M.succEpoch t) (Fin.snoc h j) ω).toReal •
          M.reward t (h (Fin.last t.val)) (π t h).1 +
        (M.historyTrajPMF π (M.succEpoch t) (Fin.snoc h j) ω).toReal •
          M.pathReward π (t.val + 1) ω := by
      intro ω
      by_cases hmem : ω ∈ (M.historyTrajPMF π (M.succEpoch t) (Fin.snoc h j)).support
      · have hpre : ∀ i : Fin N, i.val ≤ t.val + 1 →
            ω i = padHistory (M.succEpoch t) (Fin.snoc h j) i :=
          fun i hi ↦ M.historyTrajPMFAux_support_eq (N - 1 - (t.val + 1)) (t.val + 1) hmem i hi
        have hs : ω (M.epochCast t) = h (Fin.last t.val) := by
          rw [hpre (M.epochCast t) (by dsimp; omega),
            padHistory_le (t := M.succEpoch t) (Fin.snoc h j) (by dsimp; omega)]
          exact Fin.snoc_castSucc (α := fun _ ↦ S) j h (Fin.last t.val)
        have hpr : historyPrefix t.val (M.epochCast t).isLt ω = h := by
          ext i
          have hi' := i.isLt
          rw [historyPrefix_apply, hpre _ (by dsimp; omega),
            padHistory_le (t := M.succEpoch t) (Fin.snoc h j) (by dsimp; omega)]
          exact Fin.snoc_castSucc (α := fun _ ↦ S) j h i
        rw [pathReward_step, hs, hpr, smul_add]
      · simp only [PMF.mem_support_iff, ne_eq, not_not] at hmem
        simp [hmem]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_smul, PMF.sum_toReal_eq_one, one_smul]
  simp_rw [hinner, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    M.transition_sum_one t (h (Fin.last t.val)) (π t h).1 (π t h).2, one_smul]

private lemma historyExpectedReward_congr_tail_aux :
    ∀ (r t₀ : ℕ) (ht₀ : t₀ < N), N - 1 - t₀ = r →
    ∀ {π₁ π₂ : M.HistoryPolicy} {h : StateHistory S t₀},
      (∀ (k : Fin (N - 1)) (_hk : t₀ ≤ k.val) (hk : StateHistory S k.val),
        (∀ i : Fin (t₀ + 1), hk ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ _hk)⟩ = h i) →
        π₁ k hk = π₂ k hk) →
      M.historyExpectedReward π₁ ⟨t₀, ht₀⟩ h = M.historyExpectedReward π₂ ⟨t₀, ht₀⟩ h
  | 0, t₀, ht₀, htr, π₁, π₂, h, _ => by
    have hteq : t₀ = N - 1 := by omega
    subst hteq
    exact (M.historyExpectedReward_lastEpoch π₁ h).trans
      (M.historyExpectedReward_lastEpoch π₂ h).symm
  | r + 1, t₀, ht₀, htr, π₁, π₂, h, hπ => by
    have ht1 : t₀ < N - 1 := by omega
    let t' : Fin (N - 1) := ⟨t₀, ht1⟩
    change M.historyExpectedReward π₁ (M.epochCast t') h =
      M.historyExpectedReward π₂ (M.epochCast t') h
    rw [M.historyExpectedReward_step π₁ t' h, M.historyExpectedReward_step π₂ t' h]
    have hact : π₁ t' h = π₂ t' h := hπ t' le_rfl h (fun _ ↦ rfl)
    rw [hact]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    apply historyExpectedReward_congr_tail_aux r (t₀ + 1) (by omega) (by omega)
    intro k hk h_ext hh
    refine hπ k (by omega) h_ext fun i ↦ ?_
    have hi' := i.isLt
    have h1 := hh ⟨i.val, by omega⟩
    rw [h1]
    exact Fin.snoc_castSucc (α := fun _ ↦ S) j h i

/-- Congruence of `historyExpectedReward` when two policies agree on future decision epochs
starting from `t`. -/
theorem historyExpectedReward_congr_tail (t : Fin N) {π₁ π₂ : M.HistoryPolicy}
    {h : StateHistory S t.val}
    (hπ : ∀ (k : Fin (N - 1)) (_hk : t.val ≤ k.val) (hk : StateHistory S k.val),
      (∀ i : Fin (t.val + 1),
        hk ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ _hk)⟩ = h i) →
      π₁ k hk = π₂ k hk) :
    M.historyExpectedReward π₁ t h = M.historyExpectedReward π₂ t h :=
  M.historyExpectedReward_congr_tail_aux (N - 1 - t.val) t.val t.isLt rfl hπ

/-- Expected total vector reward `u_t^π(s)` for using Markovian policy `π` from epoch `t` onward
starting at state `s : S`. -/
@[expose] def markovExpectedReward (π : M.MarkovPolicy) (t : Fin N) (s : S) : Fin m → ℝ :=
  M.historyExpectedReward (M.toHistoryPolicy π) t (fun _ ↦ s)

/-- Definitional unfolding of `VectorMDP.markovExpectedReward`. -/
lemma markovExpectedReward_def (π : M.MarkovPolicy) (t : Fin N) (s : S) :
    M.markovExpectedReward π t s = M.historyExpectedReward (M.toHistoryPolicy π) t (fun _ ↦ s) :=
  rfl

private lemma historyExpectedReward_toHistoryPolicy_aux :
    ∀ (r t₀ : ℕ) (ht₀ : t₀ < N), N - 1 - t₀ = r →
    ∀ (π : M.MarkovPolicy) (h : StateHistory S t₀),
      M.historyExpectedReward (M.toHistoryPolicy π) ⟨t₀, ht₀⟩ h =
        M.markovExpectedReward π ⟨t₀, ht₀⟩ (h (Fin.last t₀))
  | 0, t₀, ht₀, htr, π, h => by
    have hteq : t₀ = N - 1 := by omega
    subst hteq
    change M.historyExpectedReward (M.toHistoryPolicy π) M.lastEpoch h =
      M.historyExpectedReward (M.toHistoryPolicy π) M.lastEpoch (fun _ ↦ h (Fin.last (N - 1)))
    simp [historyExpectedReward_lastEpoch]
  | r + 1, t₀, ht₀, htr, π, h => by
    have ht1 : t₀ < N - 1 := by omega
    let t' : Fin (N - 1) := ⟨t₀, ht1⟩
    change M.historyExpectedReward (M.toHistoryPolicy π) (M.epochCast t') h =
      M.historyExpectedReward (M.toHistoryPolicy π) (M.epochCast t') (fun _ ↦ h (Fin.last t₀))
    rw [M.historyExpectedReward_step (M.toHistoryPolicy π) t' h,
      M.historyExpectedReward_step (M.toHistoryPolicy π) t' (fun _ ↦ h (Fin.last t₀))]
    simp only [toHistoryPolicy_apply, Fin.last]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have ih1 := historyExpectedReward_toHistoryPolicy_aux r (t₀ + 1) (by omega) (by omega)
      π (Fin.snoc h j)
    have ih2 := historyExpectedReward_toHistoryPolicy_aux r (t₀ + 1) (by omega) (by omega)
      π (Fin.snoc (fun _ ↦ h ⟨t₀, Nat.lt_succ_self t₀⟩) j)
    change M.historyExpectedReward (M.toHistoryPolicy π) ⟨t₀ + 1, by omega⟩ (Fin.snoc h j) =
      M.historyExpectedReward (M.toHistoryPolicy π) ⟨t₀ + 1, by omega⟩
        (Fin.snoc (fun _ ↦ h ⟨t₀, Nat.lt_succ_self t₀⟩) j)
    rw [ih1, ih2]
    simp [Fin.snoc_last]

/-- Under a Markovian policy embedded in `M.HistoryPolicy`, `historyExpectedReward` depends on the
history `h` only through its current state `h (Fin.last t.val)`. -/
theorem historyExpectedReward_toHistoryPolicy (t : Fin N) (π : M.MarkovPolicy)
    (h : StateHistory S t.val) :
    M.historyExpectedReward (M.toHistoryPolicy π) t h =
      M.markovExpectedReward π t (h (Fin.last t.val)) :=
  M.historyExpectedReward_toHistoryPolicy_aux (N - 1 - t.val) t.val t.isLt rfl π h

/-- Terminal boundary condition for Markovian expected rewards at `M.lastEpoch`. -/
@[simp]
theorem markovExpectedReward_lastEpoch (π : M.MarkovPolicy) (s : S) :
    M.markovExpectedReward π M.lastEpoch s = M.terminalReward s := by
  simp [markovExpectedReward_def]

/-- Backward recursion for Markovian expected total rewards at decision epochs. -/
theorem markovExpectedReward_step (π : M.MarkovPolicy) (t : Fin (N - 1)) (s : S) :
    M.markovExpectedReward π (M.epochCast t) s =
      M.reward t s (π t s).1 +
        ∑ j : S, M.transition t s (π t s).1 j • M.markovExpectedReward π (M.succEpoch t) j := by
  rw [markovExpectedReward_def, M.historyExpectedReward_step (M.toHistoryPolicy π) t (fun _ ↦ s)]
  simp only [toHistoryPolicy_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have h := M.historyExpectedReward_toHistoryPolicy (M.succEpoch t) π (Fin.snoc (fun _ ↦ s) j)
  simpa [Fin.snoc_last] using h

/-- Congruence of `markovExpectedReward` when two Markovian policies agree on future decision
epochs starting from `t`. -/
theorem markovExpectedReward_congr_tail (t : Fin N) {π₁ π₂ : M.MarkovPolicy} (s : S)
    (hπ : ∀ k : Fin (N - 1), t.val ≤ k.val → ∀ j : S, π₁ k j = π₂ k j) :
    M.markovExpectedReward π₁ t s = M.markovExpectedReward π₂ t s := by
  rw [markovExpectedReward_def, markovExpectedReward_def]
  refine M.historyExpectedReward_congr_tail t fun k hk_ge hk_hist _ ↦ ?_
  simp [toHistoryPolicy_apply, hπ k hk_ge]

end Expectations

/-! ### Return sets, White's equations, and feasibility properties -/

section WhiteEquations

variable {S A : Type*} {m N : ℕ} [Fintype S] [TopologicalSpace A]
variable (M : VectorMDP S A m N)

/-- Set `V_t(s)` of Markovian policy returns from epoch `t` and state `s`. -/
@[expose] def markovReturnSet (t : Fin N) (s : S) : Set (Fin m → ℝ) :=
  Set.range (fun π : M.MarkovPolicy ↦ M.markovExpectedReward π t s)

/-- Definitional unfolding of `VectorMDP.markovReturnSet`. -/
lemma markovReturnSet_def (t : Fin N) (s : S) :
    M.markovReturnSet t s = Set.range (fun π : M.MarkovPolicy ↦ M.markovExpectedReward π t s) := rfl

/-- Membership characterization for `VectorMDP.markovReturnSet`. -/
@[simp, grind =]
lemma mem_markovReturnSet_iff {t : Fin N} {s : S} {v : Fin m → ℝ} :
    v ∈ M.markovReturnSet t s ↔ ∃ π : M.MarkovPolicy, M.markovExpectedReward π t s = v :=
  Iff.rfl

/-- Set `V'_t(h_t)` of history-dependent policy returns from epoch `t` given history `h`. -/
@[expose] def historyReturnSet (t : Fin N) (h : StateHistory S t.val) : Set (Fin m → ℝ) :=
  Set.range (fun π : M.HistoryPolicy ↦ M.historyExpectedReward π t h)

/-- Definitional unfolding of `VectorMDP.historyReturnSet`. -/
lemma historyReturnSet_def (t : Fin N) (h : StateHistory S t.val) :
    M.historyReturnSet t h =
      Set.range (fun π : M.HistoryPolicy ↦ M.historyExpectedReward π t h) := rfl

/-- Membership characterization for `VectorMDP.historyReturnSet`. -/
@[simp, grind =]
lemma mem_historyReturnSet_iff {t : Fin N} {h : StateHistory S t.val} {v : Fin m → ℝ} :
    v ∈ M.historyReturnSet t h ↔ ∃ π : M.HistoryPolicy, M.historyExpectedReward π t h = v :=
  Iff.rfl

/-- Every Markovian return belongs to the corresponding history-dependent return set. -/
theorem markovReturnSet_subset_historyReturnSet (t : Fin N) (h : StateHistory S t.val) :
    M.markovReturnSet t (h (Fin.last t.val)) ⊆ M.historyReturnSet t h := by
  rintro _ ⟨π, rfl⟩
  exact ⟨M.toHistoryPolicy π, M.historyExpectedReward_toHistoryPolicy t π h⟩

/-- One-step Bellman backup set `⋃_{a ∈ A_s} ({R_t(s, a)} ⊕ ∑_j p_t(j | s, a) U(j))`. -/
@[expose] def whiteBellmanSet (U : S → Set (Fin m → ℝ)) (t : Fin (N - 1)) (s : S) :
    Set (Fin m → ℝ) :=
  {w | ∃ (a : M.availAction s) (v : S → Fin m → ℝ),
    (∀ j, v j ∈ U j) ∧ w = M.reward t s a.1 + ∑ j : S, M.transition t s a.1 j • v j}

/-- Definitional unfolding of `VectorMDP.whiteBellmanSet`. -/
lemma whiteBellmanSet_def (U : S → Set (Fin m → ℝ)) (t : Fin (N - 1)) (s : S) :
    M.whiteBellmanSet U t s = {w | ∃ (a : M.availAction s) (v : S → Fin m → ℝ),
      (∀ j, v j ∈ U j) ∧ w = M.reward t s a.1 + ∑ j : S, M.transition t s a.1 j • v j} := rfl

/-- Membership characterization for `VectorMDP.whiteBellmanSet`. -/
@[simp, grind =]
lemma mem_whiteBellmanSet_iff {U : S → Set (Fin m → ℝ)} {t : Fin (N - 1)} {s : S}
    {w : Fin m → ℝ} :
    w ∈ M.whiteBellmanSet U t s ↔ ∃ (a : M.availAction s) (v : S → Fin m → ℝ),
      (∀ j, v j ∈ U j) ∧ w = M.reward t s a.1 + ∑ j : S, M.transition t s a.1 j • v j := Iff.rfl

/-- Auxiliary recursive solver for White's vector Bellman equations in remaining steps `r`. -/
@[expose] def whiteSetAux : ℕ → ℕ → S → Set (Fin m → ℝ)
  | 0, _, s => {M.terminalReward s}
  | r + 1, t, s =>
    if ht : t < N - 1 then
      Order.maximalElements (M.whiteBellmanSet (whiteSetAux r (t + 1)) ⟨t, ht⟩ s)
    else {M.terminalReward s}

/-- Canonical solution `U_t(s)` to White's vector Bellman equations. -/
@[expose] def whiteSet (t : Fin N) (s : S) : Set (Fin m → ℝ) :=
  M.whiteSetAux (N - 1 - t.val) t.val s

/-- Definitional unfolding of `VectorMDP.whiteSet`. -/
lemma whiteSet_def (t : Fin N) (s : S) :
    M.whiteSet t s = M.whiteSetAux (N - 1 - t.val) t.val s := rfl

/-- Pre-Pareto one-step Markovian Bellman backup set `F_t(s)`. -/
@[expose] def whitePreSet (t : Fin (N - 1)) (s : S) : Set (Fin m → ℝ) :=
  M.whiteBellmanSet (M.whiteSet (M.succEpoch t)) t s

/-- Definitional unfolding of `VectorMDP.whitePreSet`. -/
lemma whitePreSet_def (t : Fin (N - 1)) (s : S) :
    M.whitePreSet t s = M.whiteBellmanSet (M.whiteSet (M.succEpoch t)) t s := rfl

/-- Membership characterization for `VectorMDP.whitePreSet`. -/
@[simp, grind =]
lemma mem_whitePreSet_iff {t : Fin (N - 1)} {s : S} {w : Fin m → ℝ} :
    w ∈ M.whitePreSet t s ↔ ∃ (a : M.availAction s) (v : S → Fin m → ℝ),
      (∀ j, v j ∈ M.whiteSet (M.succEpoch t) j) ∧
        w = M.reward t s a.1 + ∑ j : S, M.transition t s a.1 j • v j := Iff.rfl

/-- Terminal boundary equation for `VectorMDP.whiteSet`. -/
@[simp]
lemma whiteSet_lastEpoch (s : S) :
    M.whiteSet M.lastEpoch s = {M.terminalReward s} := by
  simp [whiteSet, whiteSetAux]

/-- Backward recursion for `VectorMDP.whiteSet` at decision epoch `t : Fin (N - 1)`. -/
lemma whiteSet_epochCast (t : Fin (N - 1)) (s : S) :
    M.whiteSet (M.epochCast t) s = Order.maximalElements (M.whitePreSet t s) := by
  have htr : N - 1 - t.val = (N - 1 - (t.val + 1)) + 1 := by have := t.isLt; omega
  change M.whiteSetAux (N - 1 - t.val) t.val s = _
  rw [htr, whiteSetAux]
  simp only [t.isLt, ↓reduceDIte]
  rfl

/-- Every element of `whiteSet` belongs to `whitePreSet` at decision epochs. -/
lemma whiteSet_subset_whitePreSet (t : Fin (N - 1)) (s : S) :
    M.whiteSet (M.epochCast t) s ⊆ M.whitePreSet t s := by
  rw [whiteSet_epochCast]
  exact fun _ hx ↦ hx.1

/-- Predicate asserting that `U` solves White's system of vector Bellman equations. -/
@[expose] def IsWhiteSolution (U : (t : Fin N) → S → Set (Fin m → ℝ)) : Prop :=
  (∀ s, U M.lastEpoch s = {M.terminalReward s}) ∧
    ∀ (t : Fin (N - 1)) (s : S),
      U (M.epochCast t) s = Order.maximalElements (M.whiteBellmanSet (U (M.succEpoch t)) t s)

/-- Definitional unfolding of `VectorMDP.IsWhiteSolution`. -/
theorem isWhiteSolution_def (U : (t : Fin N) → S → Set (Fin m → ℝ)) :
    M.IsWhiteSolution U =
      ((∀ s, U M.lastEpoch s = {M.terminalReward s}) ∧
        ∀ (t : Fin (N - 1)) (s : S),
          U (M.epochCast t) s =
            Order.maximalElements (M.whiteBellmanSet (U (M.succEpoch t)) t s)) := rfl

/-- Logical characterization of `VectorMDP.IsWhiteSolution`. -/
@[simp, grind =]
lemma isWhiteSolution_iff {U : (t : Fin N) → S → Set (Fin m → ℝ)} :
    M.IsWhiteSolution U ↔
      (∀ s, U M.lastEpoch s = {M.terminalReward s}) ∧
        ∀ (t : Fin (N - 1)) (s : S),
          U (M.epochCast t) s =
            Order.maximalElements (M.whiteBellmanSet (U (M.succEpoch t)) t s) := Iff.rfl

/-- `M.whiteSet` is a solution to White's equations. -/
theorem isWhiteSolution_whiteSet : M.IsWhiteSolution M.whiteSet :=
  ⟨M.whiteSet_lastEpoch, M.whiteSet_epochCast⟩

private lemma isWhiteSolution_eq_aux {U : (t : Fin N) → S → Set (Fin m → ℝ)}
    (hU : M.IsWhiteSolution U) :
    ∀ (r t₀ : ℕ) (ht₀ : t₀ < N), N - 1 - t₀ = r → ∀ s, U ⟨t₀, ht₀⟩ s = M.whiteSet ⟨t₀, ht₀⟩ s
  | 0, t₀, _, htr, s => by
    have hteq : t₀ = N - 1 := by omega
    subst hteq
    exact (hU.1 s).trans (M.whiteSet_lastEpoch s).symm
  | r + 1, t₀, ht₀, htr, s => by
    have ht1 : t₀ < N - 1 := by omega
    let t' : Fin (N - 1) := ⟨t₀, ht1⟩
    change U (M.epochCast t') s = M.whiteSet (M.epochCast t') s
    rw [hU.2 t' s, M.whiteSet_epochCast t' s, whitePreSet]
    have hsucc : U (M.succEpoch t') = M.whiteSet (M.succEpoch t') :=
      funext fun j ↦ isWhiteSolution_eq_aux hU r (t₀ + 1) (by omega) (by omega) j
    rw [hsucc]

/-- Uniqueness of the solution to White's equations: any solution `U` equals `M.whiteSet`. -/
theorem IsWhiteSolution.eq_whiteSet {U : (t : Fin N) → S → Set (Fin m → ℝ)}
    (hU : M.IsWhiteSolution U) : U = M.whiteSet :=
  funext fun t ↦ funext fun s ↦ M.isWhiteSolution_eq_aux hU (N - 1 - t.val) t.val t.isLt rfl s

/-- Markovian backup feasibility predicate (`F_t(s) ⊆ V_t(s)` for all decision epochs `t` and
states `s`). -/
@[expose] def HasPropertyP : Prop :=
  ∀ (t : Fin (N - 1)) (s : S), M.whitePreSet t s ⊆ M.markovReturnSet (M.epochCast t) s

/-- Definitional unfolding of `VectorMDP.HasPropertyP`. -/
theorem hasPropertyP_def :
    M.HasPropertyP =
      ∀ (t : Fin (N - 1)) (s : S), M.whitePreSet t s ⊆ M.markovReturnSet (M.epochCast t) s := rfl

/-- Logical characterization of `VectorMDP.HasPropertyP`. -/
@[simp, grind =]
lemma hasPropertyP_iff :
    M.HasPropertyP ↔
      ∀ (t : Fin (N - 1)) (s : S), M.whitePreSet t s ⊆ M.markovReturnSet (M.epochCast t) s :=
  Iff.rfl

/-- History-dependent one-step Bellman backup operator `F'_t(h_t)`. -/
@[expose]
def historyWhiteBellmanSet {t : Fin (N - 1)} (U' : StateHistory S (t.val + 1) → Set (Fin m → ℝ))
    (h : StateHistory S t.val) : Set (Fin m → ℝ) :=
  {w | ∃ (a : M.availAction (h (Fin.last t.val))) (v : S → Fin m → ℝ),
    (∀ j, v j ∈ U' (Fin.snoc h j)) ∧
      w = M.reward t (h (Fin.last t.val)) a.1 +
        ∑ j : S, M.transition t (h (Fin.last t.val)) a.1 j • v j}

/-- Definitional unfolding of `VectorMDP.historyWhiteBellmanSet`. -/
lemma historyWhiteBellmanSet_def {t : Fin (N - 1)}
    (U' : StateHistory S (t.val + 1) → Set (Fin m → ℝ)) (h : StateHistory S t.val) :
    M.historyWhiteBellmanSet U' h =
      {w | ∃ (a : M.availAction (h (Fin.last t.val))) (v : S → Fin m → ℝ),
        (∀ j, v j ∈ U' (Fin.snoc h j)) ∧
          w = M.reward t (h (Fin.last t.val)) a.1 +
            ∑ j : S, M.transition t (h (Fin.last t.val)) a.1 j • v j} := rfl

/-- Membership characterization for `VectorMDP.historyWhiteBellmanSet`. -/
@[simp, grind =]
lemma mem_historyWhiteBellmanSet_iff {t : Fin (N - 1)}
    {U' : StateHistory S (t.val + 1) → Set (Fin m → ℝ)} {h : StateHistory S t.val}
    {w : Fin m → ℝ} :
    w ∈ M.historyWhiteBellmanSet U' h ↔
      ∃ (a : M.availAction (h (Fin.last t.val))) (v : S → Fin m → ℝ),
        (∀ j, v j ∈ U' (Fin.snoc h j)) ∧
          w = M.reward t (h (Fin.last t.val)) a.1 +
            ∑ j : S, M.transition t (h (Fin.last t.val)) a.1 j • v j := Iff.rfl

/-- Auxiliary recursive solver for history-dependent White equations in remaining steps `r`. -/
@[expose] def historyWhiteSetAux : (r t : ℕ) → StateHistory S t → Set (Fin m → ℝ)
  | 0, t, h => {M.terminalReward (h (Fin.last t))}
  | r + 1, t, h =>
    if ht : t < N - 1 then
      Order.maximalElements
        (M.historyWhiteBellmanSet (t := ⟨t, ht⟩) (historyWhiteSetAux r (t + 1)) h)
    else {M.terminalReward (h (Fin.last t))}

/-- Canonical solution `U'_t(h_t)` to the history-dependent White equations. -/
@[expose] def historyWhiteSet (t : Fin N) (h : StateHistory S t.val) : Set (Fin m → ℝ) :=
  M.historyWhiteSetAux (N - 1 - t.val) t.val h

/-- Definitional unfolding of `VectorMDP.historyWhiteSet`. -/
lemma historyWhiteSet_def (t : Fin N) (h : StateHistory S t.val) :
    M.historyWhiteSet t h = M.historyWhiteSetAux (N - 1 - t.val) t.val h := rfl

/-- History-dependent pre-Pareto backup set `F'_t(h_t)`. -/
@[expose] def historyWhitePreSet (t : Fin (N - 1)) (h : StateHistory S t.val) : Set (Fin m → ℝ) :=
  M.historyWhiteBellmanSet (M.historyWhiteSet (M.succEpoch t)) h

/-- Definitional unfolding of `VectorMDP.historyWhitePreSet`. -/
lemma historyWhitePreSet_def (t : Fin (N - 1)) (h : StateHistory S t.val) :
    M.historyWhitePreSet t h =
      M.historyWhiteBellmanSet (M.historyWhiteSet (M.succEpoch t)) h := rfl

/-- Membership characterization for `VectorMDP.historyWhitePreSet`. -/
@[simp, grind =]
lemma mem_historyWhitePreSet_iff {t : Fin (N - 1)} {h : StateHistory S t.val} {w : Fin m → ℝ} :
    w ∈ M.historyWhitePreSet t h ↔
      ∃ (a : M.availAction (h (Fin.last t.val))) (v : S → Fin m → ℝ),
        (∀ j, v j ∈ M.historyWhiteSet (M.succEpoch t) (Fin.snoc h j)) ∧
          w = M.reward t (h (Fin.last t.val)) a.1 +
            ∑ j : S, M.transition t (h (Fin.last t.val)) a.1 j • v j := Iff.rfl

/-- Terminal boundary equation for `VectorMDP.historyWhiteSet`. -/
@[simp]
lemma historyWhiteSet_lastEpoch (h : StateHistory S M.lastEpoch.val) :
    M.historyWhiteSet M.lastEpoch h = {M.terminalReward (h (Fin.last M.lastEpoch.val))} := by
  simp [historyWhiteSet, historyWhiteSetAux]

/-- Backward recursion for `VectorMDP.historyWhiteSet` at decision epoch `t : Fin (N - 1)`. -/
lemma historyWhiteSet_epochCast (t : Fin (N - 1)) (h : StateHistory S t.val) :
    M.historyWhiteSet (M.epochCast t) h = Order.maximalElements (M.historyWhitePreSet t h) := by
  have htr : N - 1 - t.val = (N - 1 - (t.val + 1)) + 1 := by have := t.isLt; omega
  change M.historyWhiteSetAux (N - 1 - t.val) t.val h = _
  rw [htr, historyWhiteSetAux]
  simp only [t.isLt, ↓reduceDIte]
  rfl

/-- Every element of `historyWhiteSet` belongs to `historyWhitePreSet` at decision epochs. -/
lemma historyWhiteSet_subset_historyWhitePreSet (t : Fin (N - 1)) (h : StateHistory S t.val) :
    M.historyWhiteSet (M.epochCast t) h ⊆ M.historyWhitePreSet t h := by
  rw [historyWhiteSet_epochCast]
  exact fun _ hx ↦ hx.1

/-- Predicate asserting that `U'` solves the history-dependent White equations. -/
@[expose]
def IsHistoryWhiteSolution (U' : (t : Fin N) → StateHistory S t.val → Set (Fin m → ℝ)) : Prop :=
  (∀ h : StateHistory S M.lastEpoch.val,
      U' M.lastEpoch h = {M.terminalReward (h (Fin.last M.lastEpoch.val))}) ∧
    ∀ (t : Fin (N - 1)) (h : StateHistory S t.val),
      U' (M.epochCast t) h =
        Order.maximalElements (M.historyWhiteBellmanSet (U' (M.succEpoch t)) h)

/-- Definitional unfolding of `VectorMDP.IsHistoryWhiteSolution`. -/
theorem isHistoryWhiteSolution_def (U' : (t : Fin N) → StateHistory S t.val → Set (Fin m → ℝ)) :
    M.IsHistoryWhiteSolution U' =
      ((∀ h : StateHistory S M.lastEpoch.val,
          U' M.lastEpoch h = {M.terminalReward (h (Fin.last M.lastEpoch.val))}) ∧
        ∀ (t : Fin (N - 1)) (h : StateHistory S t.val),
          U' (M.epochCast t) h =
            Order.maximalElements (M.historyWhiteBellmanSet (U' (M.succEpoch t)) h)) := rfl

/-- Logical characterization of `VectorMDP.IsHistoryWhiteSolution`. -/
@[simp, grind =]
lemma isHistoryWhiteSolution_iff
    {U' : (t : Fin N) → StateHistory S t.val → Set (Fin m → ℝ)} :
    M.IsHistoryWhiteSolution U' ↔
      (∀ h : StateHistory S M.lastEpoch.val,
          U' M.lastEpoch h = {M.terminalReward (h (Fin.last M.lastEpoch.val))}) ∧
        ∀ (t : Fin (N - 1)) (h : StateHistory S t.val),
          U' (M.epochCast t) h =
            Order.maximalElements (M.historyWhiteBellmanSet (U' (M.succEpoch t)) h) := Iff.rfl

/-- `M.historyWhiteSet` solves the history-dependent White equations. -/
theorem isHistoryWhiteSolution_historyWhiteSet : M.IsHistoryWhiteSolution M.historyWhiteSet :=
  ⟨M.historyWhiteSet_lastEpoch, M.historyWhiteSet_epochCast⟩

private lemma isHistoryWhiteSolution_eq_aux
    {U' : (t : Fin N) → StateHistory S t.val → Set (Fin m → ℝ)}
    (hU' : M.IsHistoryWhiteSolution U') :
    ∀ (r t₀ : ℕ) (ht₀ : t₀ < N), N - 1 - t₀ = r →
      ∀ h : StateHistory S t₀, U' ⟨t₀, ht₀⟩ h = M.historyWhiteSet ⟨t₀, ht₀⟩ h
  | 0, t₀, _, htr, h => by
    have hteq : t₀ = N - 1 := by omega
    subst hteq
    exact (hU'.1 h).trans (M.historyWhiteSet_lastEpoch h).symm
  | r + 1, t₀, ht₀, htr, h => by
    have ht1 : t₀ < N - 1 := by omega
    let t' : Fin (N - 1) := ⟨t₀, ht1⟩
    change U' (M.epochCast t') h = M.historyWhiteSet (M.epochCast t') h
    rw [hU'.2 t' h, M.historyWhiteSet_epochCast t' h, historyWhitePreSet]
    have hsucc : U' (M.succEpoch t') = M.historyWhiteSet (M.succEpoch t') :=
      funext fun h1 ↦ isHistoryWhiteSolution_eq_aux hU' r (t₀ + 1) (by omega) (by omega) h1
    rw [hsucc]

/-- Uniqueness of the solution to the history-dependent White equations. -/
theorem IsHistoryWhiteSolution.eq_historyWhiteSet
    {U' : (t : Fin N) → StateHistory S t.val → Set (Fin m → ℝ)}
    (hU' : M.IsHistoryWhiteSolution U') : U' = M.historyWhiteSet :=
  funext fun t ↦ funext fun h ↦
    M.isHistoryWhiteSolution_eq_aux hU' (N - 1 - t.val) t.val t.isLt rfl h

/-- History-dependent backup feasibility predicate (`F'_t(h_t) ⊆ V'_t(h_t)` for all `t` and
`h_t`). -/
@[expose] def HasPropertyP' : Prop :=
  ∀ (t : Fin (N - 1)) (h : StateHistory S t.val),
    M.historyWhitePreSet t h ⊆ M.historyReturnSet (M.epochCast t) h

/-- Definitional unfolding of `VectorMDP.HasPropertyP'`. -/
theorem hasPropertyP'_def :
    M.HasPropertyP' =
      ∀ (t : Fin (N - 1)) (h : StateHistory S t.val),
        M.historyWhitePreSet t h ⊆ M.historyReturnSet (M.epochCast t) h := rfl

/-- Logical characterization of `VectorMDP.HasPropertyP'`. -/
@[simp, grind =]
lemma hasPropertyP'_iff :
    M.HasPropertyP' ↔
      ∀ (t : Fin (N - 1)) (h : StateHistory S t.val),
        M.historyWhitePreSet t h ⊆ M.historyReturnSet (M.epochCast t) h := Iff.rfl

end WhiteEquations

end VectorMDP

end Papers.arxiv_2306_16937
