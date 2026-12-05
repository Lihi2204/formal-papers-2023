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

public import Mathlib.Data.PNat.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Wireless Semantic-Aware Transmission Scheduling Model

Formalizes Section II of Chen, Liu, Quevedo, Li, and Vucetic (`arXiv:2305.13706v1`):
- Scheduling actions `SchedulingAction N M` (`\label{eq:action}`, `\label{eq: action constraint}`),
  their equivalence with channel-to-device injections `(Fin M ↪ Fin N)`, and canonical
  existence when `M ≤ N`.
- Age-of-Information (AoI) states `AoIState N` (`Fin N → ℕ+`), quantized channel state matrices
  `ChannelState N M hHat`, and joint MDP states `SchedulingState N M hHat`.
- Block-fading channel environments `ChannelEnvironment N M hHat` with monotone packet drop
  probabilities and `independentChannelPMF` (`\label{eq:q}`).
- AoI and state transition kernels `aoiTransitionPMF` and `stateTransitionPMF`
  (`\label{eq:tau}`, `\label{eq: transition p}`, `\label{eq: transition p 2}`), product
  factorization (`\label{eq: transition tau}`), and one-device expectation splitting
  (`\label{eq: Q n -n}`).
- Positive non-decreasing semantic cost functions `SemanticCost N` and immediate rewards.

## Main declarations

- `Papers.«arxiv-2305.13706».SchedulingAction`, `Papers.«arxiv-2305.13706».actionEquivEmbedding`,
  `Papers.«arxiv-2305.13706».canonicalAction`,
  `Papers.«arxiv-2305.13706».SchedulingAction.ofIndicatorSum`.
- `Papers.«arxiv-2305.13706».AoIState`, `Papers.«arxiv-2305.13706».nextAoI`,
  `Papers.«arxiv-2305.13706».ChannelState`, `Papers.«arxiv-2305.13706».SchedulingState`.
- `Papers.«arxiv-2305.13706».ChannelEnvironment`, `Papers.«arxiv-2305.13706».independentChannelPMF`,
  `Papers.«arxiv-2305.13706».stateTransitionPMF`.
- `Papers.«arxiv-2305.13706».SemanticCost`, `Papers.«arxiv-2305.13706».SemanticCost.totalCost`,
  `Papers.«arxiv-2305.13706».SemanticCost.reward`.

## Source correspondence

`main.tex` (`arXiv:2305.13706v1`), Section II (`\label{sec: sys}`):
- `\label{eq:action}`, `\label{eq: action constraint}` — `SchedulingAction`,
  `SchedulingAction.indicator_channel_sum_le_one`, `SchedulingAction.indicator_device_sum_eq_one`,
  `SchedulingAction.channel_card_eq_one_iff_indicator_sum`,
  `SchedulingAction.exists_schedulingAction_iff_indicator_sum`.
- `\label{eq:q}` — `independentChannelPMF`, `independentChannelPMF_marginal`.
- `\label{eq:tau}` — `nextAoI`, `deviceAoITransProb`.
- `\label{eq: transition p}`, `\label{eq: transition p 2}` — `stateTransitionPMF_apply`,
  `aoiTransitionPMF_apply_eq_prod`.
-/

@[expose] public section

namespace Papers.arxiv_2305_13706

open Finset
open scoped BigOperators ENNReal NNReal

/-! ### 1. Scheduling actions and channel assignment constraints -/

section Actions

/-- A valid transmission scheduling action for `N` devices over `M` channels: each device `n`
is assigned either `0` (not scheduled) or `m.succ` (scheduled to channel `m`), with each channel
assigned to exactly one device (`\label{eq:action}`, `\label{eq: action constraint}`). -/
@[ext]
structure SchedulingAction (N M : ℕ) where
  /-- Per-device channel assignment (`0` if unscheduled, `m.succ` if scheduled to channel `m`). -/
  toFun : Fin N → Fin (M + 1)
  /-- Each channel `m` is assigned to exactly one device. -/
  channel_card_eq_one : ∀ m : Fin M, (Finset.univ.filter fun n ↦ toFun n = m.succ).card = 1

namespace SchedulingAction

variable {N M : ℕ}

instance instFunLike : FunLike (SchedulingAction N M) (Fin N) (Fin (M + 1)) where
  coe a := a.toFun
  coe_injective a b h := by
    cases a
    cases b
    congr

@[simp]
lemma coe_mk (f : Fin N → Fin (M + 1))
    (hf : ∀ m : Fin M, (Finset.univ.filter fun n ↦ f n = m.succ).card = 1) (n : Fin N) :
    (⟨f, hf⟩ : SchedulingAction N M) n = f n := rfl

lemma toFun_eq_coe (a : SchedulingAction N M) : a.toFun = a := rfl

instance instDecidableEq : DecidableEq (SchedulingAction N M) :=
  fun a b ↦ decidable_of_iff (a.toFun = b.toFun) ⟨fun h ↦ SchedulingAction.ext h, congrArg toFun⟩

instance instFintype : Fintype (SchedulingAction N M) :=
  Fintype.ofEquiv
    {f : Fin N → Fin (M + 1) // ∀ m : Fin M, (Finset.univ.filter fun n ↦ f n = m.succ).card = 1}
    { toFun := fun f ↦ ⟨f.1, f.2⟩
      invFun := fun a ↦ ⟨a.toFun, a.channel_card_eq_one⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Every channel `m : Fin M` has a unique device assigned to it under `a`. -/
theorem existsUnique_device (a : SchedulingAction N M) (m : Fin M) :
    ∃! n : Fin N, a n = m.succ := by
  have hcard : (Finset.univ.filter fun n ↦ a n = m.succ).card = 1 := a.channel_card_eq_one m
  obtain ⟨n, hn⟩ := Finset.card_eq_one.mp hcard
  refine ⟨n, ?_, fun k hk ↦ ?_⟩
  · have hmem : n ∈ Finset.univ.filter (fun k ↦ a k = m.succ) := by
      rw [hn]
      exact Finset.mem_singleton_self n
    exact (Finset.mem_filter.mp hmem).2
  · have hmem : k ∈ Finset.univ.filter (fun j ↦ a j = m.succ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    rw [hn, Finset.mem_singleton] at hmem
    exact hmem

/-- The unique device scheduled to channel `m` under action `a`. -/
noncomputable def assignedDevice (a : SchedulingAction N M) (m : Fin M) : Fin N :=
  (a.existsUnique_device m).choose

/-- Definitional equation for `SchedulingAction.assignedDevice`. -/
lemma assignedDevice_def (a : SchedulingAction N M) (m : Fin M) :
    a.assignedDevice m = (a.existsUnique_device m).choose := rfl

@[simp, grind =]
theorem apply_assignedDevice (a : SchedulingAction N M) (m : Fin M) :
    a (a.assignedDevice m) = m.succ :=
  (a.existsUnique_device m).choose_spec.1

@[simp]
theorem assignedDevice_eq_iff (a : SchedulingAction N M) (m : Fin M) (n : Fin N) :
    a.assignedDevice m = n ↔ a n = m.succ := by
  constructor
  · rintro rfl
    exact a.apply_assignedDevice m
  · intro hn
    exact ((a.existsUnique_device m).choose_spec.2 n hn).symm

theorem eq_of_apply_eq_succ {a : SchedulingAction N M} {n₁ n₂ : Fin N} {m : Fin M}
    (h₁ : a n₁ = m.succ) (h₂ : a n₂ = m.succ) : n₁ = n₂ :=
  ((a.assignedDevice_eq_iff m n₁).mpr h₁).symm.trans ((a.assignedDevice_eq_iff m n₂).mpr h₂)

/-- First action constraint of `\label{eq: action constraint}`: each device `n` is scheduled to at
most one channel. -/
theorem indicator_channel_sum_le_one (a : SchedulingAction N M) (n : Fin N) :
    (∑ m : Fin M, if a n = m.succ then (1 : ℝ) else 0) ≤ 1 := by
  classical
  have hsum : (∑ m : Fin M, if a n = m.succ then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun m : Fin M ↦ a n = m.succ).card : ℝ) := by
    simp
  rw [hsum]
  norm_cast
  by_cases h0 : a n = 0
  · have hfilt : (Finset.univ.filter fun m : Fin M ↦ a n = m.succ) = ∅ := by
      ext m
      simp [h0, Ne.symm (Fin.succ_ne_zero m)]
    rw [hfilt, Finset.card_empty]
    exact Nat.zero_le 1
  · obtain ⟨m₀, hm₀⟩ := Fin.exists_succ_eq.mpr h0
    have hfilt : (Finset.univ.filter fun m : Fin M ↦ a n = m.succ) = {m₀} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ← hm₀,
        Fin.succ_inj]
      exact eq_comm
    rw [hfilt, Finset.card_singleton]

/-- Second action constraint of `\label{eq: action constraint}`: each channel `m` is assigned to
exactly one device. -/
theorem indicator_device_sum_eq_one (a : SchedulingAction N M) (m : Fin M) :
    (∑ n : Fin N, if a n = m.succ then (1 : ℝ) else 0) = 1 := by
  classical
  have hsum : (∑ n : Fin N, if a n = m.succ then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun n : Fin N ↦ a n = m.succ).card : ℝ) := by
    simp
  have hcard : (Finset.univ.filter fun n : Fin N ↦ a n = m.succ).card = 1 := by
    simpa only [← toFun_eq_coe] using a.channel_card_eq_one m
  rw [hsum, hcard]
  norm_num

/-- Equivalence between `SchedulingAction N M` and injective channel-to-device assignments
`Fin M ↪ Fin N`. -/
noncomputable def actionEquivEmbedding : SchedulingAction N M ≃ (Fin M ↪ Fin N) where
  toFun a :=
    ⟨a.assignedDevice, fun m₁ m₂ hm ↦ by
      have h1 : a (a.assignedDevice m₁) = m₁.succ := a.apply_assignedDevice m₁
      have h2 : a (a.assignedDevice m₂) = m₂.succ := a.apply_assignedDevice m₂
      rw [hm] at h1
      exact Fin.succ_inj.mp (h1.symm.trans h2)⟩
  invFun f :=
    { toFun := fun n ↦ by
        classical
        exact if h : ∃ m : Fin M, f m = n then h.choose.succ else 0
      channel_card_eq_one := fun m ↦ by
        classical
        have hfilt : (Finset.univ.filter fun n : Fin N ↦
            (if h : ∃ m' : Fin M, f m' = n then h.choose.succ else 0) = m.succ) = {f m} := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hn
            split_ifs at hn with h
            · have hm' : h.choose = m := Fin.succ_inj.mp hn
              rw [← hm', h.choose_spec]
            · exact (Fin.succ_ne_zero m hn.symm).elim
          · rintro rfl
            split_ifs with h
            · have hm' : h.choose = m := f.injective h.choose_spec
              rw [hm']
            · exact (h ⟨m, rfl⟩).elim
        rw [hfilt, Finset.card_singleton] }
  left_inv a := by
    apply DFunLike.coe_injective
    funext n
    classical
    dsimp only [coe_mk]
    split_ifs with h
    · exact ((a.assignedDevice_eq_iff h.choose n).mp h.choose_spec).symm
    · by_contra hne
      obtain ⟨m, hm⟩ := Fin.exists_succ_eq.mpr (Ne.symm hne)
      exact h ⟨m, (a.assignedDevice_eq_iff m n).mpr hm.symm⟩
  right_inv f := by
    apply Function.Embedding.ext
    intro m
    classical
    dsimp only [Function.Embedding.coeFn_mk]
    refine (assignedDevice_eq_iff _ m (f m)).mpr ?_
    change (if h : ∃ m' : Fin M, f m' = f m then h.choose.succ else 0) = m.succ
    split_ifs with h
    · rw [f.injective h.choose_spec]
    · exact (h ⟨m, rfl⟩).elim

/-- Canonical scheduling action assigning channel `m` to device `m` when `M ≤ N`. -/
def canonicalAction (N M : ℕ) (hMN : M ≤ N) : SchedulingAction N M where
  toFun n := if h : n.1 < M then ⟨n.1 + 1, by omega⟩ else 0
  channel_card_eq_one m := by
    have hfilt : (Finset.univ.filter fun n : Fin N ↦
        (if h : n.1 < M then (⟨n.1 + 1, by omega⟩ : Fin (M + 1)) else 0) = m.succ) =
        {⟨m.1, lt_of_lt_of_le m.2 hMN⟩} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      split_ifs with hn
      · constructor
        · intro hEq
          have hval : n.1 + 1 = m.1 + 1 := by
            simpa only [Fin.val_succ] using congrArg Fin.val hEq
          exact Fin.ext (Nat.succ_inj.mp hval)
        · intro hEq
          subst hEq
          rfl
      · constructor
        · intro hEq
          exact absurd hEq (Fin.succ_ne_zero m).symm
        · intro hEq
          exfalso
          have : n.1 = m.1 := congrArg Fin.val hEq
          exact hn (this ▸ m.2)
    rw [hfilt, Finset.card_singleton]

lemma nonempty_of_le (hMN : M ≤ N) : Nonempty (SchedulingAction N M) :=
  ⟨canonicalAction N M hMN⟩

/-- Equivalence between the channel cardinality condition and the indicator-sum constraint
(`\label{eq: action constraint}`). -/
theorem channel_card_eq_one_iff_indicator_sum {N M : ℕ} (f : Fin N → Fin (M + 1)) (m : Fin M) :
    (Finset.univ.filter fun n ↦ f n = m.succ).card = 1 ↔
      (∑ n : Fin N, if f n = m.succ then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_boole, Nat.cast_eq_one]

/-- Construct a `SchedulingAction N M` from a function satisfying the channel indicator-sum
constraint (`\label{eq: action constraint}`). -/
def ofIndicatorSum {N M : ℕ} (f : Fin N → Fin (M + 1))
    (hf : ∀ m : Fin M, (∑ n : Fin N, if f n = m.succ then (1 : ℝ) else 0) = 1) :
    SchedulingAction N M where
  toFun := f
  channel_card_eq_one m := (channel_card_eq_one_iff_indicator_sum f m).mpr (hf m)

/-- Exact equivalence between valid `SchedulingAction N M` assignments and the indicator-sum
constraints of Eq. (2) (`\label{eq: action constraint}`). -/
theorem exists_schedulingAction_iff_indicator_sum {N M : ℕ} (f : Fin N → Fin (M + 1)) :
    (∃ a : SchedulingAction N M, ⇑a = f) ↔
      (∀ n : Fin N, (∑ m : Fin M, if f n = m.succ then (1 : ℝ) else 0) ≤ 1) ∧
        (∀ m : Fin M, (∑ n : Fin N, if f n = m.succ then (1 : ℝ) else 0) = 1) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.indicator_channel_sum_le_one, a.indicator_device_sum_eq_one⟩
  · rintro ⟨_, hm⟩
    exact ⟨ofIndicatorSum f hm, rfl⟩

/-- Existence of a valid scheduling action when `M < N` (`\label{sec: sys}`). -/
lemma nonempty_of_lt {N M : ℕ} (hMN : M < N) : Nonempty (SchedulingAction N M) :=
  nonempty_of_le hMN.le

/-- Sharpness of `M ≤ N`: if `N < M`, no valid scheduling action exists. -/
theorem isEmpty_of_lt {N M : ℕ} (hNM : N < M) : IsEmpty (SchedulingAction N M) := by
  rw [← Fintype.card_eq_zero_iff, Fintype.card_congr (actionEquivEmbedding (N := N) (M := M)),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  exact Nat.descFactorial_of_lt hNM

/-- Cardinality of valid scheduling actions equals the falling factorial `Nat.descFactorial N M`.
-/
theorem card_eq_descFactorial (N M : ℕ) :
    Fintype.card (SchedulingAction N M) = Nat.descFactorial N M := by
  rw [Fintype.card_congr (actionEquivEmbedding (N := N) (M := M)), Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin]

end SchedulingAction

end Actions

/-! ### 2. AoI states, channel states, and transition probabilities -/

section StatesAndTransitions

/-- AoI vector `\bm{\tau} \in \{1, 2, \dots\}^N` represented via positive naturals. -/
abbrev AoIState (N : ℕ) := Fin N → ℕ+

/-- Channel state matrix `\mathbf{H} \in \{1, \dots, \hat{h}\}^{N \times M}`. -/
abbrev ChannelState (N M hHat : ℕ) := Fin N → Fin M → Fin hHat

/-- Joint MDP state `\mathbf{s} = (\bm{\tau}, \mathbf{H})`. -/
abbrev SchedulingState (N M hHat : ℕ) := AoIState N × ChannelState N M hHat

/-- Replace device `n`'s AoI coordinate by `τn'`. -/
def updateAoI {N : ℕ} (τ : AoIState N) (n : Fin N) (τn' : ℕ+) : AoIState N :=
  Function.update τ n τn'

lemma updateAoI_def {N : ℕ} (τ : AoIState N) (n : Fin N) (τn' : ℕ+) :
    updateAoI τ n τn' = Function.update τ n τn' := rfl

@[simp, grind =]
lemma updateAoI_self {N : ℕ} (τ : AoIState N) (n : Fin N) (τn' : ℕ+) :
    updateAoI τ n τn' n = τn' := by
  rw [updateAoI_def, Function.update_self]

@[simp]
lemma updateAoI_of_ne {N : ℕ} (τ : AoIState N) {n k : Fin N} (hk : k ≠ n) (τn' : ℕ+) :
    updateAoI τ n τn' k = τ k := by
  rw [updateAoI_def, Function.update_of_ne hk]

@[simp]
lemma updateAoI_same {N : ℕ} (τ : AoIState N) (n : Fin N) :
    updateAoI τ n (τ n) = τ := by
  rw [updateAoI_def, Function.update_eq_self]

@[simp]
lemma updateAoI_updateAoI_self {N : ℕ} (τ : AoIState N) (n : Fin N) (a b : ℕ+) :
    updateAoI (updateAoI τ n a) n b = updateAoI τ n b := by
  ext k
  by_cases hk : k = n
  · subst hk; simp
  · simp [hk]

lemma updateAoI_le_updateAoI {N : ℕ} (τ : AoIState N) (n : Fin N) {a b : ℕ+} (hab : a ≤ b) :
    updateAoI τ n a ≤ updateAoI τ n b := by
  intro k
  by_cases hk : k = n
  · subst hk
    simp [hab]
  · simp [hk]

lemma le_updateAoI {N : ℕ} (τ : AoIState N) (n : Fin N) {τn' : ℕ+} (h : τ n ≤ τn') :
    τ ≤ updateAoI τ n τn' := by
  simpa only [updateAoI_same] using updateAoI_le_updateAoI τ n h

/-- Replace channel entry `(n, m)` of `H` by `h'`. -/
def updateChannel {N M hHat : ℕ} (H : ChannelState N M hHat) (n : Fin N) (m : Fin M)
    (h' : Fin hHat) : ChannelState N M hHat :=
  Function.update H n (Function.update (H n) m h')

lemma updateChannel_def {N M hHat : ℕ} (H : ChannelState N M hHat) (n : Fin N) (m : Fin M)
    (h' : Fin hHat) :
    updateChannel H n m h' = Function.update H n (Function.update (H n) m h') := rfl

@[simp, grind =]
lemma updateChannel_self {N M hHat : ℕ} (H : ChannelState N M hHat) (n : Fin N) (m : Fin M)
    (h' : Fin hHat) : updateChannel H n m h' n m = h' := by
  simp [updateChannel_def]

@[simp]
lemma updateChannel_of_ne_row {N M hHat : ℕ} (H : ChannelState N M hHat) {n k : Fin N}
    (hk : k ≠ n) (m : Fin M) (h' : Fin hHat) : updateChannel H n m h' k = H k := by
  simp [updateChannel_def, hk]

@[simp]
lemma updateChannel_of_ne_col {N M hHat : ℕ} (H : ChannelState N M hHat) (n : Fin N) {m j : Fin M}
    (hj : j ≠ m) (h' : Fin hHat) : updateChannel H n m h' n j = H n j := by
  simp [updateChannel_def, hj]

@[simp]
lemma updateChannel_same {N M hHat : ℕ} (H : ChannelState N M hHat) (n : Fin N) (m : Fin M) :
    updateChannel H n m (H n m) = H := by
  ext k j
  by_cases hk : k = n
  · subst hk
    by_cases hj : j = m
    · subst hj; simp
    · simp [hj]
  · simp [hk]

/-- Next AoI vector given current AoI `τ` and Boolean reception indicators `rx` (`\label{eq:tau}`).
-/
def nextAoI {N : ℕ} (τ : AoIState N) (rx : Fin N → Bool) : AoIState N :=
  fun n ↦ if rx n then 1 else τ n + 1

lemma nextAoI_def {N : ℕ} (τ : AoIState N) (rx : Fin N → Bool) :
    nextAoI τ rx = fun n ↦ if rx n then 1 else τ n + 1 := rfl

@[simp, grind =]
lemma nextAoI_apply {N : ℕ} (τ : AoIState N) (rx : Fin N → Bool) (n : Fin N) :
    nextAoI τ rx n = if rx n then 1 else τ n + 1 := rfl

theorem nextAoI_mono {N : ℕ} {τ τ' : AoIState N} (hτ : τ ≤ τ') (rx : Fin N → Bool) :
    nextAoI τ rx ≤ nextAoI τ' rx := by
  intro n
  by_cases h : rx n
  · simp [h]
  · simp only [nextAoI_apply, h, Bool.false_eq_true, ↓reduceIte]
    exact add_le_add_left (hτ n) 1

lemma nextAoI_update_true {N : ℕ} (τ : AoIState N) (rx : Fin N → Bool) (n : Fin N) :
    nextAoI τ (Function.update rx n true) = updateAoI (nextAoI τ rx) n 1 := by
  ext k
  by_cases hk : k = n
  · subst hk; simp
  · simp [hk]

lemma nextAoI_update_false {N : ℕ} (τ : AoIState N) (rx : Fin N → Bool) (n : Fin N) :
    nextAoI τ (Function.update rx n false) = updateAoI (nextAoI τ rx) n (τ n + 1) := by
  ext k
  by_cases hk : k = n
  · subst hk; simp
  · simp [hk]

lemma independentChannelPMF_sum_eq_one {N M hHat : ℕ}
    (q : Fin N → Fin M → PMF (Fin hHat)) :
    (∑ H : ChannelState N M hHat, ∏ n : Fin N, ∏ m : Fin M, q n m (H n m)) = 1 := by
  classical
  have hrow : ∀ n : Fin N,
      (∑ hRow : Fin M → Fin hHat, ∏ m : Fin M, q n m (hRow m)) = 1 := fun n ↦ by
    rw [← Fintype.prod_sum (fun m j ↦ q n m j)]
    refine Finset.prod_eq_one fun m _ ↦ ?_
    simpa using (q n m).tsum_coe
  have hfull : (∑ H : ChannelState N M hHat, ∏ n : Fin N, ∏ m : Fin M, q n m (H n m)) =
      ∏ n : Fin N, ∑ hRow : Fin M → Fin hHat, ∏ m : Fin M, q n m (hRow m) := by
    let f : Fin N → (Fin M → Fin hHat) → ℝ≥0∞ := fun n hRow ↦ ∏ m : Fin M, q n m (hRow m)
    exact (Fintype.prod_sum f).symm
  rw [hfull]
  exact Finset.prod_eq_one fun n _ ↦ hrow n

/-- Independent channel matrix PMF constructed from per-link marginals `q^{(n,m)}`
(`\label{eq:q}`). -/
noncomputable def independentChannelPMF {N M hHat : ℕ}
    (q : Fin N → Fin M → PMF (Fin hHat)) : PMF (ChannelState N M hHat) :=
  PMF.ofFintype (fun H ↦ ∏ n : Fin N, ∏ m : Fin M, q n m (H n m))
    (independentChannelPMF_sum_eq_one q)

lemma independentChannelPMF_def {N M hHat : ℕ} (q : Fin N → Fin M → PMF (Fin hHat)) :
    ⇑(independentChannelPMF q) = fun H ↦ ∏ n : Fin N, ∏ m : Fin M, q n m (H n m) := rfl

@[simp, grind =]
lemma independentChannelPMF_apply {N M hHat : ℕ} (q : Fin N → Fin M → PMF (Fin hHat))
    (H : ChannelState N M hHat) :
    independentChannelPMF q H = ∏ n : Fin N, ∏ m : Fin M, q n m (H n m) := rfl

/-- Marginal distribution of link `(n, m)` under `independentChannelPMF q` equals `q n m`
(`\label{eq:q}`). -/
theorem independentChannelPMF_marginal {N M hHat : ℕ} (q : Fin N → Fin M → PMF (Fin hHat))
    (n : Fin N) (m : Fin M) :
    (independentChannelPMF q).map (fun H ↦ H n m) = q n m := by
  classical
  ext j
  rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) (fun _ h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [independentChannelPMF_apply]
  let e : ChannelState N M hHat ≃
      (Fin hHat × ({p : Fin N × Fin M // p ≠ (n, m)} → Fin hHat)) :=
    { toFun := fun H ↦ (H n m, fun p ↦ H p.1.1 p.1.2)
      invFun := fun ⟨val, rest⟩ i k ↦
        if h : (i, k) = (n, m) then val else rest ⟨(i, k), h⟩
      left_inv := fun H ↦ by
        ext i k
        by_cases h : (i, k) = (n, m)
        · cases h; simp
        · simp [h]
      right_inv := fun ⟨val, rest⟩ ↦ by
        ext p
        · simp
        · simp [p.2] }
  have hprod : ∀ H : ChannelState N M hHat,
      (∏ i : Fin N, ∏ k : Fin M, q i k (H i k)) =
      ∏ p : Fin N × Fin M, q p.1 p.2 (H p.1 p.2) :=
    fun H ↦ (Fintype.prod_prod_type' (fun i k ↦ q i k (H i k))).symm
  simp_rw [hprod]
  rw [Fintype.sum_equiv e _ (fun ⟨val, rest⟩ ↦
    if j = val then q n m val * ∏ p : {p : Fin N × Fin M // p ≠ (n, m)},
      q p.1.1 p.1.2 (rest p) else 0) (fun H ↦ by
    dsimp only [e, Equiv.coe_fn_mk]
    split_ifs with h
    · rw [← Fintype.prod_eq_mul_prod_subtype_ne (fun p : Fin N × Fin M ↦ q p.1 p.2 (H p.1 p.2))
        (n, m)]
    · rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j (fun val _ hne ↦ by simp [hne.symm])
    (fun hmem ↦ (hmem (Finset.mem_univ j)).elim)]
  simp only [↓reduceIte, ← Finset.mul_sum]
  have hrest : (∑ rest : {p : Fin N × Fin M // p ≠ (n, m)} → Fin hHat,
      ∏ p : {p : Fin N × Fin M // p ≠ (n, m)}, q p.1.1 p.1.2 (rest p)) = 1 := by
    rw [← Fintype.prod_sum (fun (p : {p : Fin N × Fin M // p ≠ (n, m)}) (v : Fin hHat) ↦
      q p.1.1 p.1.2 v)]
    exact Finset.prod_eq_one fun p _ ↦ by simpa using (q p.1.1 p.1.2).tsum_coe
  rw [hrest, mul_one]

/-- Wireless block-fading channel environment with `N` devices, `M` channels, and `hHat`
quantized channel levels (`\label{sec: sys}`). -/
@[ext]
structure ChannelEnvironment (N M hHat : ℕ) where
  /-- Stationary i.i.d. distribution `\Pr(\mathbf{H}^+)` of the next channel matrix. -/
  channelPMF : PMF (ChannelState N M hHat)
  /-- Packet drop probability `p_{n,m}(h)` at channel level `h`. -/
  dropProb : Fin N → Fin M → Fin hHat → ℝ
  /-- Packet drop probabilities are nonnegative. -/
  dropProb_nonneg : ∀ n m h, 0 ≤ dropProb n m h
  /-- Packet drop probabilities are at most `1`. -/
  dropProb_le_one : ∀ n m h, dropProb n m h ≤ 1
  /-- Higher channel state leads to a larger (non-smaller) packet drop probability. -/
  dropProb_mono : ∀ n m, Monotone (dropProb n m)

namespace ChannelEnvironment

/-- Construct a `ChannelEnvironment` from independent per-link channel state distributions
`q^{(n,m)}` (`\label{eq:q}`) and monotone packet drop probabilities. -/
noncomputable def ofIndependent {N M hHat : ℕ} (q : Fin N → Fin M → PMF (Fin hHat))
    (dropProb : Fin N → Fin M → Fin hHat → ℝ)
    (dropProb_nonneg : ∀ n m h, 0 ≤ dropProb n m h)
    (dropProb_le_one : ∀ n m h, dropProb n m h ≤ 1)
    (dropProb_mono : ∀ n m, Monotone (dropProb n m)) : ChannelEnvironment N M hHat where
  channelPMF := independentChannelPMF q
  dropProb := dropProb
  dropProb_nonneg := dropProb_nonneg
  dropProb_le_one := dropProb_le_one
  dropProb_mono := dropProb_mono

@[simp]
lemma ofIndependent_channelPMF {N M hHat : ℕ} (q : Fin N → Fin M → PMF (Fin hHat))
    (dropProb : Fin N → Fin M → Fin hHat → ℝ)
    (dropProb_nonneg : ∀ n m h, 0 ≤ dropProb n m h)
    (dropProb_le_one : ∀ n m h, dropProb n m h ≤ 1)
    (dropProb_mono : ∀ n m, Monotone (dropProb n m)) :
    (ofIndependent q dropProb dropProb_nonneg dropProb_le_one dropProb_mono).channelPMF =
      independentChannelPMF q := rfl

@[simp]
lemma ofIndependent_dropProb {N M hHat : ℕ} (q : Fin N → Fin M → PMF (Fin hHat))
    (dropProb : Fin N → Fin M → Fin hHat → ℝ)
    (dropProb_nonneg : ∀ n m h, 0 ≤ dropProb n m h)
    (dropProb_le_one : ∀ n m h, dropProb n m h ≤ 1)
    (dropProb_mono : ∀ n m, Monotone (dropProb n m)) :
    (ofIndependent q dropProb dropProb_nonneg dropProb_le_one dropProb_mono).dropProb =
      dropProb := rfl

variable {N M hHat : ℕ} (env : ChannelEnvironment N M hHat)

/-- Packet drop probability of device `n` under channel state `H` and action coordinate `a_n`:
`1` if unscheduled (`a_n = 0`), and `env.dropProb n m (H n m)` if `a_n = m.succ`. -/
def deviceDropProb (H : ChannelState N M hHat) (n : Fin N) (a_n : Fin (M + 1)) : ℝ :=
  Fin.cases 1 (fun m ↦ env.dropProb n m (H n m)) a_n

lemma deviceDropProb_def (H : ChannelState N M hHat) (n : Fin N) (a_n : Fin (M + 1)) :
    env.deviceDropProb H n a_n = Fin.cases 1 (fun m ↦ env.dropProb n m (H n m)) a_n := rfl

@[simp, grind =]
lemma deviceDropProb_zero (H : ChannelState N M hHat) (n : Fin N) :
    env.deviceDropProb H n 0 = 1 := rfl

@[simp, grind =]
lemma deviceDropProb_succ (H : ChannelState N M hHat) (n : Fin N) (m : Fin M) :
    env.deviceDropProb H n m.succ = env.dropProb n m (H n m) := rfl

lemma deviceDropProb_nonneg (H : ChannelState N M hHat) (n : Fin N) (a_n : Fin (M + 1)) :
    0 ≤ env.deviceDropProb H n a_n := by
  cases a_n using Fin.cases with
  | zero => simp
  | succ m => simpa using env.dropProb_nonneg n m (H n m)

lemma deviceDropProb_le_one (H : ChannelState N M hHat) (n : Fin N) (a_n : Fin (M + 1)) :
    env.deviceDropProb H n a_n ≤ 1 := by
  cases a_n using Fin.cases with
  | zero => simp
  | succ m => simpa using env.dropProb_le_one n m (H n m)

lemma deviceDropProb_updateChannel_ne {H : ChannelState N M hHat} {n k : Fin N}
    {m : Fin M} {h' : Fin hHat} {a_k : Fin (M + 1)} (hdiff : k ≠ n ∨ a_k ≠ m.succ) :
    env.deviceDropProb (updateChannel H n m h') k a_k = env.deviceDropProb H k a_k := by
  cases a_k using Fin.cases with
  | zero => simp
  | succ j =>
    simp only [deviceDropProb_succ]
    rcases hdiff with hkn | hjm
    · rw [updateChannel_of_ne_row H hkn]
    · by_cases hkn : k = n
      · subst hkn
        have hjn : j ≠ m := fun h ↦ hjm (congrArg Fin.succ h)
        rw [updateChannel_of_ne_col H k hjn]
      · rw [updateChannel_of_ne_row H hkn]

/-- Per-device Bernoulli reception weight in `ℝ≥0∞` for `b : Bool` (`true` = received). -/
noncomputable def deviceReceptionProb (H : ChannelState N M hHat) (n : Fin N)
    (a_n : Fin (M + 1)) (b : Bool) : ℝ≥0∞ :=
  if b then ENNReal.ofReal (1 - env.deviceDropProb H n a_n)
  else ENNReal.ofReal (env.deviceDropProb H n a_n)

lemma deviceReceptionProb_def (H : ChannelState N M hHat) (n : Fin N) (a_n : Fin (M + 1))
    (b : Bool) :
    env.deviceReceptionProb H n a_n b =
      if b then ENNReal.ofReal (1 - env.deviceDropProb H n a_n)
      else ENNReal.ofReal (env.deviceDropProb H n a_n) := rfl

@[simp, grind =]
lemma deviceReceptionProb_true (H : ChannelState N M hHat) (n : Fin N) (a_n : Fin (M + 1)) :
    env.deviceReceptionProb H n a_n true = ENNReal.ofReal (1 - env.deviceDropProb H n a_n) := rfl

@[simp, grind =]
lemma deviceReceptionProb_false (H : ChannelState N M hHat) (n : Fin N) (a_n : Fin (M + 1)) :
    env.deviceReceptionProb H n a_n false = ENNReal.ofReal (env.deviceDropProb H n a_n) := rfl

lemma deviceReceptionProb_true_add_false (H : ChannelState N M hHat) (n : Fin N)
    (a_n : Fin (M + 1)) :
    env.deviceReceptionProb H n a_n true + env.deviceReceptionProb H n a_n false = 1 := by
  have h0 : 0 ≤ env.deviceDropProb H n a_n := env.deviceDropProb_nonneg H n a_n
  have h1 : 0 ≤ 1 - env.deviceDropProb H n a_n := sub_nonneg.mpr (env.deviceDropProb_le_one H n a_n)
  rw [deviceReceptionProb_true, deviceReceptionProb_false, ← ENNReal.ofReal_add h1 h0]
  simp

lemma deviceReceptionProb_ne_top (H : ChannelState N M hHat) (n : Fin N) (a_n : Fin (M + 1))
    (b : Bool) : env.deviceReceptionProb H n a_n b ≠ ⊤ := by
  cases b <;> simp

lemma deviceReceptionProb_toReal_true (H : ChannelState N M hHat) (n : Fin N)
    (a_n : Fin (M + 1)) :
    (env.deviceReceptionProb H n a_n true).toReal = 1 - env.deviceDropProb H n a_n :=
  ENNReal.toReal_ofReal (sub_nonneg.mpr (env.deviceDropProb_le_one H n a_n))

lemma deviceReceptionProb_toReal_false (H : ChannelState N M hHat) (n : Fin N)
    (a_n : Fin (M + 1)) :
    (env.deviceReceptionProb H n a_n false).toReal = env.deviceDropProb H n a_n :=
  ENNReal.toReal_ofReal (env.deviceDropProb_nonneg H n a_n)

lemma receptionPMF_sum_eq_one (H : ChannelState N M hHat) (a : SchedulingAction N M) :
    (∑ rx : Fin N → Bool, ∏ n : Fin N, env.deviceReceptionProb H n (a n) (rx n)) = 1 := by
  rw [← Fintype.prod_sum (fun n b ↦ env.deviceReceptionProb H n (a n) b)]
  refine Finset.prod_eq_one fun n _ ↦ ?_
  simpa [Fintype.sum_bool] using env.deviceReceptionProb_true_add_false H n (a n)

/-- Joint reception PMF over `Fin N → Bool` given channel matrix `H` and action `a`. -/
noncomputable def receptionPMF (H : ChannelState N M hHat) (a : SchedulingAction N M) :
    PMF (Fin N → Bool) :=
  PMF.ofFintype (fun rx ↦ ∏ n : Fin N, env.deviceReceptionProb H n (a n) (rx n))
    (env.receptionPMF_sum_eq_one H a)

lemma receptionPMF_def (H : ChannelState N M hHat) (a : SchedulingAction N M) :
    env.receptionPMF H a =
      PMF.ofFintype (fun rx ↦ ∏ n : Fin N, env.deviceReceptionProb H n (a n) (rx n))
        (env.receptionPMF_sum_eq_one H a) := rfl

@[simp, grind =]
lemma receptionPMF_apply (H : ChannelState N M hHat) (a : SchedulingAction N M)
    (rx : Fin N → Bool) :
    env.receptionPMF H a rx = ∏ n : Fin N, env.deviceReceptionProb H n (a n) (rx n) := rfl

/-- AoI transition PMF `\Pr(\bm{\tau}^+ \mid \bm{\tau}, \mathbf{H}, \mathbf{a})`
(`\label{eq: transition p 2}`). -/
noncomputable def aoiTransitionPMF (τ : AoIState N) (H : ChannelState N M hHat)
    (a : SchedulingAction N M) : PMF (AoIState N) :=
  (env.receptionPMF H a).map (nextAoI τ)

lemma aoiTransitionPMF_def (τ : AoIState N) (H : ChannelState N M hHat)
    (a : SchedulingAction N M) :
    env.aoiTransitionPMF τ H a = (env.receptionPMF H a).map (nextAoI τ) := rfl

/-- Single-device AoI transition probability matching the four cases of
`\label{eq: transition p 2}`. -/
noncomputable def deviceAoITransProb (τn : ℕ+) (H : ChannelState N M hHat) (n : Fin N)
    (a_n : Fin (M + 1)) (τn' : ℕ+) : ℝ≥0∞ :=
  Fin.cases
    (if τn' = τn + 1 then 1 else 0)
    (fun m ↦ if τn' = 1 then ENNReal.ofReal (1 - env.dropProb n m (H n m))
      else if τn' = τn + 1 then ENNReal.ofReal (env.dropProb n m (H n m)) else 0)
    a_n

lemma deviceAoITransProb_def (τn : ℕ+) (H : ChannelState N M hHat) (n : Fin N)
    (a_n : Fin (M + 1)) (τn' : ℕ+) :
    env.deviceAoITransProb τn H n a_n τn' =
      Fin.cases
        (if τn' = τn + 1 then 1 else 0)
        (fun m ↦ if τn' = 1 then ENNReal.ofReal (1 - env.dropProb n m (H n m))
          else if τn' = τn + 1 then ENNReal.ofReal (env.dropProb n m (H n m)) else 0)
        a_n := rfl

private lemma sum_bool_deviceReceptionProb_eq_deviceAoITransProb (τn : ℕ+)
    (H : ChannelState N M hHat) (n : Fin N) (a_n : Fin (M + 1)) (τn' : ℕ+) :
    (∑ b : Bool, if τn' = (if b then (1 : ℕ+) else τn + 1) then
      env.deviceReceptionProb H n a_n b else 0) = env.deviceAoITransProb τn H n a_n τn' := by
  have hne : (1 : ℕ+) ≠ τn + 1 := by
    intro h
    have hval := congrArg PNat.val h
    simp only [PNat.val_ofNat, PNat.add_coe] at hval
    have : 1 ≤ τn.val := τn.2
    omega
  rw [Fintype.sum_bool]
  cases a_n using Fin.cases with
  | zero =>
    simp only [deviceAoITransProb_def, Fin.cases_zero, deviceReceptionProb_true,
      deviceReceptionProb_false, deviceDropProb_zero, sub_self, ENNReal.ofReal_zero,
      ENNReal.ofReal_one, ↓reduceIte, Bool.false_eq_true]
    split_ifs <;> simp
  | succ m =>
    simp only [deviceAoITransProb_def, Fin.cases_succ, deviceReceptionProb_true,
      deviceReceptionProb_false, deviceDropProb_succ, ↓reduceIte, Bool.false_eq_true]
    by_cases h1 : τn' = 1
    · subst h1
      simp [hne]
    · by_cases h2 : τn' = τn + 1
      · subst h2
        simp [hne.symm]
      · simp [h1, h2]

/-- Product factorization of the AoI transition probability (`\label{eq: transition p 2}`,
`\label{eq: transition tau}`). -/
theorem aoiTransitionPMF_apply_eq_prod (τ : AoIState N) (H : ChannelState N M hHat)
    (a : SchedulingAction N M) (τ' : AoIState N) :
    env.aoiTransitionPMF τ H a τ' =
      ∏ n : Fin N, env.deviceAoITransProb (τ n) H n (a n) (τ' n) := by
  classical
  rw [aoiTransitionPMF_def, PMF.map_apply,
    tsum_eq_sum (s := Finset.univ) (fun _ h ↦ (h (Finset.mem_univ _)).elim)]
  have hprod_if : ∀ rx : Fin N → Bool,
      (if τ' = nextAoI τ rx then env.receptionPMF H a rx else 0) =
      ∏ n : Fin N, (if τ' n = (if rx n then (1 : ℕ+) else τ n + 1) then
        env.deviceReceptionProb H n (a n) (rx n) else 0) := by
    intro rx
    rw [receptionPMF_apply]
    by_cases h : τ' = nextAoI τ rx
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      have hn : τ' n = if rx n then 1 else τ n + 1 := congrFun h n
      rw [ite_eq_left_of_eq_true _ _ (eq_true hn)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      have hne : ∃ n : Fin N, τ' n ≠ if rx n then 1 else τ n + 1 := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      obtain ⟨n₀, hn₀⟩ := hne
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ n₀)
        (ite_eq_right_of_eq_false _ _ (eq_false hn₀))
  trans ∑ rx : Fin N → Bool, ∏ n : Fin N,
      (if τ' n = (if rx n then (1 : ℕ+) else τ n + 1) then
        env.deviceReceptionProb H n (a n) (rx n) else 0)
  · refine Finset.sum_congr rfl fun rx _ ↦ ?_
    convert hprod_if rx
  · rw [← Fintype.prod_sum (fun n (b : Bool) ↦
      if τ' n = (if b then (1 : ℕ+) else τ n + 1) then
        env.deviceReceptionProb H n (a n) b else 0)]
    exact Finset.prod_congr rfl fun n _ ↦
      env.sum_bool_deviceReceptionProb_eq_deviceAoITransProb (τ n) H n (a n) (τ' n)

/-- Joint MDP state transition PMF `\Pr(\mathbf{s}^+ \mid \mathbf{s}, \mathbf{a})`
(`\label{eq: transition p}`). -/
noncomputable def stateTransitionPMF (s : SchedulingState N M hHat)
    (a : SchedulingAction N M) : PMF (SchedulingState N M hHat) :=
  (env.aoiTransitionPMF s.1 s.2 a).bind fun τ' ↦ env.channelPMF.map fun H' ↦ (τ', H')

lemma stateTransitionPMF_def (s : SchedulingState N M hHat) (a : SchedulingAction N M) :
    env.stateTransitionPMF s a =
      (env.aoiTransitionPMF s.1 s.2 a).bind fun τ' ↦ env.channelPMF.map fun H' ↦ (τ', H') :=
  rfl

/-- Product formula `\Pr(\mathbf{s}^+ \mid \mathbf{s}, \mathbf{a}) =
\Pr(\bm{\tau}^+ \mid \bm{\tau}, \mathbf{H}, \mathbf{a}) \Pr(\mathbf{H}^+)`
(`\label{eq: transition p}`). -/
@[simp, grind =]
theorem stateTransitionPMF_apply (s s' : SchedulingState N M hHat) (a : SchedulingAction N M) :
    env.stateTransitionPMF s a s' = env.aoiTransitionPMF s.1 s.2 a s'.1 * env.channelPMF s'.2 := by
  classical
  rw [stateTransitionPMF_def, PMF.bind_apply]
  have hsingle : ∀ τ' : AoIState N,
      env.aoiTransitionPMF s.1 s.2 a τ' * (env.channelPMF.map fun H' ↦ (τ', H')) s' =
      if τ' = s'.1 then env.aoiTransitionPMF s.1 s.2 a s'.1 * env.channelPMF s'.2 else 0 := by
    intro τ'
    by_cases hτ : τ' = s'.1
    · subst hτ
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), PMF.map_apply]
      congr 1
      rw [tsum_eq_single s'.2]
      · simp
      · intro H' hH'
        simp [Prod.ext_iff, hH'.symm]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hτ)]
      have h0 : (env.channelPMF.map fun H' ↦ (τ', H')) s' = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro H'
        have hne : s' ≠ (τ', H') := fun h ↦ hτ (congrArg Prod.fst h).symm
        simp [hne]
      rw [h0, mul_zero]
  simp_rw [hsingle, tsum_ite_eq]

/-- Finite-sum formula for expectations in `ℝ≥0∞` under `stateTransitionPMF`. -/
theorem tsum_stateTransitionPMF_mul (τ : AoIState N) (H : ChannelState N M hHat)
    (a : SchedulingAction N M) (f : SchedulingState N M hHat → ℝ≥0∞) :
    (∑' s', env.stateTransitionPMF (τ, H) a s' * f s') =
      ∑ rx : Fin N → Bool, ∑ H' : ChannelState N M hHat,
        env.receptionPMF H a rx * env.channelPMF H' * f (nextAoI τ rx, H') := by
  have hbind : env.stateTransitionPMF (τ, H) a =
      (env.receptionPMF H a).bind fun rx ↦ env.channelPMF.map fun H' ↦ (nextAoI τ rx, H') := by
    rw [stateTransitionPMF_def, aoiTransitionPMF_def, PMF.bind_map]
    rfl
  rw [hbind]
  have hstep1 : (∑' s', ((env.receptionPMF H a).bind
      fun rx ↦ env.channelPMF.map fun H' ↦ (nextAoI τ rx, H')) s' * f s') =
      ∑' s', ∑' rx, env.receptionPMF H a rx *
        (env.channelPMF.map fun H' ↦ (nextAoI τ rx, H')) s' * f s' := by
    refine tsum_congr fun s' ↦ ?_
    rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [hstep1, tsum_comm,
    tsum_eq_sum (s := Finset.univ) (fun _ h ↦ (h (Finset.mem_univ _)).elim)]
  refine Finset.sum_congr rfl fun rx _ ↦ ?_
  have hinner : (∑' s', env.receptionPMF H a rx *
      (env.channelPMF.map fun H' ↦ (nextAoI τ rx, H')) s' * f s') =
      ∑' H', env.receptionPMF H a rx * env.channelPMF H' * f (nextAoI τ rx, H') := by
    have hmap : ∀ s', env.receptionPMF H a rx *
        (env.channelPMF.map fun H' ↦ (nextAoI τ rx, H')) s' * f s' =
        ∑' H', env.receptionPMF H a rx *
          (if s' = (nextAoI τ rx, H') then env.channelPMF H' * f (nextAoI τ rx, H') else 0) := by
      intro s'
      rw [PMF.map_apply, mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun H' ↦ ?_
      split_ifs with hs
      · subst hs; ring
      · simp
    simp_rw [hmap]
    rw [tsum_comm]
    refine tsum_congr fun H' ↦ ?_
    simp_rw [ENNReal.tsum_mul_left]
    rw [tsum_ite_eq, mul_assoc]
  rw [hinner, tsum_eq_sum (s := Finset.univ) (fun _ h ↦ (h (Finset.mem_univ _)).elim)]

/-- Real-valued expectation under `stateTransitionPMF` expressed as a finite sum over reception
outcomes and next channel states. -/
noncomputable def stateExpectation (s : SchedulingState N M hHat) (a : SchedulingAction N M)
    (f : SchedulingState N M hHat → ℝ) : ℝ :=
  ∑ rx : Fin N → Bool, ∑ H' : ChannelState N M hHat,
    (env.receptionPMF s.2 a rx).toReal * (env.channelPMF H').toReal * f (nextAoI s.1 rx, H')

lemma stateExpectation_def (s : SchedulingState N M hHat) (a : SchedulingAction N M)
    (f : SchedulingState N M hHat → ℝ) :
    env.stateExpectation s a f =
      ∑ rx : Fin N → Bool, ∑ H' : ChannelState N M hHat,
        (env.receptionPMF s.2 a rx).toReal * (env.channelPMF H').toReal *
          f (nextAoI s.1 rx, H') := rfl

theorem stateExpectation_eq_tsum (s : SchedulingState N M hHat) (a : SchedulingAction N M)
    {f : SchedulingState N M hHat → ℝ} (hf_nonneg : ∀ s', 0 ≤ f s') :
    env.stateExpectation s a f =
      (∑' s', env.stateTransitionPMF s a s' * ENNReal.ofReal (f s')).toReal := by
  have htsum := env.tsum_stateTransitionPMF_mul s.1 s.2 a (fun s' ↦ ENNReal.ofReal (f s'))
  rw [htsum, stateExpectation_def]
  rw [ENNReal.toReal_sum (fun rx _ ↦ ENNReal.sum_ne_top.mpr fun H' _ ↦
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun rx _ ↦ ?_
  rw [ENNReal.toReal_sum (fun H' _ ↦
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun H' _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf_nonneg _)]

/-- Equivalence splitting `Fin N → Bool` at coordinate `n` into `Bool × ({k // k ≠ n} → Bool)`. -/
private def rxSplitEquiv (N : ℕ) (n : Fin N) :
    (Fin N → Bool) ≃ Bool × ({k : Fin N // k ≠ n} → Bool) where
  toFun rx := (rx n, fun k ↦ rx k.1)
  invFun p k := if h : k = n then p.1 else p.2 ⟨k, h⟩
  left_inv rx := funext fun k ↦ by
    by_cases h : k = n
    · subst h; simp
    · simp [h]
  right_inv p := by
    ext k
    · simp
    · simp [k.2]

/-- Rest-of-devices reception weight `∏_{k ≠ n} \Pr(rx_k \mid H_k, a_k)`. -/
noncomputable def restReceptionWeight (H : ChannelState N M hHat) (a : SchedulingAction N M)
    (n : Fin N) (rxRest : {k : Fin N // k ≠ n} → Bool) : ℝ≥0∞ :=
  ∏ k : {k : Fin N // k ≠ n}, env.deviceReceptionProb H k.1 (a k.1) (rxRest k)

lemma restReceptionWeight_ne_top (H : ChannelState N M hHat) (a : SchedulingAction N M)
    (n : Fin N) (rxRest : {k : Fin N // k ≠ n} → Bool) :
    env.restReceptionWeight H a n rxRest ≠ ⊤ :=
  ENNReal.prod_ne_top fun k _ ↦ env.deviceReceptionProb_ne_top H k.1 (a k.1) (rxRest k)

lemma restReceptionWeight_updateChannel (H : ChannelState N M hHat) (a : SchedulingAction N M)
    (n : Fin N) (m : Fin M) (h' : Fin hHat) (rxRest : {k : Fin N // k ≠ n} → Bool) :
    env.restReceptionWeight (updateChannel H n m h') a n rxRest =
      env.restReceptionWeight H a n rxRest := by
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [deviceReceptionProb_def, deviceReceptionProb_def,
    env.deviceDropProb_updateChannel_ne (Or.inl k.2)]

/-- Expected value over all devices except `n` and over `H^+` when device `n`'s next AoI is
fixed to `τn'`. -/
noncomputable def restExpectationENN (τ : AoIState N) (H : ChannelState N M hHat)
    (a : SchedulingAction N M) (n : Fin N) (τn' : ℕ+)
    (f : SchedulingState N M hHat → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ rxRest : {k : Fin N // k ≠ n} → Bool, ∑ H' : ChannelState N M hHat,
    env.restReceptionWeight H a n rxRest * env.channelPMF H' *
      f (updateAoI (nextAoI τ (fun k ↦ if h : k = n then false else rxRest ⟨k, h⟩)) n τn', H')

private lemma nextAoI_rxSplit_true (τ : AoIState N) (n : Fin N)
    (rxRest : {k : Fin N // k ≠ n} → Bool) :
    nextAoI τ ((rxSplitEquiv N n).symm (true, rxRest)) =
      updateAoI (nextAoI τ (fun k ↦ if h : k = n then false else rxRest ⟨k, h⟩)) n 1 := by
  ext k
  by_cases hk : k = n
  · subst hk
    simp [rxSplitEquiv]
  · simp [rxSplitEquiv, hk]

private lemma nextAoI_rxSplit_false (τ : AoIState N) (n : Fin N)
    (rxRest : {k : Fin N // k ≠ n} → Bool) :
    nextAoI τ ((rxSplitEquiv N n).symm (false, rxRest)) =
      updateAoI (nextAoI τ (fun k ↦ if h : k = n then false else rxRest ⟨k, h⟩)) n (τ n + 1) := by
  ext k
  by_cases hk : k = n
  · subst hk
    simp [rxSplitEquiv]
  · simp [rxSplitEquiv, hk]

/-- One-device splitting of one-step expectation in `ℝ≥0∞` (`\label{eq: Q n -n}`). -/
theorem tsum_stateTransitionPMF_split (τ : AoIState N) (H : ChannelState N M hHat)
    (a : SchedulingAction N M) (n : Fin N) (f : SchedulingState N M hHat → ℝ≥0∞) :
    (∑' s', env.stateTransitionPMF (τ, H) a s' * f s') =
      env.deviceReceptionProb H n (a n) true * env.restExpectationENN τ H a n 1 f +
        env.deviceReceptionProb H n (a n) false *
          env.restExpectationENN τ H a n (τ n + 1) f := by
  rw [env.tsum_stateTransitionPMF_mul τ H a f]
  have hsplit : ∀ rx : Fin N → Bool,
      env.receptionPMF H a rx =
      env.deviceReceptionProb H n (a n) (rx n) *
        env.restReceptionWeight H a n (fun k ↦ rx k.1) := by
    intro rx
    rw [receptionPMF_apply, restReceptionWeight,
      ← Fintype.prod_eq_mul_prod_subtype_ne
        (fun k : Fin N ↦ env.deviceReceptionProb H k (a k) (rx k)) n]
  rw [← Fintype.sum_equiv (rxSplitEquiv N n).symm
    (fun p ↦ ∑ H' : ChannelState N M hHat,
      env.receptionPMF H a ((rxSplitEquiv N n).symm p) * env.channelPMF H' *
        f (nextAoI τ ((rxSplitEquiv N n).symm p), H'))
    (fun rx ↦ ∑ H' : ChannelState N M hHat,
      env.receptionPMF H a rx * env.channelPMF H' * f (nextAoI τ rx, H'))
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  congr 1
  · simp_rw [hsplit, rxSplitEquiv, Equiv.coe_fn_symm_mk]
    simp only [↓reduceDIte]
    rw [restExpectationENN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun rxRest _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun H' _ ↦ ?_
    have hrest : (fun k : {k : Fin N // k ≠ n} ↦
        if h : k.1 = n then true else rxRest ⟨k.1, h⟩) = rxRest :=
      funext fun k ↦ by simp [k.2]
    have hnext : nextAoI τ (fun k ↦ if h : k = n then true else rxRest ⟨k, h⟩) =
        updateAoI (nextAoI τ (fun k ↦ if h : k = n then false else rxRest ⟨k, h⟩)) n 1 := by
      simpa [rxSplitEquiv] using nextAoI_rxSplit_true τ n rxRest
    rw [hrest, hnext]
    simp only [mul_assoc]
  · simp_rw [hsplit, rxSplitEquiv, Equiv.coe_fn_symm_mk]
    simp only [↓reduceDIte]
    rw [restExpectationENN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun rxRest _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun H' _ ↦ ?_
    have hrest : (fun k : {k : Fin N // k ≠ n} ↦
        if h : k.1 = n then false else rxRest ⟨k.1, h⟩) = rxRest :=
      funext fun k ↦ by simp [k.2]
    have hnext : nextAoI τ (fun k ↦ if h : k = n then false else rxRest ⟨k, h⟩) =
        updateAoI (nextAoI τ (fun k ↦ if h : k = n then false else rxRest ⟨k, h⟩)) n (τ n + 1) := by
      simpa [rxSplitEquiv] using nextAoI_rxSplit_false τ n rxRest
    rw [hrest, ← hnext]
    simp only [mul_assoc]

/-- Real-valued counterpart of `restExpectationENN`. -/
noncomputable def restExpectation (τ : AoIState N) (H : ChannelState N M hHat)
    (a : SchedulingAction N M) (n : Fin N) (τn' : ℕ+)
    (f : SchedulingState N M hHat → ℝ) : ℝ :=
  ∑ rxRest : {k : Fin N // k ≠ n} → Bool, ∑ H' : ChannelState N M hHat,
    (env.restReceptionWeight H a n rxRest).toReal * (env.channelPMF H').toReal *
      f (updateAoI (nextAoI τ (fun k ↦ if h : k = n then false else rxRest ⟨k, h⟩)) n τn', H')

theorem restExpectation_updateChannel (τ : AoIState N) (H : ChannelState N M hHat)
    (a : SchedulingAction N M) (n : Fin N) (m : Fin M) (h' : Fin hHat) (τn' : ℕ+)
    (f : SchedulingState N M hHat → ℝ) :
    env.restExpectation τ (updateChannel H n m h') a n τn' f =
      env.restExpectation τ H a n τn' f := by
  simp only [restExpectation, env.restReceptionWeight_updateChannel]

/-- One-device splitting of real-valued `stateExpectation` (`\label{eq: Q n -n}`). -/
theorem stateExpectation_split (τ : AoIState N) (H : ChannelState N M hHat)
    (a : SchedulingAction N M) (n : Fin N) (f : SchedulingState N M hHat → ℝ) :
    env.stateExpectation (τ, H) a f =
      (1 - env.deviceDropProb H n (a n)) * env.restExpectation τ H a n 1 f +
        env.deviceDropProb H n (a n) * env.restExpectation τ H a n (τ n + 1) f := by
  rw [stateExpectation_def]
  have hsplit : ∀ rx : Fin N → Bool,
      (env.receptionPMF H a rx).toReal =
      (env.deviceReceptionProb H n (a n) (rx n)).toReal *
        (env.restReceptionWeight H a n (fun k ↦ rx k.1)).toReal := by
    intro rx
    rw [receptionPMF_apply, restReceptionWeight,
      Fintype.prod_eq_mul_prod_subtype_ne
        (fun k : Fin N ↦ env.deviceReceptionProb H k (a k) (rx k)) n,
      ENNReal.toReal_mul]
  rw [← Fintype.sum_equiv (rxSplitEquiv N n).symm
    (fun p ↦ ∑ H' : ChannelState N M hHat,
      (env.receptionPMF H a ((rxSplitEquiv N n).symm p)).toReal * (env.channelPMF H').toReal *
        f (nextAoI τ ((rxSplitEquiv N n).symm p), H'))
    (fun rx ↦ ∑ H' : ChannelState N M hHat,
      (env.receptionPMF H a rx).toReal * (env.channelPMF H').toReal * f (nextAoI τ rx, H'))
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  congr 1
  · simp_rw [hsplit, rxSplitEquiv, Equiv.coe_fn_symm_mk]
    simp only [↓reduceDIte, env.deviceReceptionProb_toReal_true]
    rw [restExpectation, Finset.mul_sum]
    refine Finset.sum_congr rfl fun rxRest _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun H' _ ↦ ?_
    have hrest : (fun k : {k : Fin N // k ≠ n} ↦
        if h : k.1 = n then true else rxRest ⟨k.1, h⟩) = rxRest :=
      funext fun k ↦ by simp [k.2]
    have hnext : nextAoI τ (fun k ↦ if h : k = n then true else rxRest ⟨k, h⟩) =
        updateAoI (nextAoI τ (fun k ↦ if h : k = n then false else rxRest ⟨k, h⟩)) n 1 := by
      simpa [rxSplitEquiv] using nextAoI_rxSplit_true τ n rxRest
    rw [hrest, hnext]
    ring
  · simp_rw [hsplit, rxSplitEquiv, Equiv.coe_fn_symm_mk]
    simp only [↓reduceDIte, env.deviceReceptionProb_toReal_false]
    rw [restExpectation, Finset.mul_sum]
    refine Finset.sum_congr rfl fun rxRest _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun H' _ ↦ ?_
    have hrest : (fun k : {k : Fin N // k ≠ n} ↦
        if h : k.1 = n then false else rxRest ⟨k.1, h⟩) = rxRest :=
      funext fun k ↦ by simp [k.2]
    have hnext : nextAoI τ (fun k ↦ if h : k = n then false else rxRest ⟨k, h⟩) =
        updateAoI (nextAoI τ (fun k ↦ if h : k = n then false else rxRest ⟨k, h⟩)) n (τ n + 1) := by
      simpa [rxSplitEquiv] using nextAoI_rxSplit_false τ n rxRest
    rw [hrest, ← hnext]
    ring

/-- When `a n ≠ m.succ`, `stateExpectation` is invariant under replacing `H n m` by `h'`. -/
theorem stateExpectation_updateChannel_of_ne {τ : AoIState N} {H : ChannelState N M hHat}
    {a : SchedulingAction N M} {n : Fin N} {m : Fin M} (hne : a n ≠ m.succ) (h' : Fin hHat)
    (f : SchedulingState N M hHat → ℝ) :
    env.stateExpectation (τ, updateChannel H n m h') a f = env.stateExpectation (τ, H) a f := by
  rw [env.stateExpectation_split τ (updateChannel H n m h') a n f,
    env.stateExpectation_split τ H a n f,
    env.deviceDropProb_updateChannel_ne (Or.inr hne),
    env.restExpectation_updateChannel, env.restExpectation_updateChannel]

end ChannelEnvironment

end StatesAndTransitions

/-! ### 3. Semantic cost functions and rewards -/

section CostAndReward

/-- Positive non-decreasing semantic cost family `g_n(\tau)` for `N` devices (Section II-B). -/
@[ext]
structure SemanticCost (N : ℕ) where
  /-- Per-device cost function `g_n : ℕ+ → ℝ`. -/
  cost : Fin N → ℕ+ → ℝ
  /-- Positivity `g_n(\tau) > 0` for all `n` and `\tau`. -/
  cost_pos : ∀ n τ, 0 < cost n τ
  /-- Monotonicity `g_n(\tau) ≤ g_n(\tau')` for `\tau ≤ \tau'`. -/
  cost_mono : ∀ n, Monotone (cost n)

namespace SemanticCost

variable {N M hHat : ℕ} (c : SemanticCost N)

/-- Total one-step semantic cost `\sum_{n=1}^N g_n(\tau_n)`. -/
def totalCost (τ : AoIState N) : ℝ :=
  ∑ n : Fin N, c.cost n (τ n)

lemma totalCost_def (τ : AoIState N) : c.totalCost τ = ∑ n : Fin N, c.cost n (τ n) := rfl

lemma totalCost_nonneg (τ : AoIState N) : 0 ≤ c.totalCost τ :=
  Finset.sum_nonneg fun n _ ↦ (c.cost_pos n (τ n)).le

lemma totalCost_pos [NeZero N] (τ : AoIState N) : 0 < c.totalCost τ :=
  Finset.sum_pos (fun n _ ↦ c.cost_pos n (τ n)) Finset.univ_nonempty

theorem totalCost_mono : Monotone c.totalCost := by
  intro τ₁ τ₂ hτ
  exact Finset.sum_le_sum fun n _ ↦ c.cost_mono n (hτ n)

/-- Extended nonnegative one-step cost in `ℝ≥0∞`. -/
noncomputable def totalCostENN (τ : AoIState N) : ℝ≥0∞ :=
  ENNReal.ofReal (c.totalCost τ)

lemma totalCostENN_def (τ : AoIState N) :
    c.totalCostENN τ = ENNReal.ofReal (c.totalCost τ) := rfl

lemma totalCostENN_ne_top (τ : AoIState N) : c.totalCostENN τ ≠ ⊤ :=
  ENNReal.ofReal_ne_top

lemma toReal_totalCostENN (τ : AoIState N) : (c.totalCostENN τ).toReal = c.totalCost τ :=
  ENNReal.toReal_ofReal (c.totalCost_nonneg τ)

theorem totalCostENN_mono : Monotone c.totalCostENN :=
  fun _ _ hτ ↦ ENNReal.ofReal_le_ofReal (c.totalCost_mono hτ)

/-- Immediate MDP reward `r(\mathbf{s}) = -\sum_{n=1}^N g_n(\tau_n)` (Section III-A). -/
def reward (s : SchedulingState N M hHat) : ℝ :=
  -c.totalCost s.1

lemma reward_def (s : SchedulingState N M hHat) :
    c.reward (M := M) (hHat := hHat) s = -c.totalCost s.1 := rfl

lemma reward_nonpos (s : SchedulingState N M hHat) : c.reward s ≤ 0 :=
  neg_nonpos.mpr (c.totalCost_nonneg s.1)

lemma reward_neg [NeZero N] (s : SchedulingState N M hHat) : c.reward s < 0 :=
  neg_lt_zero.mpr (c.totalCost_pos s.1)

theorem reward_antitone {τ₁ τ₂ : AoIState N} (H : ChannelState N M hHat) (hτ : τ₁ ≤ τ₂) :
    c.reward (τ₂, H) ≤ c.reward (τ₁, H) :=
  neg_le_neg (c.totalCost_mono hτ)

end SemanticCost

end CostAndReward

end Papers.arxiv_2305_13706
