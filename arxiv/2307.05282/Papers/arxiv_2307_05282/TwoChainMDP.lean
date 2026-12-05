module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Gerlach, Oyendrila Dobe, Erika
   Ábrahám, Ezio Bartocci, Borzoo Bonakdarpour, "Introducing Asynchronicity to Probabilistic
   Hyperproperties", arXiv:2307.05282, https://arxiv.org/abs/2307.05282. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2307_05282.DeterministicAutomaton
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Two-Chain MDP Family and AHyperPCTL Stutter-Equivalence Witness

This module defines the fixed AHyperPCTL stutter-equivalence formula `stutterEquivFormula` over
`AP = Fin 5` (`{a, b, c, start₁, start₂}`) and the family of finite deterministic single-action
MDPs `twoChainMDP m p n` whose two chains emit `start₁ · (ab)^m · c^ω` and
`start₂ · (a^p b)^n · c^ω`, and proves `twoChainMDP m p n ⊨ stutterEquivFormula ↔ m = n`.

## Main definitions

* `stutterEquivFormula`: AHyperPCTL formula expressing stutter-equivalence of `start₁` and `start₂`.
* `TwoChainState`, `twoChainNext`, `twoChainLabel`, `twoChainMDP`: the two-chain MDP family.
* `remSteps`: exact remaining step count to `sink`.

## Main results

* `twoChainMDP_satisfies_stutterEquiv_iff`: `twoChainMDP m p n ⊨ stutterEquivFormula ↔ m = n`.
-/

public section

namespace Papers.arxiv_2307_05282

open scoped BigOperators ENNReal

/-! ### Stutter-Equivalence Formula and Two-Chain MDP Family -/

/-- Fixed AHyperPCTL formula over `AP = Fin 5` (`0 = a`, `1 = b`, `2 = c`, `3 = start₁`,
`4 = start₂`): for every scheduler and states `s₁, s₂` labeled `start₁, start₂`, there exist fair
stutter-schedulers `τ₁, τ₂` aligning the `{a, b, c}` observations at every step with
probability `1`. -/
def stutterEquivFormula : AHyperPCTLFormula (Fin 5) :=
  .forallSched (.ofState
    (.forallState (0 : Fin 1)
      (.forallState (0 : Fin 1)
        (.ofStut
          (.existsStut (0 : Fin 2)
            (.existsStut (1 : Fin 2)
              (.ofNQ
                (.imp (.and (.atom 3 0) (.atom 4 1))
                  (.rel .eq
                    (ProbExpr.globally
                      (.and (.iff (.atom 0 0) (.atom 0 1))
                        (.and (.iff (.atom 1 0) (.atom 1 1))
                          (.iff (.atom 2 0) (.atom 2 1)))))
                    (.const 1))))))))))

/-- State space of the deterministic two-chain MDP `twoChainMDP m p n`:
* Chain 1: `start1 → (c1 0 false → c1 0 true → ... → c1 (m-1) true) → sink`
  (trace `start₁ · (ab)^m · c^ω`)
* Chain 2: `start2 → (c2 0 0 → ... → c2 0 p → ... → c2 (n-1) p) → sink`
  (trace `start₂ · (a^p b)^n · c^ω`) -/
inductive TwoChainState (m p n : ℕ) where
  | start1 : TwoChainState m p n
  | c1 : Fin m → Bool → TwoChainState m p n
  | start2 : TwoChainState m p n
  | c2 : Fin n → Fin (p + 1) → TwoChainState m p n
  | sink : TwoChainState m p n
  deriving DecidableEq

/-- Equivalence encoding `TwoChainState m p n` into standard finite sums/products. -/
def twoChainStateEquiv (m p n : ℕ) :
    TwoChainState m p n ≃ Unit ⊕ (Fin m × Bool) ⊕ Unit ⊕ (Fin n × Fin (p + 1)) ⊕ Unit where
  toFun
    | .start1 => Sum.inl ()
    | .c1 i b => Sum.inr (Sum.inl (i, b))
    | .start2 => Sum.inr (Sum.inr (Sum.inl ()))
    | .c2 j k => Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, k))))
    | .sink => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
  invFun
    | Sum.inl () => .start1
    | Sum.inr (Sum.inl (i, b)) => .c1 i b
    | Sum.inr (Sum.inr (Sum.inl ())) => .start2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, k)))) => .c2 j k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .sink
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨i, b⟩ | ⟨⟩ | ⟨j, k⟩ | ⟨⟩ <;> rfl

instance (m p n : ℕ) : Fintype (TwoChainState m p n) :=
  Fintype.ofEquiv _ (twoChainStateEquiv m p n).symm

instance (m p n : ℕ) : Nonempty (TwoChainState m p n) := ⟨.sink⟩

/-- Deterministic step function on `TwoChainState m p n`. -/
@[expose] def twoChainNext {m p n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    TwoChainState m p n → TwoChainState m p n
  | .start1 => .c1 ⟨0, hm⟩ false
  | .c1 i false => .c1 i true
  | .c1 i true =>
    if h : i.1 + 1 < m then .c1 ⟨i.1 + 1, h⟩ false else .sink
  | .start2 => .c2 ⟨0, hn⟩ ⟨0, Nat.succ_pos p⟩
  | .c2 j k =>
    if hk : k.1 + 1 < p + 1 then .c2 j ⟨k.1 + 1, hk⟩
    else if hj : j.1 + 1 < n then .c2 ⟨j.1 + 1, hj⟩ ⟨0, Nat.succ_pos p⟩
    else .sink
  | .sink => .sink

@[simp] theorem twoChainNext_start1 {m p n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    twoChainNext (p := p) hm hn .start1 = .c1 ⟨0, hm⟩ false := rfl
@[simp] theorem twoChainNext_c1_false {m p n : ℕ} (hm : 0 < m) (hn : 0 < n) (i : Fin m) :
    twoChainNext (p := p) hm hn (.c1 i false) = .c1 i true := rfl
@[simp] theorem twoChainNext_c1_true {m p n : ℕ} (hm : 0 < m) (hn : 0 < n) (i : Fin m) :
    twoChainNext (p := p) hm hn (.c1 i true) =
      if h : i.1 + 1 < m then .c1 ⟨i.1 + 1, h⟩ false else .sink := rfl
@[simp] theorem twoChainNext_start2 {m p n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    twoChainNext (p := p) hm hn .start2 = .c2 ⟨0, hn⟩ ⟨0, Nat.succ_pos p⟩ := rfl
@[simp] theorem twoChainNext_c2 {m p n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (j : Fin n) (k : Fin (p + 1)) :
    twoChainNext hm hn (.c2 j k) =
      if hk : k.1 + 1 < p + 1 then .c2 j ⟨k.1 + 1, hk⟩
      else if hj : j.1 + 1 < n then .c2 ⟨j.1 + 1, hj⟩ ⟨0, Nat.succ_pos p⟩
      else .sink := rfl
@[simp] theorem twoChainNext_sink {m p n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    twoChainNext (p := p) hm hn .sink = .sink := rfl

/-- Labeling of `TwoChainState m p n` over `AP = Fin 5`:
`0 = a`, `1 = b`, `2 = c`, `3 = start₁`, `4 = start₂`. -/
@[expose] def twoChainLabel {m p n : ℕ} : TwoChainState m p n → Set (Fin 5)
  | .start1 => {3}
  | .c1 _ false => {0}
  | .c1 _ true => {1}
  | .start2 => {4}
  | .c2 _ k => if k.1 < p then {0} else {1}
  | .sink => {2}

@[simp] theorem twoChainLabel_start1 {m p n : ℕ} :
    twoChainLabel (m := m) (p := p) (n := n) .start1 = {3} := rfl
@[simp] theorem twoChainLabel_c1_false {m p n : ℕ} (i : Fin m) :
    twoChainLabel (p := p) (n := n) (.c1 i false) = {0} := rfl
@[simp] theorem twoChainLabel_c1_true {m p n : ℕ} (i : Fin m) :
    twoChainLabel (p := p) (n := n) (.c1 i true) = {1} := rfl
@[simp] theorem twoChainLabel_start2 {m p n : ℕ} :
    twoChainLabel (m := m) (p := p) (n := n) .start2 = {4} := rfl
@[simp] theorem twoChainLabel_c2 {m p n : ℕ} (j : Fin n) (k : Fin (p + 1)) :
    twoChainLabel (m := m) (.c2 j k) = if k.1 < p then {0} else {1} := rfl
@[simp] theorem twoChainLabel_sink {m p n : ℕ} :
    twoChainLabel (m := m) (p := p) (n := n) .sink = {2} := rfl

/-- The two-chain deterministic single-action MDP `twoChainMDP m p n`. -/
@[expose] noncomputable def twoChainMDP (m p n : ℕ) (hm : 0 < m) (_hp : 0 < p) (hn : 0 < n) :
    MDP (TwoChainState m p n) (Fin 5) Unit :=
  detMDP (twoChainNext hm hn) twoChainLabel

theorem twoChainMDP_satisfiesHyperPCTL_iff (m p n : ℕ) (hm : 0 < m) (hp : 0 < p) (hn : 0 < n)
    (ψ : HyperPCTLFormula (Fin 5)) :
    (twoChainMDP m p n hm hp hn).SatisfiesHyperPCTL ψ ↔
      evalHyperSchedOnDet (twoChainNext (p := p) hm hn) twoChainLabel ψ :=
  detMDP_satisfiesHyperPCTL_iff (twoChainNext (p := p) hm hn) twoChainLabel ψ

/-! ### Exact AHyperPCTL Truth on `twoChainMDP m p n` (`↔ m = n`) -/

section AHyperPCTLTruth

/-- Predicate matching the `{a, b, c}` observations of two `TwoChainState`s. -/
private def abcMatch {m p n : ℕ} (s₁ s₂ : TwoChainState m p n) : Prop :=
  ((0 : Fin 5) ∈ twoChainLabel s₁ ↔ (0 : Fin 5) ∈ twoChainLabel s₂) ∧
  ((1 : Fin 5) ∈ twoChainLabel s₁ ↔ (1 : Fin 5) ∈ twoChainLabel s₂) ∧
  ((2 : Fin 5) ∈ twoChainLabel s₁ ↔ (2 : Fin 5) ∈ twoChainLabel s₂)

/-- Number of remaining steps to `sink` from a `TwoChainState`. -/
@[expose] def remSteps {m p n : ℕ} : TwoChainState m p n → ℕ
  | .start1 => 2 * m + 1
  | .c1 i false => 2 * (m - 1 - i.1) + 2
  | .c1 i true => 2 * (m - 1 - i.1) + 1
  | .start2 => n * (p + 1) + 1
  | .c2 j k => (n - 1 - j.1) * (p + 1) + (p + 1 - k.1)
  | .sink => 0

@[simp] theorem remSteps_start1 {m p n : ℕ} :
    remSteps (m := m) (p := p) (n := n) .start1 = 2 * m + 1 := rfl
@[simp] theorem remSteps_c1_false {m p n : ℕ} (i : Fin m) :
    remSteps (p := p) (n := n) (.c1 i false) = 2 * (m - 1 - i.1) + 2 := rfl
@[simp] theorem remSteps_c1_true {m p n : ℕ} (i : Fin m) :
    remSteps (p := p) (n := n) (.c1 i true) = 2 * (m - 1 - i.1) + 1 := rfl
@[simp] theorem remSteps_start2 {m p n : ℕ} :
    remSteps (m := m) (p := p) (n := n) .start2 = n * (p + 1) + 1 := rfl
@[simp] theorem remSteps_c2 {m p n : ℕ} (j : Fin n) (k : Fin (p + 1)) :
    remSteps (m := m) (.c2 j k) = (n - 1 - j.1) * (p + 1) + (p + 1 - k.1) := rfl
@[simp] theorem remSteps_sink {m p n : ℕ} :
    remSteps (m := m) (p := p) (n := n) .sink = 0 := rfl

theorem twoChainNext_remSteps {m p n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (s : TwoChainState m p n) :
    remSteps (twoChainNext hm hn s) = remSteps s - 1 := by
  cases s with
  | start1 => simp [twoChainNext, remSteps]; omega
  | c1 i b =>
    cases b
    · simp [twoChainNext, remSteps]
    · simp only [twoChainNext, remSteps]
      split_ifs with h
      · dsimp only; omega
      · dsimp only; omega
  | start2 =>
    simp only [twoChainNext, remSteps, Nat.sub_zero, Nat.add_sub_cancel]
    have h1 : (n - 1) * (p + 1) + (p + 1) = n * (p + 1) := by
      have : n - 1 + 1 = n := Nat.sub_add_cancel hn
      calc (n - 1) * (p + 1) + (p + 1) = (n - 1 + 1) * (p + 1) := by ring
        _ = n * (p + 1) := by rw [this]
    exact h1
  | c2 j k =>
    simp only [twoChainNext, remSteps]
    split_ifs with hk hj
    · dsimp only; omega
    · dsimp only
      have hk_eq : k.1 = p := by omega
      have h1 : (n - 1 - (j.1 + 1)) * (p + 1) + (p + 1) = (n - 1 - j.1) * (p + 1) := by
        have hsub : n - 1 - (j.1 + 1) + 1 = n - 1 - j.1 := by omega
        calc (n - 1 - (j.1 + 1)) * (p + 1) + (p + 1)
            = (n - 1 - (j.1 + 1) + 1) * (p + 1) := by ring
          _ = (n - 1 - j.1) * (p + 1) := by rw [hsub]
      omega
    · dsimp only
      have hk_eq : k.1 = p := by omega
      have hj_eq : j.1 = n - 1 := by omega
      simp [hk_eq, hj_eq]
  | sink => rfl

theorem iterate_twoChainNext_remSteps {m p n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (s : TwoChainState m p n) (t : ℕ) :
    remSteps ((twoChainNext hm hn)^[t] s) = remSteps s - t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', twoChainNext_remSteps, ih, Nat.sub_sub]

theorem remSteps_eq_zero_iff {m p n : ℕ} (s : TwoChainState m p n) :
    remSteps s = 0 ↔ s = .sink := by
  cases s with
  | start1 => simp [remSteps]
  | c1 i b => cases b <;> simp [remSteps]
  | start2 => simp [remSteps]
  | c2 j k => simp [remSteps]; omega
  | sink => simp [remSteps]

theorem iterate_twoChainNext_start1 {m p n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∀ t : ℕ,
      (twoChainNext hm hn)^[t] (.start1 : TwoChainState m p n) =
        if t = 0 then .start1
        else if h : (t - 1) / 2 < m then .c1 ⟨(t - 1) / 2, h⟩ ((t - 1) % 2 == 1)
        else .sink := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    cases t with
    | zero => simp [twoChainNext, hm]
    | succ t =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs with h1 h2 h3
      · by_cases hev : t % 2 = 0
        · have hne1 : (t % 2 == 1) = false := by simp [hev]
          have hq : (t + 1) / 2 = t / 2 := by omega
          have hr : ((t + 1) % 2 == 1) = true := by
            have : (t + 1) % 2 = 1 := by omega
            simp [this]
          simp [hne1, twoChainNext, hq, hr]
        · have heq1 : (t % 2 == 1) = true := by
            have : t % 2 = 1 := by omega
            simp [this]
          have hq : (t + 1) / 2 = t / 2 + 1 := by omega
          have hr : ((t + 1) % 2 == 1) = false := by
            have : (t + 1) % 2 = 0 := by omega
            simp [this]
          have hlt : t / 2 + 1 < m := by omega
          simp [heq1, twoChainNext, hlt, hq, hr]
      · have heq1 : (t % 2 == 1) = true := by
          have : t % 2 = 1 := by omega
          simp [this]
        have hnot : ¬ (t / 2 + 1 < m) := by omega
        simp [heq1, twoChainNext, hnot]
      · omega
      · rfl

private theorem iterate_twoChainNext_start2 {m p n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∀ t : ℕ,
      (twoChainNext hm hn)^[t] (.start2 : TwoChainState m p n) =
        if t = 0 then .start2
        else if h : (t - 1) / (p + 1) < n then
          .c2 ⟨(t - 1) / (p + 1), h⟩ ⟨(t - 1) % (p + 1), Nat.mod_lt _ (Nat.succ_pos p)⟩
        else .sink := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    cases t with
    | zero => simp [twoChainNext, hn]
    | succ t =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs with h1 h2 h3
      · simp only [twoChainNext]
        by_cases hrem : t % (p + 1) + 1 < p + 1
        · have hq : (t + 1) / (p + 1) = t / (p + 1) := by
            have hdiv := Nat.div_add_mod t (p + 1)
            have h1' : t + 1 = (p + 1) * (t / (p + 1)) + (t % (p + 1) + 1) := by omega
            rw [h1', Nat.mul_add_div (Nat.succ_pos p), Nat.div_eq_of_lt hrem, add_zero]
          have hr : (t + 1) % (p + 1) = t % (p + 1) + 1 := by
            have hdiv := Nat.div_add_mod t (p + 1)
            have h1' : t + 1 = (p + 1) * (t / (p + 1)) + (t % (p + 1) + 1) := by omega
            rw [h1', Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
          simp [hrem, hq, hr]
        · have hrem_eq : t % (p + 1) = p := by
            have := Nat.mod_lt t (show 0 < p + 1 by omega); omega
          have h1' : t + 1 = (p + 1) * (t / (p + 1) + 1) := by
            have hdiv := Nat.div_add_mod t (p + 1); nlinarith
          have hq : (t + 1) / (p + 1) = t / (p + 1) + 1 := by
            rw [h1', Nat.mul_div_cancel_left _ (Nat.succ_pos p)]
          have hr : (t + 1) % (p + 1) = 0 := by
            rw [h1', Nat.mul_mod_right]
          have hj : t / (p + 1) + 1 < n := by omega
          simp [hrem, hj, hq, hr]
      · simp only [twoChainNext]
        have hrem_eq : t % (p + 1) = p := by
          have := Nat.mod_lt t (show 0 < p + 1 by omega)
          by_contra hne
          have hrem : t % (p + 1) + 1 < p + 1 := by omega
          have hdiv := Nat.div_add_mod t (p + 1)
          have h1' : t + 1 = (p + 1) * (t / (p + 1)) + (t % (p + 1) + 1) := by omega
          have hq : (t + 1) / (p + 1) = t / (p + 1) := by
            rw [h1', Nat.mul_add_div (Nat.succ_pos p), Nat.div_eq_of_lt hrem, add_zero]
          omega
        have h1' : t + 1 = (p + 1) * (t / (p + 1) + 1) := by
          have hdiv := Nat.div_add_mod t (p + 1); nlinarith
        have hq : (t + 1) / (p + 1) = t / (p + 1) + 1 := by
          rw [h1', Nat.mul_div_cancel_left _ (Nat.succ_pos p)]
        have hnot1 : ¬ (t % (p + 1) + 1 < p + 1) := by omega
        have hnot2 : ¬ (t / (p + 1) + 1 < n) := by omega
        simp [hnot1, hnot2]
      · have hle : t / (p + 1) ≤ (t + 1) / (p + 1) := Nat.div_le_div_right (Nat.le_succ t)
        omega
      · rfl

/-- Number of `a → b` transitions in a label sequence `L : ℕ → Set (Fin 5)` up to step `T`. -/
private noncomputable def countAB (L : ℕ → Set (Fin 5)) (T : ℕ) : ℕ := by
  classical
  exact ((Finset.range T).filter fun t => (0 : Fin 5) ∈ L t ∧ (1 : Fin 5) ∈ L (t + 1)).card

private theorem countAB_succ (L : ℕ → Set (Fin 5)) (T : ℕ) :
    countAB L (T + 1) = countAB L T +
      by classical exact if (0 : Fin 5) ∈ L T ∧ (1 : Fin 5) ∈ L (T + 1) then 1 else 0 := by
  classical
  unfold countAB
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

private theorem countAB_start1 {m p n : ℕ} (hm : 0 < m) (hn : 0 < n) {K : ℕ}
    (hK : 2 * m + 1 ≤ K) :
    countAB (fun t => twoChainLabel ((twoChainNext hm hn)^[t] (.start1 : TwoChainState m p n))) K =
      m := by
  classical
  have hchar : ∀ t : ℕ,
      ((0 : Fin 5) ∈ twoChainLabel ((twoChainNext hm hn)^[t] (.start1 : TwoChainState m p n)) ∧
       (1 : Fin 5) ∈ twoChainLabel ((twoChainNext hm hn)^[t + 1] (.start1 : TwoChainState m p n))) ↔
      (∃ i : Fin m, t = 2 * i.1 + 1) := by
    intro t
    rw [iterate_twoChainNext_start1, iterate_twoChainNext_start1]
    constructor
    · rintro ⟨h0, h1⟩
      cases t with
      | zero => simp [twoChainLabel] at h0
      | succ t =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h0
        split_ifs at h0 with ht
        · by_cases hev : t % 2 = 0
          · refine ⟨⟨t / 2, ht⟩, by dsimp; omega⟩
          · have : (t % 2 == 1) = true := by
              have : t % 2 = 1 := by omega
              simp [this]
            simp [this, twoChainLabel] at h0
        · simp [twoChainLabel] at h0
    · rintro ⟨i, rfl⟩
      have h4 : (2 * i.1 + 1) / 2 < m := by omega
      have h5 : (2 * i.1 + 1) % 2 = 1 := by omega
      simp [h4, h5, twoChainLabel]
  unfold countAB
  dsimp only
  have hset : ((Finset.range K).filter fun t =>
      (0 : Fin 5) ∈ twoChainLabel ((twoChainNext hm hn)^[t] (.start1 : TwoChainState m p n)) ∧
      (1 : Fin 5) ∈ twoChainLabel ((twoChainNext hm hn)^[t + 1] (.start1 : TwoChainState m p n))) =
      Finset.univ.image (fun i : Fin m => 2 * i.1 + 1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and,
      hchar]
    constructor
    · rintro ⟨_, i, hi⟩; exact ⟨i, hi.symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨by omega, i, rfl⟩
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro i j hij; dsimp only at hij; exact Fin.ext (by omega)

private theorem countAB_start2 {m p n : ℕ} (hm : 0 < m) (hp : 0 < p) (hn : 0 < n) {K : ℕ}
    (hK : n * (p + 1) + 1 ≤ K) :
    countAB (fun t => twoChainLabel ((twoChainNext hm hn)^[t] (.start2 : TwoChainState m p n))) K =
      n := by
  classical
  have hchar : ∀ t : ℕ,
      ((0 : Fin 5) ∈ twoChainLabel ((twoChainNext hm hn)^[t] (.start2 : TwoChainState m p n)) ∧
       (1 : Fin 5) ∈ twoChainLabel ((twoChainNext hm hn)^[t + 1] (.start2 : TwoChainState m p n))) ↔
      (∃ j : Fin n, t = j.1 * (p + 1) + p) := by
    intro t
    rw [iterate_twoChainNext_start2, iterate_twoChainNext_start2]
    constructor
    · rintro ⟨h0, h1⟩
      cases t with
      | zero => simp [twoChainLabel] at h0
      | succ t =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h0 h1
        split_ifs at h0 with ht0
        · simp only [twoChainLabel] at h0
          split_ifs at h0 with hr0
          · split_ifs at h1 with ht1
            · simp only [twoChainLabel] at h1
              split_ifs at h1 with hr1
              · simp at h1
              · have hr0_lt : t % (p + 1) + 1 < p + 1 := by omega
                have hrem : (t + 1) % (p + 1) = t % (p + 1) + 1 := by
                  have hdiv := Nat.div_add_mod t (p + 1)
                  have he : t + 1 = (p + 1) * (t / (p + 1)) + (t % (p + 1) + 1) := by omega
                  rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt hr0_lt]
                have hr_eq : t % (p + 1) = p - 1 := by omega
                have hdiv := Nat.div_add_mod t (p + 1)
                refine ⟨⟨t / (p + 1), ht0⟩, ?_⟩
                nlinarith
            · simp [twoChainLabel] at h1
          · simp at h0
        · simp [twoChainLabel] at h0
    · rintro ⟨j, rfl⟩
      have h1 : (j.1 * (p + 1) + p - 1) = (p + 1) * j.1 + (p - 1) := by
        have hm' : j.1 * (p + 1) = (p + 1) * j.1 := mul_comm _ _
        omega
      have h2 : (j.1 * (p + 1) + p) = (p + 1) * j.1 + p := by ring
      have hdiv1 : (j.1 * (p + 1) + p - 1) / (p + 1) = j.1 := by
        rw [h1, Nat.mul_add_div (Nat.succ_pos p), Nat.div_eq_of_lt (by omega), add_zero]
      have hmod1 : (j.1 * (p + 1) + p - 1) % (p + 1) = p - 1 := by
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv2 : (j.1 * (p + 1) + p) / (p + 1) = j.1 := by
        rw [h2, Nat.mul_add_div (Nat.succ_pos p), Nat.div_eq_of_lt (by omega), add_zero]
      have hmod2 : (j.1 * (p + 1) + p) % (p + 1) = p := by
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hj : j.1 < n := j.2
      have hp0 : p ≠ 0 := Nat.ne_of_gt hp
      simp [hp, hp0, hdiv1, hmod1, hdiv2, hmod2, hj, twoChainLabel]
  unfold countAB
  dsimp only
  have hset : ((Finset.range K).filter fun t =>
      (0 : Fin 5) ∈ twoChainLabel ((twoChainNext hm hn)^[t] (.start2 : TwoChainState m p n)) ∧
      (1 : Fin 5) ∈ twoChainLabel ((twoChainNext hm hn)^[t + 1] (.start2 : TwoChainState m p n))) =
      Finset.univ.image (fun j : Fin n => j.1 * (p + 1) + p) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and,
      hchar]
    constructor
    · rintro ⟨_, j, hj⟩; exact ⟨j, hj.symm⟩
    · rintro ⟨j, rfl⟩
      have hlt : j.1 * (p + 1) + p < n * (p + 1) + 1 := by
        have hj : j.1 + 1 ≤ n := j.2
        have : (j.1 + 1) * (p + 1) ≤ n * (p + 1) := Nat.mul_le_mul_right _ hj
        nlinarith
      exact ⟨by omega, j, rfl⟩
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    dsimp only at hij
    have : i.1 * (p + 1) = j.1 * (p + 1) := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos p) this)

/-- Stutter-invariance of `countAB`: if `f : ℕ → ℕ` starts at `0` and at each step either stays
(`f (t + 1) = f t`) or increments (`f (t + 1) = f t + 1`), then `countAB` on the stuttered
sequence `t ↦ twoChainLabel (s (f t))` equals `countAB` on `k ↦ twoChainLabel (s k)` up to
`f T`. -/
private theorem countAB_stuttered {m p n : ℕ} (s : ℕ → TwoChainState m p n) (f : ℕ → ℕ)
    (hf0 : f 0 = 0) (hfstep : ∀ t, f (t + 1) = f t ∨ f (t + 1) = f t + 1) (T : ℕ) :
    countAB (fun t => twoChainLabel (s (f t))) T =
      countAB (fun k => twoChainLabel (s k)) (f T) := by
  induction T with
  | zero => simp [hf0, countAB]
  | succ T ih =>
    rw [countAB_succ, ih]
    rcases hfstep T with hst | hpr
    · rw [hst]
      have hnot : ¬ ((0 : Fin 5) ∈ twoChainLabel (s (f T)) ∧
          (1 : Fin 5) ∈ twoChainLabel (s (f T))) := by
        cases s (f T) with
        | start1 => simp [twoChainLabel]
        | c1 _ b => cases b <;> simp [twoChainLabel]
        | start2 => simp [twoChainLabel]
        | c2 _ k => simp only [twoChainLabel]; split_ifs <;> simp
        | sink => simp [twoChainLabel]
      simp [hnot]
    · rw [hpr, countAB_succ]

/-- **AHyperPCTL exact characterization on `twoChainMDP`**: `twoChainMDP m p n` satisfies
`stutterEquivFormula` if and only if `m = n`. -/
theorem twoChainMDP_satisfies_stutterEquiv_iff (m p n : ℕ) (hm : 0 < m) (hp : 0 < p) (hn : 0 < n) :
    (twoChainMDP m p n hm hp hn).Satisfies stutterEquivFormula ↔ m = n := by
  set M := twoChainMDP m p n hm hp hn
  rw [MDP.satisfies_iff, stutterEquivFormula, MDP.satSched_forallSched]
  simp only [MDP.satSched_ofState, MDP.satState_forallState, MDP.satState_ofStut,
    MDP.satStutter_existsStut, MDP.satStutter_ofNQ]
  constructor
  · -- Direction `→`: extract a joint probability-1 fair path and equate `countAB`.
    intro hsat
    let σ := Scheduler.canonicalDeterministic.{0} M
    have hspec := hsat σ .start1 .start2
    rcases hspec with ⟨τ₁, hfair₁, τ₂, hfair₂, hnq⟩
    let e₀ : M.Experiment := ⟨σ, τ₁, (σ.init .start1, τ₁.init .start1, .start1)⟩
    let e₁ : M.Experiment := ⟨σ, τ₂, (σ.init .start2, τ₂.init .start2, .start2)⟩
    let exps2 : Fin 2 → M.Experiment := Fin.cases e₀ (fun _ => e₁)
    have hexps : @Fin.snoc _ (fun _ => M.Experiment)
        (@Fin.snoc _ (fun _ => M.Experiment) Fin.elim0
          ⟨(@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n)
              (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n) Fin.elim0
                (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
              (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 0).1, τ₁,
            ((@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n)
                (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n) Fin.elim0
                  (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
                (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 0).1.init
              (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n)
                (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n) Fin.elim0
                  (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
                (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 0).2,
              τ₁.init (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n)
                (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n) Fin.elim0
                  (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
                (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 0).2,
              (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n)
                (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n) Fin.elim0
                  (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
                (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 0).2)⟩)
        ⟨(@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n)
            (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n) Fin.elim0
              (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
            (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 1).1, τ₂,
          ((@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n)
              (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n) Fin.elim0
                (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
              (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 1).1.init
            (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n)
              (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n) Fin.elim0
                (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
              (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 1).2,
            τ₂.init (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n)
              (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n) Fin.elim0
                (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
              (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 1).2,
            (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n)
              (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p n) Fin.elim0
                (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
              (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 1).2)⟩ = exps2 := by
      funext i; fin_cases i <;> rfl
    rw [hexps] at hnq
    let σs : Fin 2 → Scheduler.{0} M := fun i => (exps2 i).sched
    let τs : Fin 2 → StutterScheduler.{0} M := fun i => (exps2 i).stut
    let x₀ : ∀ i : Fin 2, (σs i).Mode × (τs i).Mode × TwoChainState m p n :=
      fun i => (exps2 i).state
    have hD_eq : (M.inducedProductDTMC σs τs).satNQ x₀
        (.imp (.and (.atom 3 0) (.atom 4 1))
          (.rel .eq
            (ProbExpr.globally
              (.and (.iff (.atom 0 0) (.atom 0 1))
                (.and (.iff (.atom 1 0) (.atom 1 1))
                  (.iff (.atom 2 0) (.atom 2 1)))))
            (.const 1))) := hnq
    rw [DTMC.satNQ_imp, DTMC.satNQ_and, DTMC.satNQ_atom, DTMC.satNQ_atom,
      MDP.inducedProductDTMC_label_iff, MDP.inducedProductDTMC_label_iff] at hD_eq
    have hstart : (3 : Fin 5) ∈ M.label (x₀ 0).2.2 ∧ (4 : Fin 5) ∈ M.label (x₀ 1).2.2 := by
      change (3 : Fin 5) ∈ M.label .start1 ∧ (4 : Fin 5) ∈ M.label .start2
      simp [M, twoChainMDP, detMDP_label, twoChainLabel]
    have hglob := hD_eq hstart
    rw [DTMC.satNQ_rel, RelOp.eval_eq, DTMC.evalProbExpr_const, DTMC.evalProbExpr_globally,
      DTMC.pathProb_eq_toReal] at hglob
    -- Build the joint decision-tracking product DTMC `Dstep = M^{σ,τ₁}_step × M^{σ,τ₂}_step`.
    let Dstep := DTMC.compose (fun i : Fin 2 => M.stutterStepDTMC (σs i) (τs i))
    let y₀ : ∀ i : Fin 2, (σs i).Mode × (τs i).Mode × TwoChainState m p n × StutterDecision :=
      fun i => ((x₀ i).1, (x₀ i).2.1, (x₀ i).2.2, .proceed)
    let _ : MeasurableSpace (∀ i : Fin 2, (σs i).Mode × (τs i).Mode ×
        TwoChainState m p n × StutterDecision) := ⊤
    have _ : DiscreteMeasurableSpace (∀ i : Fin 2, (σs i).Mode × (τs i).Mode ×
        TwoChainState m p n × StutterDecision) := ⟨fun _ => trivial⟩
    have _ : MeasureTheory.IsProbabilityMeasure (Dstep.pathMeasure y₀) :=
      DTMC.isProbabilityMeasure_pathMeasure Dstep y₀
    -- Event 1: valid paths of `Dstep`.
    have hE1 : Dstep.pathMeasure y₀ (Dstep.Paths y₀) = 1 :=
      DTMC.pathMeasure_paths_eq_one Dstep y₀
    -- Event 2 & 3: fairness of coordinate 0 and coordinate 1.
    let Efair (i : Fin 2) : Set (ℕ → ∀ j : Fin 2, (σs j).Mode × (τs j).Mode ×
        TwoChainState m p n × StutterDecision) :=
      {π | ¬ ∃ k : ℕ, ∀ t ≥ k, (π (t + 1) i).2.2.2 = .stutter}
    have hEfair : ∀ i : Fin 2, Dstep.pathMeasure y₀ (Efair i) = 1 := by
      intro i
      let _ : MeasurableSpace ((σs i).Mode × (τs i).Mode ×
          TwoChainState m p n × StutterDecision) := ⊤
      have _ : DiscreteMeasurableSpace ((σs i).Mode × (τs i).Mode ×
          TwoChainState m p n × StutterDecision) := ⟨fun _ => trivial⟩
      let bad : Set (ℕ → (σs i).Mode × (τs i).Mode × TwoChainState m p n × StutterDecision) :=
        {π | ∃ k : ℕ, ∀ t ≥ k, (π (t + 1)).2.2.2 = .stutter}
      have hmbad : MeasurableSet bad := by
        have heq : bad = ⋃ k : ℕ, ⋂ t : ℕ, ⋂ (_ : t ≥ k),
            (fun π : ℕ → (σs i).Mode × (τs i).Mode × TwoChainState m p n × StutterDecision =>
              π (t + 1)) ⁻¹' {z | z.2.2.2 = .stutter} := by
          ext π; simp [bad]
        rw [heq]
        exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun t =>
          MeasurableSet.iInter fun _ =>
            MeasurableSet.preimage (MeasurableSet.of_discrete) (measurable_pi_apply (t + 1))
      have hproj := DTMC.compose_pathMeasure_map_eval
        (fun j : Fin 2 => M.stutterStepDTMC (σs j) (τs j)) y₀ i
      have hm : Measurable (fun (π : ℕ → ∀ j : Fin 2, (σs j).Mode × (τs j).Mode ×
          TwoChainState m p n × StutterDecision) (t : ℕ) => π t i) :=
        measurable_pi_iff.2 fun t =>
          (Measurable.of_discrete
            (f := fun z : (∀ j : Fin 2, (σs j).Mode × (τs j).Mode ×
              TwoChainState m p n × StutterDecision) => z i)).comp (measurable_pi_apply t)
      have hbad0 : Dstep.pathMeasure y₀ ((fun π t => π t i) ⁻¹' bad) = 0 := by
        rw [← MeasureTheory.Measure.map_apply hm hmbad, hproj]
        fin_cases i
        · exact (M.isFairStutter_iff σ τ₁).1 hfair₁ .start1
        · exact (M.isFairStutter_iff σ τ₂).1 hfair₂ .start2
      have hcompl : Efair i = ((fun π t => π t i) ⁻¹' bad)ᶜ := rfl
      rw [hcompl,
        MeasureTheory.measure_compl (hmbad.preimage hm) (MeasureTheory.measure_ne_top _ _),
        MeasureTheory.measure_univ, hbad0, tsub_zero]
    -- Event 4: `{a, b, c}` match at every step `t`.
    let Ematch : Set (ℕ → ∀ j : Fin 2, (σs j).Mode × (τs j).Mode ×
        TwoChainState m p n × StutterDecision) :=
      {π | ∀ t : ℕ, abcMatch (π t 0).2.2.1 (π t 1).2.2.1}
    have hEmatch : Dstep.pathMeasure y₀ Ematch = 1 := by
      let _ : MeasurableSpace (∀ j : Fin 2, (σs j).Mode × (τs j).Mode × TwoChainState m p n) := ⊤
      have _ : DiscreteMeasurableSpace
          (∀ j : Fin 2, (σs j).Mode × (τs j).Mode × TwoChainState m p n) := ⟨fun _ => trivial⟩
      let proj : (∀ j : Fin 2, (σs j).Mode × (τs j).Mode × TwoChainState m p n × StutterDecision) →
          (∀ j : Fin 2, (σs j).Mode × (τs j).Mode × TwoChainState m p n) :=
        fun y j => ((y j).1, (y j).2.1, (y j).2.2.1)
      have hmap := DTMC.pathMeasure_map_comp Dstep (M.inducedProductDTMC σs τs) proj
        (fun y => by
          change (Dstep.chain y).map proj = (M.inducedProductDTMC σs τs).chain (proj y)
          rw [DTMC.compose_chain_step, MDP.inducedProductDTMC_chain_step]
          exact (pmfPi_map_comp _
            (fun (j : Fin 2)
              (w : (σs j).Mode × (τs j).Mode × TwoChainState m p n × StutterDecision) =>
              (w.1, w.2.1, w.2.2.1))).trans (by
            congr 1; funext j; exact M.stutterStepDTMC_chain_map_proj (σs j) (τs j) (y j))) y₀
      let G : Set (ℕ → ∀ j : Fin 2, (σs j).Mode × (τs j).Mode × TwoChainState m p n) :=
        {π | ∀ t : ℕ, (M.inducedProductDTMC σs τs).satNQ (π t)
          (.and (.iff (.atom 0 0) (.atom 0 1))
            (.and (.iff (.atom 1 0) (.atom 1 1))
              (.iff (.atom 2 0) (.atom 2 1))))}
      have hmG : MeasurableSet G := by
        have heq : G = ⋂ t : ℕ, (fun π => π t) ⁻¹'
            {z | (M.inducedProductDTMC σs τs).satNQ z
              (.and (.iff (.atom 0 0) (.atom 0 1))
                (.and (.iff (.atom 1 0) (.atom 1 1))
                  (.iff (.atom 2 0) (.atom 2 1))))} := by
          ext π; simp [G]
        rw [heq]
        exact MeasurableSet.iInter fun t =>
          MeasurableSet.preimage MeasurableSet.of_discrete (measurable_pi_apply t)
      have hG1 : (M.inducedProductDTMC σs τs).pathMeasure x₀ G = 1 := by
        have _ : MeasureTheory.IsProbabilityMeasure ((M.inducedProductDTMC σs τs).pathMeasure x₀) :=
          DTMC.isProbabilityMeasure_pathMeasure _ _
        have hne : (M.inducedProductDTMC σs τs).pathMeasure x₀ G ≠ ⊤ :=
          MeasureTheory.measure_ne_top _ _
        have h1 : ENNReal.ofReal ((M.inducedProductDTMC σs τs).pathMeasure x₀ G).toReal =
            ENNReal.ofReal 1 := congrArg ENNReal.ofReal hglob
        rwa [ENNReal.ofReal_toReal hne, ENNReal.ofReal_one] at h1
      have hpre : Ematch = (fun π t => proj (π t)) ⁻¹' G := by
        ext π
        simp only [Ematch, G, Set.mem_ofPred_eq, Set.mem_preimage, DTMC.satNQ_and,
          DTMC.satNQ_iff, DTMC.satNQ_atom, MDP.inducedProductDTMC_label_iff, proj, abcMatch]
        simp only [M, twoChainMDP, detMDP_label]
      have hm : Measurable (fun (π : ℕ → ∀ j : Fin 2, (σs j).Mode × (τs j).Mode ×
          TwoChainState m p n × StutterDecision) (t : ℕ) => proj (π t)) :=
        measurable_pi_iff.2 fun t => (Measurable.of_discrete (f := proj)).comp
          (measurable_pi_apply t)
      rw [hpre, ← MeasureTheory.Measure.map_apply hm hmG, hmap]
      exact hG1
    -- Intersect the 4 probability-1 events to obtain a concrete path `π`.
    have hinter_ne : ((Dstep.Paths y₀) ∩ Efair 0 ∩ Efair 1 ∩ Ematch).Nonempty := by
      have hcompl0 : Dstep.pathMeasure y₀ ((Dstep.Paths y₀) ∩ Efair 0 ∩ Efair 1 ∩ Ematch)ᶜ = 0 := by
        have hsub : ((Dstep.Paths y₀) ∩ Efair 0 ∩ Efair 1 ∩ Ematch)ᶜ ⊆
            (Dstep.Paths y₀)ᶜ ∪ (Efair 0)ᶜ ∪ (Efair 1)ᶜ ∪ Ematchᶜ := by
          intro π hπ
          simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union] at hπ ⊢
          tauto
        have hm1 : MeasurableSet (Dstep.Paths y₀) := by
          have heq : Dstep.Paths y₀ =
              ((fun π => π 0) ⁻¹' {y₀}) ∩
                ⋂ t : ℕ, (fun π => (π t, π (t + 1))) ⁻¹' {z | 0 < Dstep.prob z.1 z.2} := by
            ext π; simp [DTMC.mem_paths_iff]
          rw [heq]
          exact (MeasurableSet.preimage MeasurableSet.of_discrete (measurable_pi_apply 0)).inter
            (MeasurableSet.iInter fun t => MeasurableSet.preimage MeasurableSet.of_discrete
              ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))))
        have hm2 : MeasurableSet (Efair 0) := by
          have heq : Efair 0 = (⋃ k : ℕ, ⋂ t : ℕ, ⋂ (_ : t ≥ k),
              (fun π => π (t + 1)) ⁻¹' {z | (z 0).2.2.2 = .stutter})ᶜ := by
            ext π; simp [Efair]
          rw [heq]
          exact (MeasurableSet.iUnion fun k => MeasurableSet.iInter fun t =>
            MeasurableSet.iInter fun _ =>
              MeasurableSet.preimage MeasurableSet.of_discrete (measurable_pi_apply (t + 1))).compl
        have hm3 : MeasurableSet (Efair 1) := by
          have heq : Efair 1 = (⋃ k : ℕ, ⋂ t : ℕ, ⋂ (_ : t ≥ k),
              (fun π => π (t + 1)) ⁻¹' {z | (z 1).2.2.2 = .stutter})ᶜ := by
            ext π; simp [Efair]
          rw [heq]
          exact (MeasurableSet.iUnion fun k => MeasurableSet.iInter fun t =>
            MeasurableSet.iInter fun _ =>
              MeasurableSet.preimage MeasurableSet.of_discrete (measurable_pi_apply (t + 1))).compl
        have hm4 : MeasurableSet Ematch := by
          have heq : Ematch = ⋂ t : ℕ, (fun π => π t) ⁻¹'
              {z | abcMatch (z 0).2.2.1 (z 1).2.2.1} := by
            ext π; simp [Ematch]
          rw [heq]
          exact MeasurableSet.iInter fun t =>
            MeasurableSet.preimage MeasurableSet.of_discrete (measurable_pi_apply t)
        have hz1 : Dstep.pathMeasure y₀ (Dstep.Paths y₀)ᶜ = 0 := by
          rw [MeasureTheory.measure_compl hm1 (MeasureTheory.measure_ne_top _ _),
            MeasureTheory.measure_univ, hE1, tsub_self]
        have hz2 : Dstep.pathMeasure y₀ (Efair 0)ᶜ = 0 := by
          rw [MeasureTheory.measure_compl hm2 (MeasureTheory.measure_ne_top _ _),
            MeasureTheory.measure_univ, hEfair 0, tsub_self]
        have hz3 : Dstep.pathMeasure y₀ (Efair 1)ᶜ = 0 := by
          rw [MeasureTheory.measure_compl hm3 (MeasureTheory.measure_ne_top _ _),
            MeasureTheory.measure_univ, hEfair 1, tsub_self]
        have hz4 : Dstep.pathMeasure y₀ Ematchᶜ = 0 := by
          rw [MeasureTheory.measure_compl hm4 (MeasureTheory.measure_ne_top _ _),
            MeasureTheory.measure_univ, hEmatch, tsub_self]
        refine nonpos_iff_eq_zero.1 ((MeasureTheory.measure_mono hsub).trans ?_)
        calc Dstep.pathMeasure y₀ ((Dstep.Paths y₀)ᶜ ∪ (Efair 0)ᶜ ∪ (Efair 1)ᶜ ∪ Ematchᶜ)
            ≤ Dstep.pathMeasure y₀ ((Dstep.Paths y₀)ᶜ ∪ (Efair 0)ᶜ ∪ (Efair 1)ᶜ) +
              Dstep.pathMeasure y₀ Ematchᶜ := MeasureTheory.measure_union_le _ _
          _ ≤ (Dstep.pathMeasure y₀ ((Dstep.Paths y₀)ᶜ ∪ (Efair 0)ᶜ) +
              Dstep.pathMeasure y₀ (Efair 1)ᶜ) + Dstep.pathMeasure y₀ Ematchᶜ :=
              add_le_add (MeasureTheory.measure_union_le _ _) le_rfl
          _ ≤ ((Dstep.pathMeasure y₀ (Dstep.Paths y₀)ᶜ + Dstep.pathMeasure y₀ (Efair 0)ᶜ) +
              Dstep.pathMeasure y₀ (Efair 1)ᶜ) + Dstep.pathMeasure y₀ Ematchᶜ :=
              add_le_add (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl) le_rfl
          _ = 0 := by simp [hz1, hz2, hz3, hz4]
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Set.compl_empty, MeasureTheory.measure_univ] at hcompl0
      exact one_ne_zero hcompl0
    rcases hinter_ne with ⟨π, ⟨⟨⟨hπ_path, hπ_f0⟩, hπ_f1⟩, hπ_match⟩⟩
    rw [DTMC.mem_paths_iff] at hπ_path
    -- Count `.proceed` steps along each coordinate `i ∈ {0, 1}`.
    let procCount (i : Fin 2) (t : ℕ) : ℕ :=
      ((Finset.range t).filter fun k => (π (k + 1) i).2.2.2 = .proceed).card
    have hpc0 : ∀ i, procCount i 0 = 0 := fun _ => rfl
    have hpc_succ : ∀ i t, procCount i (t + 1) =
        procCount i t + if (π (t + 1) i).2.2.2 = .proceed then 1 else 0 := by
      intro i t
      unfold procCount
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs <;> simp
    have hpc_step : ∀ i t, procCount i (t + 1) = procCount i t ∨
        procCount i (t + 1) = procCount i t + 1 := by
      intro i t
      rw [hpc_succ]; split_ifs <;> simp
    -- State at time `t` equals `twoChainNext^[procCount i t] (start state)`.
    have hstate_eq : ∀ i t, (π t i).2.2.1 =
        (twoChainNext hm hn)^[procCount i t] (y₀ i).2.2.1 := by
      intro i t
      induction t with
      | zero => rw [hpc0, hπ_path.1]; rfl
      | succ t ih =>
        have hstep_pos : 0 < (M.stutterStepDTMC (σs i) (τs i)).prob (π t i) (π (t + 1) i) := by
          have hpos := hπ_path.2 t
          rw [DTMC.compose_prob] at hpos
          by_contra hle
          push Not at hle
          have hz : (M.stutterStepDTMC (σs i) (τs i)).prob (π t i) (π (t + 1) i) = 0 :=
            le_antisymm hle (DTMC.prob_nonneg _ _ _)
          have hp0 :
              ∏ j : Fin 2, (M.stutterStepDTMC (σs j) (τs j)).prob (π t j) (π (t + 1) j) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) hz
          linarith
        have hspec := M.stutterStepDTMC_step_spec (σs i) (τs i) (π t i) (π (t + 1) i) hstep_pos
        rw [hpc_succ]
        cases hd : (π (t + 1) i).2.2.2 with
        | stutter =>
          simp only [reduceCtorEq, ↓reduceIte, add_zero]
          rcases hspec.1 hd with ⟨_, _, _, _, _, hs_eq⟩
          rw [hs_eq, ih]
        | proceed =>
          simp only [↓reduceIte]
          rcases hspec.2 hd with ⟨α, _, _, htr, _, _⟩
          have htr' :
              (twoChainMDP m p n hm hp hn).trans (π t i).2.2.1 () (π (t + 1) i).2.2.1 > 0 := by
            cases α; exact htr
          rw [twoChainMDP, detMDP_trans] at htr'
          have hnext : (π (t + 1) i).2.2.1 = twoChainNext hm hn (π t i).2.2.1 := by
            classical
            split_ifs at htr' with heq
            · exact heq
            · linarith
          rw [hnext, ih, Function.iterate_succ_apply']
    -- Fairness implies `procCount i` is unbounded for both `i = 0, 1`.
    have hpc_unbdd : ∀ i K : ℕ, ∀ hi : i < 2, ∃ T : ℕ, K ≤ procCount ⟨i, hi⟩ T := by
      intro i K hi
      induction K with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ K ih =>
        rcases ih with ⟨T, hT⟩
        have hnf : ¬ ∃ k : ℕ, ∀ t ≥ k, (π (t + 1) ⟨i, hi⟩).2.2.2 = .stutter := by
          have hi2 : i = 0 ∨ i = 1 := by omega
          rcases hi2 with rfl | rfl
          · exact hπ_f0
          · exact hπ_f1
        push Not at hnf
        rcases hnf T with ⟨t, htT, hne⟩
        have hpr : (π (t + 1) ⟨i, hi⟩).2.2.2 = .proceed := by
          cases hd : (π (t + 1) ⟨i, hi⟩).2.2.2
          · exact (hne hd).elim
          · rfl
        have hmono : procCount ⟨i, hi⟩ T ≤ procCount ⟨i, hi⟩ t := by
          unfold procCount
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono htT))
        refine ⟨t + 1, ?_⟩
        rw [hpc_succ, hpr]
        simp only [↓reduceIte]
        omega
    obtain ⟨T₀, hT₀⟩ := hpc_unbdd 0 (2 * m + 1) (by omega)
    obtain ⟨T₁, hT₁⟩ := hpc_unbdd 1 (n * (p + 1) + 1) (by omega)
    set T := max T₀ T₁
    have hT₀' : 2 * m + 1 ≤ procCount 0 T := by
      refine hT₀.trans (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.range_mono (le_max_left T₀ T₁))))
    have hT₁' : n * (p + 1) + 1 ≤ procCount 1 T := by
      refine hT₁.trans (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.range_mono (le_max_right T₀ T₁))))
    -- Equate `countAB` on coordinates 0 and 1 via `hπ_match`.
    have heq_cnt : countAB (fun t => twoChainLabel (π t 0).2.2.1) T =
        countAB (fun t => twoChainLabel (π t 1).2.2.1) T := by
      classical
      unfold countAB
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      exact and_congr_right fun _ => and_congr (hπ_match t).1 (hπ_match (t + 1)).2.1
    have h0_val : countAB (fun t => twoChainLabel (π t 0).2.2.1) T = m := by
      have hrew : (fun t => twoChainLabel (π t 0).2.2.1) =
          fun t => twoChainLabel ((twoChainNext hm hn)^[procCount 0 t]
            (.start1 : TwoChainState m p n)) := by
        funext t; rw [hstate_eq 0 t]; rfl
      rw [hrew, countAB_stuttered
        (fun k => (twoChainNext hm hn)^[k] (.start1 : TwoChainState m p n)) (procCount 0)
        (hpc0 0) (hpc_step 0) T, countAB_start1 hm hn hT₀']
    have h1_val : countAB (fun t => twoChainLabel (π t 1).2.2.1) T = n := by
      have hrew : (fun t => twoChainLabel (π t 1).2.2.1) =
          fun t => twoChainLabel ((twoChainNext hm hn)^[procCount 1 t]
            (.start2 : TwoChainState m p n)) := by
        funext t; rw [hstate_eq 1 t]; rfl
      rw [hrew, countAB_stuttered
        (fun k => (twoChainNext hm hn)^[k] (.start2 : TwoChainState m p n)) (procCount 1)
        (hpc0 1) (hpc_step 1) T, countAB_start2 hm hp hn hT₁']
    omega
  · -- Direction `←`: when `m = n`, stutter `p - 1` times on every `a`-state of Chain 1.
    rintro rfl
    intro σ s₁ s₂
    by_cases hs : s₁ = .start1 ∧ s₂ = .start2
    · rcases hs with ⟨rfl, rfl⟩
      let c : CountingStutterScheduler M p hp :=
        ⟨fun s _ => match s with
          | .c1 _ false => ⟨p - 1, by omega⟩
          | _ => ⟨0, hp⟩⟩
      let τ₁ : StutterScheduler.{0} M := c.toStutterScheduler
      let τ₂ : StutterScheduler.{0} M := StutterScheduler.trivial.{0} M
      refine ⟨τ₁, c.toStutterScheduler_isFair σ, τ₂, M.isFairStutter_trivial σ, ?_⟩
      let e₀ : M.Experiment := ⟨σ, τ₁, (σ.init .start1, τ₁.init .start1, .start1)⟩
      let e₁ : M.Experiment := ⟨σ, τ₂, (σ.init .start2, τ₂.init .start2, .start2)⟩
      let exps2 : Fin 2 → M.Experiment := Fin.cases e₀ (fun _ => e₁)
      have hexps : @Fin.snoc _ (fun _ => M.Experiment)
          (@Fin.snoc _ (fun _ => M.Experiment) Fin.elim0
            ⟨(@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m)
                (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m) Fin.elim0
                  (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
                (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 0).1, τ₁,
              ((@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m)
                  (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m) Fin.elim0
                    (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
                  (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 0).1.init
                (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m)
                  (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m) Fin.elim0
                    (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
                  (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 0).2,
                τ₁.init (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m)
                  (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m) Fin.elim0
                    (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
                  (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 0).2,
                (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m)
                  (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m) Fin.elim0
                    (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
                  (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 0).2)⟩)
          ⟨(@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m)
              (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m) Fin.elim0
                (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
              (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 1).1, τ₂,
            ((@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m)
                (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m) Fin.elim0
                  (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
                (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 1).1.init
              (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m)
                (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m) Fin.elim0
                  (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
                (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 1).2,
              τ₂.init (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m)
                (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m) Fin.elim0
                  (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
                (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 1).2,
              (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m)
                (@Fin.snoc _ (fun _ => Scheduler.{0} M × TwoChainState m p m) Fin.elim0
                  (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start1))
                (@Fin.snoc _ (fun _ => Scheduler.{0} M) Fin.elim0 σ 0, .start2) 1).2)⟩ = exps2 := by
        funext i; fin_cases i <;> rfl
      rw [hexps]
      let σs : Fin 2 → Scheduler.{0} M := fun i => (exps2 i).sched
      let τs : Fin 2 → StutterScheduler.{0} M := fun i => (exps2 i).stut
      let x₀ : ∀ i : Fin 2, (σs i).Mode × (τs i).Mode × TwoChainState m p m :=
        fun i => (exps2 i).state
      rw [DTMC.satNQ_imp]
      intro _
      rw [DTMC.satNQ_rel, RelOp.eval_eq, DTMC.evalProbExpr_const,
        DTMC.evalProbExpr_globally_eq_one_iff]
      -- Define the explicit synchronized trajectory `syncState t` and show every reachable state
      -- lies on it!
      let sync1 (t : ℕ) : Fin p × TwoChainState m p m :=
        if t = 0 then (⟨0, hp⟩, .start1)
        else if h : (t - 1) / (p + 1) < m then
          if hr : (t - 1) % (p + 1) < p then
            (⟨(t - 1) % (p + 1), hr⟩, .c1 ⟨(t - 1) / (p + 1), h⟩ false)
          else
            (⟨0, hp⟩, .c1 ⟨(t - 1) / (p + 1), h⟩ true)
        else (⟨0, hp⟩, .sink)
      let sync2 (t : ℕ) : TwoChainState m p m := (twoChainNext hm hm)^[t] .start2
      have hsync_match : ∀ t : ℕ, abcMatch (sync1 t).2 (sync2 t) := by
        intro t
        simp only [sync1, sync2, iterate_twoChainNext_start2]
        by_cases ht0 : t = 0
        · simp [ht0, abcMatch, twoChainLabel]
        · simp only [ht0, ↓reduceIte]
          split_ifs with h1 h2
          · simp [abcMatch, twoChainLabel, h2]
          · simp [abcMatch, twoChainLabel, h2]
          · simp [abcMatch, twoChainLabel]
      -- Show that `sync1` and `sync2` are preserved by positive-probability transitions of
      -- `M.inducedProductDTMC σs τs`.
      have hstep_inv :
          ∀ (t : ℕ) (y z : ∀ i : Fin 2, (σs i).Mode × (τs i).Mode × TwoChainState m p m),
          ((y 0).2.1, (y 0).2.2) = sync1 t → (y 1).2.2 = sync2 t →
          0 < (M.inducedProductDTMC σs τs).prob y z →
          ((z 0).2.1, (z 0).2.2) = sync1 (t + 1) ∧ (z 1).2.2 = sync2 (t + 1) := by
        intro t y z h1 h2 hpos
        have hpos0 : 0 < (M.stutterInducedDTMC (σs 0) (τs 0)).prob (y 0) (z 0) := by
          rw [MDP.inducedProductDTMC_prob] at hpos
          by_contra hle; push Not at hle
          have hz0 : (M.stutterInducedDTMC (σs 0) (τs 0)).prob (y 0) (z 0) = 0 :=
            le_antisymm hle (DTMC.prob_nonneg _ _ _)
          have hp0 : ∏ j : Fin 2, (M.stutterInducedDTMC (σs j) (τs j)).prob (y j) (z j) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ 0) hz0
          linarith
        have hpos1 : 0 < (M.stutterInducedDTMC (σs 1) (τs 1)).prob (y 1) (z 1) := by
          rw [MDP.inducedProductDTMC_prob] at hpos
          by_contra hle; push Not at hle
          have hz1 : (M.stutterInducedDTMC (σs 1) (τs 1)).prob (y 1) (z 1) = 0 :=
            le_antisymm hle (DTMC.prob_nonneg _ _ _)
          have hp0 : ∏ j : Fin 2, (M.stutterInducedDTMC (σs j) (τs j)).prob (y j) (z j) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ 1) hz1
          linarith
        have hz1 : (z 1).2.2 = sync2 (t + 1) := by
          have hsupp : z 1 ∈ ((M.stutterInducedDTMC (σs 1) (τs 1)).chain (y 1)).support := by
            rw [PMF.mem_support_iff, ← DTMC.prob_pos_iff]; exact hpos1
          rw [← M.stutterStepDTMC_chain_map_proj (σs 1) (τs 1)
              ((y 1).1, (y 1).2.1, (y 1).2.2, .proceed),
            PMF.mem_support_map_iff] at hsupp
          rcases hsupp with ⟨w, hw, hw_eq⟩
          have hw_pos : 0 < (M.stutterStepDTMC (σs 1) (τs 1)).prob
              ((y 1).1, (y 1).2.1, (y 1).2.2, .proceed) w :=
            (DTMC.prob_pos_iff _ _ _).2 ((PMF.mem_support_iff _ _).1 hw)
          have hspec := M.stutterStepDTMC_step_spec (σs 1) (τs 1)
            ((y 1).1, (y 1).2.1, (y 1).2.2, .proceed) w hw_pos
          cases hd : w.2.2.2 with
          | stutter =>
            rcases hspec.1 hd with ⟨α, _, hτs, _, _, _⟩
            let q1 : (StutterScheduler.trivial.{0} M).Mode := (y 1).2.1
            have hτs' : (StutterScheduler.trivial.{0} M).act q1 (y 1).2.2 α .stutter > 0 :=
              hτs
            rw [StutterScheduler.trivial_act_stutter] at hτs'
            linarith
          | proceed =>
            rcases hspec.2 hd with ⟨α, _, _, htr, _, _⟩
            cases α
            rw [show (M.trans (y 1).2.2 () w.2.2.1) = _ from detMDP_trans _ _ _ _] at htr
            have hw_s : w.2.2.1 = twoChainNext hm hm (y 1).2.2 := by
              classical split_ifs at htr with heq <;> [exact heq; linarith]
            have hz_s : (z 1).2.2 = w.2.2.1 := by
              have := congrArg (fun p => p.2.2) hw_eq; exact this.symm
            rw [hz_s, hw_s, h2]
            exact (Function.iterate_succ_apply' _ t (.start2 : TwoChainState m p m)).symm
        have hz0 : ((z 0).2.1, (z 0).2.2) = sync1 (t + 1) := by
          have hsupp : z 0 ∈ ((M.stutterInducedDTMC (σs 0) (τs 0)).chain (y 0)).support := by
            rw [PMF.mem_support_iff, ← DTMC.prob_pos_iff]; exact hpos0
          rw [← M.stutterStepDTMC_chain_map_proj (σs 0) (τs 0)
              ((y 0).1, (y 0).2.1, (y 0).2.2, .proceed),
            PMF.mem_support_map_iff] at hsupp
          rcases hsupp with ⟨w, hw, hw_eq⟩
          have hw_pos : 0 < (M.stutterStepDTMC (σs 0) (τs 0)).prob
              ((y 0).1, (y 0).2.1, (y 0).2.2, .proceed) w :=
            (DTMC.prob_pos_iff _ _ _).2 ((PMF.mem_support_iff _ _).1 hw)
          have hspec := M.stutterStepDTMC_step_spec (σs 0) (τs 0)
            ((y 0).1, (y 0).2.1, (y 0).2.2, .proceed) w hw_pos
          have hz_eq : ((z 0).2.1, (z 0).2.2) = (w.2.1, w.2.2.1) := by
            have hq := congrArg (fun p => p.2.1) hw_eq
            have hs := congrArg (fun p => p.2.2) hw_eq
            exact Prod.ext hq.symm hs.symm
          rw [hz_eq]
          have hstep_c : (w.2.1, w.2.2.1) =
              if hlt : (y 0).2.1.1 < (c.dur (y 0).2.2 ()).1 then
                (⟨(y 0).2.1.1 + 1, lt_of_le_of_lt hlt (c.dur (y 0).2.2 ()).2⟩, (y 0).2.2)
              else (⟨0, hp⟩, twoChainNext hm hm (y 0).2.2) := by
            cases hd : w.2.2.2 with
            | stutter =>
              rcases hspec.1 hd with ⟨α, _, hτs, _, hm_eq, hs_eq⟩
              cases α
              let j0 : Fin p := (y 0).2.1
              change 0 < c.toStutterScheduler.act j0 (y 0).2.2 () .stutter at hτs
              change w.2.1 = c.toStutterScheduler.modef j0 (y 0).2.2 () at hm_eq
              simp only [CountingStutterScheduler.toStutterScheduler_act_stutter,
                CountingStutterScheduler.toStutterScheduler_modef] at hτs hm_eq
              split_ifs at hτs with hlt
              · dsimp only [j0] at hlt hm_eq
                simp only [hlt, ↓reduceDIte] at hm_eq ⊢
                exact Prod.ext hm_eq hs_eq
              · linarith
            | proceed =>
              rcases hspec.2 hd with ⟨α, _, hτp, htr, _, hm_eq⟩
              cases α
              let j0 : Fin p := (y 0).2.1
              change 0 < c.toStutterScheduler.act j0 (y 0).2.2 () .proceed at hτp
              change w.2.1 = c.toStutterScheduler.modef j0 (y 0).2.2 () at hm_eq
              simp only [CountingStutterScheduler.toStutterScheduler_act_proceed,
                CountingStutterScheduler.toStutterScheduler_modef] at hτp hm_eq
              split_ifs at hτp with hlt
              · linarith
              · dsimp only [j0] at hlt hm_eq
                simp only [hlt, ↓reduceDIte] at hm_eq ⊢
                rw [show (M.trans (y 0).2.2 () w.2.2.1) = _ from detMDP_trans _ _ _ _] at htr
                have hs_eq : w.2.2.1 = twoChainNext hm hm (y 0).2.2 := by
                  classical split_ifs at htr with heq <;> [exact heq; linarith]
                exact Prod.ext hm_eq hs_eq
          rw [hstep_c]
          have h1_fst : (y 0).2.1 = (sync1 t).1 := congrArg Prod.fst h1
          have h1_snd : (y 0).2.2 = (sync1 t).2 := congrArg Prod.snd h1
          rw [h1_fst, h1_snd]
          cases t with
          | zero =>
            simp [sync1, c, twoChainNext, hp, hm]; rfl
          | succ t =>
            simp only [sync1, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            by_cases hdiv : t / (p + 1) < m
            · simp only [hdiv, ↓reduceDIte]
              by_cases hrem : t % (p + 1) < p
              · simp only [hrem, ↓reduceDIte, c]
                by_cases hlt : t % (p + 1) < p - 1
                · have hrem1 : t % (p + 1) + 1 < p := by omega
                  have hq : (t + 1) / (p + 1) = t / (p + 1) := by
                    have hdv := Nat.div_add_mod t (p + 1)
                    have he : t + 1 = (p + 1) * (t / (p + 1)) + (t % (p + 1) + 1) := by omega
                    rw [he, Nat.mul_add_div (show 0 < p + 1 by omega),
                      Nat.div_eq_of_lt (show t % (p + 1) + 1 < p + 1 by omega), add_zero]
                  have hr : (t + 1) % (p + 1) = t % (p + 1) + 1 := by
                    have hdv := Nat.div_add_mod t (p + 1)
                    have he : t + 1 = (p + 1) * (t / (p + 1)) + (t % (p + 1) + 1) := by omega
                    rw [he, Nat.mul_add_mod,
                      Nat.mod_eq_of_lt (show t % (p + 1) + 1 < p + 1 by omega)]
                  simp [hlt, hq, hr, hdiv, hrem1]; rfl
                · have hrem_eq : t % (p + 1) = p - 1 := by omega
                  have hq : (t + 1) / (p + 1) = t / (p + 1) := by
                    have hdv := Nat.div_add_mod t (p + 1)
                    have he : t + 1 = (p + 1) * (t / (p + 1)) + p := by omega
                    rw [he, Nat.mul_add_div (show 0 < p + 1 by omega),
                      Nat.div_eq_of_lt (show p < p + 1 by omega), add_zero]
                  have hr : (t + 1) % (p + 1) = p := by
                    have hdv := Nat.div_add_mod t (p + 1)
                    have he : t + 1 = (p + 1) * (t / (p + 1)) + p := by omega
                    rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt (show p < p + 1 by omega)]
                  simp [hlt, twoChainNext, hq, hr, hdiv]; rfl
              · have hrem_eq : t % (p + 1) = p := by
                  have := Nat.mod_lt t (show 0 < p + 1 by omega); omega
                have he : t + 1 = (p + 1) * (t / (p + 1) + 1) := by
                  have hdv := Nat.div_add_mod t (p + 1); nlinarith
                have hq : (t + 1) / (p + 1) = t / (p + 1) + 1 := by
                  rw [he, Nat.mul_div_cancel_left _ (show 0 < p + 1 by omega)]
                have hr : (t + 1) % (p + 1) = 0 := by
                  rw [he, Nat.mul_mod_right]
                simp only [hrem, ↓reduceDIte, c, Nat.not_lt_zero, twoChainNext, hq, hr, hp]
                split_ifs <;> rfl
            · have hdiv1 : ¬ ((t + 1) / (p + 1) < m) := by
                have hle : t / (p + 1) ≤ (t + 1) / (p + 1) := Nat.div_le_div_right (Nat.le_succ t)
                omega
              simp [hdiv, hdiv1, c, twoChainNext]; rfl
        exact ⟨hz0, hz1⟩
      have hinv : ∀ y, (M.inducedProductDTMC σs τs).Reachable x₀ y →
          ∃ t : ℕ, ((y 0).2.1, (y 0).2.2) = sync1 t ∧ (y 1).2.2 = sync2 t := by
        intro y hr
        rw [DTMC.reachable_iff] at hr
        rcases hr with ⟨w, rfl⟩
        suffices ∀ (k : ℕ) (hk : k ≤ w.len),
            (((w.states ⟨k, Nat.lt_succ_of_le hk⟩ 0).2.1,
              (w.states ⟨k, Nat.lt_succ_of_le hk⟩ 0).2.2) = sync1 k ∧
              (w.states ⟨k, Nat.lt_succ_of_le hk⟩ 1).2.2 = sync2 k) from
          ⟨w.len, this w.len le_rfl⟩
        intro k hk
        induction k with
        | zero =>
          have h0 : w.states ⟨0, Nat.lt_succ_of_le hk⟩ = x₀ := w.start_eq
          rw [h0]; exact ⟨rfl, rfl⟩
        | succ k ih =>
          rcases ih (Nat.le_of_succ_le hk) with ⟨h1, h2⟩
          exact hstep_inv k _ _ h1 h2 (w.step_pos ⟨k, hk⟩)
      intro y hr
      rcases hinv y hr with ⟨t, h1, h2⟩
      simp only [DTMC.satNQ_and, DTMC.satNQ_iff, DTMC.satNQ_atom,
        MDP.inducedProductDTMC_label_iff]
      simp only [M, twoChainMDP, detMDP_label]
      have h1' : (y 0).2.2 = (sync1 t).2 := congrArg Prod.snd h1
      rw [h1', h2]
      exact hsync_match t
    · -- `¬ (s₁ = start1 ∧ s₂ = start2)`: antecedent `start₁_0 ∧ start₂_1` is false!
      refine ⟨StutterScheduler.trivial.{0} M, M.isFairStutter_trivial σ,
        StutterScheduler.trivial.{0} M, M.isFairStutter_trivial σ, ?_⟩
      rw [DTMC.satNQ_imp, DTMC.satNQ_and, DTMC.satNQ_atom, DTMC.satNQ_atom,
        MDP.inducedProductDTMC_label_iff, MDP.inducedProductDTMC_label_iff]
      rintro ⟨h1, h2⟩
      exfalso
      apply hs
      have h1' : (3 : Fin 5) ∈ twoChainLabel s₁ := by
        change (3 : Fin 5) ∈ M.label s₁ at h1
        simpa [M, twoChainMDP, detMDP_label] using h1
      have h2' : (4 : Fin 5) ∈ twoChainLabel s₂ := by
        change (4 : Fin 5) ∈ M.label s₂ at h2
        simpa [M, twoChainMDP, detMDP_label] using h2
      have hs1 : s₁ = .start1 := by
        cases s₁ with
        | start1 => rfl
        | c1 _ b => cases b <;> simp [twoChainLabel] at h1'
        | start2 => simp [twoChainLabel] at h1'
        | c2 _ k => simp only [twoChainLabel] at h1'; split_ifs at h1' <;> simp at h1'
        | sink => simp [twoChainLabel] at h1'
      have hs2 : s₂ = .start2 := by
        cases s₂ with
        | start1 => simp [twoChainLabel] at h2'
        | c1 _ b => cases b <;> simp [twoChainLabel] at h2'
        | start2 => rfl
        | c2 _ k => simp only [twoChainLabel] at h2'; split_ifs at h2' <;> simp at h2'
        | sink => simp [twoChainLabel] at h2'
      exact ⟨hs1, hs2⟩

end AHyperPCTLTruth

end Papers.arxiv_2307_05282

end
