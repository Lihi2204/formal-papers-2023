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

public import Papers.arxiv_2305_13706.MDP
public import Papers.arxiv_2305_13706.CriticNetwork

/-!
# Partial Monotonicity of the Action-Value Function

Formalizes Section IV (`\label{sec: proof of monotonicity}`, Theorem 1 `\label{theo: AoI}`,
Theorem 2 `\label{theo: channel}`, Eqs. 16–27) and the discrete-state Type II penalty bridge of
Section V-B2 (`\label{eq: MD error}`, `\label{eq: J set}`) of Chen, Liu, Quevedo, Li, and Vucetic
(`arXiv:2305.13706v1`) under standard Lean axioms:
- Expectation comparison lemmas `restExpectation_updateAoI_le` and `restExpectation_one_le_succ`
  comparing one-step continuation expectations across AoI updates and reception-vs-drop branches.
- General Bellman-coupled Q-monotonicity theorems (`bellmanQ_antitone_aoi`,
  `bellmanQ_antitone_aoi_vec`, `bellmanQ_updateChannel_sub`, `bellmanQ_antitone_channel_of_eq`,
  `bellmanQ_eq_of_ne_channel`, `bellmanQ_antitone_channel`, `bellmanQ_antitone_channel_vec`,
  `bellmanQ_antitone_state`) valid for any value pair `(V, Q)` satisfying the one-step Bellman
  relation with `V` antitone in each device's AoI coordinate.
- Concrete instantiations (`optQ_antitone_aoi`, `optQ_antitone_aoi_vec`,
  `optQ_antitone_channel_of_eq`, `optQ_eq_of_ne_channel`, `optQ_antitone_channel`,
  `optQ_antitone_channel_vec`, `optQ_antitone_state`, `optQ_eq_of_not_mem_effectiveIndexSet`, and
  their finite-horizon `optQFin` counterparts) for the optimal action-value functions `optQ` and
  `optQFin`.
- Order-preserving discrete-state decoding (`decodeAoI`, `decodeChannel`, `decodeState`) and the
  encoded optimal Q-function bridge `optQEncoded` proving that the optimal Q-function satisfies
  vanishing Type II monotonicity penalties globally and over `effectiveIndexSet a`, with zero
  one-step increment along inactive channel coordinates.

## Main declarations

- `Papers.«arxiv-2305.13706».restExpectation_updateAoI_le`
- `Papers.«arxiv-2305.13706».restExpectation_one_le_succ`
- `Papers.«arxiv-2305.13706».bellmanQ_antitone_aoi`
- `Papers.«arxiv-2305.13706».bellmanQ_antitone_aoi_vec`
- `Papers.«arxiv-2305.13706».bellmanQ_updateChannel_sub`
- `Papers.«arxiv-2305.13706».bellmanQ_antitone_channel_of_eq`
- `Papers.«arxiv-2305.13706».bellmanQ_eq_of_ne_channel`
- `Papers.«arxiv-2305.13706».bellmanQ_antitone_channel`
- `Papers.«arxiv-2305.13706».bellmanQ_antitone_channel_vec`
- `Papers.«arxiv-2305.13706».bellmanQ_antitone_state`
- `Papers.«arxiv-2305.13706».optQ_antitone_aoi`
- `Papers.«arxiv-2305.13706».optQ_antitone_aoi_vec`
- `Papers.«arxiv-2305.13706».optQ_antitone_channel_of_eq`
- `Papers.«arxiv-2305.13706».optQ_eq_of_ne_channel`
- `Papers.«arxiv-2305.13706».optQ_antitone_channel`
- `Papers.«arxiv-2305.13706».optQ_antitone_channel_vec`
- `Papers.«arxiv-2305.13706».optQ_antitone_state`
- `Papers.«arxiv-2305.13706».optQ_eq_of_not_mem_effectiveIndexSet`
- `Papers.«arxiv-2305.13706».optQFin_antitone_aoi`
- `Papers.«arxiv-2305.13706».optQFin_antitone_channel_of_eq`
- `Papers.«arxiv-2305.13706».optQFin_eq_of_ne_channel`
- `Papers.«arxiv-2305.13706».optQFin_antitone_channel`
- `Papers.«arxiv-2305.13706».optQFin_antitone_channel_vec`
- `Papers.«arxiv-2305.13706».optQFin_antitone_state`
- `Papers.«arxiv-2305.13706».decodeAoI`, `Papers.«arxiv-2305.13706».decodeChannel`,
  `Papers.«arxiv-2305.13706».decodeState`, `Papers.«arxiv-2305.13706».decodeState_encodeState`,
  `Papers.«arxiv-2305.13706».decodeState_mono`
- `Papers.«arxiv-2305.13706».encodeAction_injective`
- `Papers.«arxiv-2305.13706».optQEncoded`, `Papers.«arxiv-2305.13706».optQEncoded_apply_encode`,
  `Papers.«arxiv-2305.13706».optQEncoded_antitone`,
  `Papers.«arxiv-2305.13706».optQEncoded_typeIIPenalty_eq_zero`,
  `Papers.«arxiv-2305.13706».optQEncoded_typeIIPenalty_encode_eq_zero`,
  `Papers.«arxiv-2305.13706».optQEncoded_stateIncrement_eq_zero_of_not_mem`
-/

public section

namespace Papers.arxiv_2305_13706

open Finset
open scoped BigOperators

/-! ### 1. Continuation expectation comparison lemmas -/

section ContinuationExpectations

variable {N M hHat : ℕ}

private theorem antitone_aoi_of_updateAoI {V : SchedulingState N M hHat → ℝ}
    (hV_aoi : ∀ (τ : AoIState N) (H : ChannelState N M hHat) (n : Fin N) (τn' : ℕ+),
      τ n ≤ τn' → V (updateAoI τ n τn', H) ≤ V (τ, H))
    {τ₁ τ₂ : AoIState N} (H : ChannelState N M hHat) (hτ : τ₁ ≤ τ₂) :
    V (τ₂, H) ≤ V (τ₁, H) := by
  let blend : ℕ → AoIState N := fun k i ↦ if i.1 < k then τ₂ i else τ₁ i
  have hstep : ∀ k ≤ N, V (blend k, H) ≤ V (τ₁, H) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : blend 0 = τ₁ := funext fun i ↦ by simp [blend]
      rw [h0]
    | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hk
      let n : Fin N := ⟨k, hkN⟩
      have hupd : blend (k + 1) = updateAoI (blend k) n (τ₂ n) := by
        ext i
        by_cases hi : i = n
        · subst hi
          simp [blend, n]
        · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
          have hlt : (i.1 < k + 1) ↔ (i.1 < k) := by omega
          simp [blend, hi, hlt]
      have hcoord : blend k n ≤ τ₂ n := by
        simpa [blend, n] using hτ n
      rw [hupd]
      exact (hV_aoi (blend k) H n (τ₂ n) hcoord).trans (ih (Nat.le_of_succ_le hk))
  have hN : blend N = τ₂ := funext fun i ↦ by simp [blend, i.2]
  rw [← hN]
  exact hstep N le_rfl

private theorem restExpectation_mono (env : ChannelEnvironment N M hHat)
    (τ₁ τ₂ : AoIState N) (H : ChannelState N M hHat) (a : SchedulingAction N M)
    (n : Fin N) (τPlus₁ τPlus₂ : ℕ+) (f : SchedulingState N M hHat → ℝ)
    (hf : ∀ (rxRest : {k : Fin N // k ≠ n} → Bool) (H' : ChannelState N M hHat),
      let rx : Fin N → Bool := fun k ↦ if h : k = n then false else rxRest ⟨k, h⟩
      f (updateAoI (nextAoI τ₁ rx) n τPlus₁, H') ≤
        f (updateAoI (nextAoI τ₂ rx) n τPlus₂, H')) :
    env.restExpectation τ₁ H a n τPlus₁ f ≤ env.restExpectation τ₂ H a n τPlus₂ f := by
  refine Finset.sum_le_sum fun rxRest _ ↦ Finset.sum_le_sum fun H' _ ↦ ?_
  have hw : 0 ≤ (env.restReceptionWeight H a n rxRest).toReal * (env.channelPMF H').toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  exact mul_le_mul_of_nonneg_left (hf rxRest H') hw

/-- Increasing device `n`'s current AoI from `τ n` to `τn'` decreases (or preserves) the
rest-of-devices continuation expectation `restExpectation` whenever `V` is antitone in each
device's AoI coordinate. -/
theorem restExpectation_updateAoI_le (env : ChannelEnvironment N M hHat)
    {V : SchedulingState N M hHat → ℝ}
    (hV_aoi : ∀ (τ : AoIState N) (H : ChannelState N M hHat) (n : Fin N) (τn' : ℕ+),
      τ n ≤ τn' → V (updateAoI τ n τn', H) ≤ V (τ, H))
    {τ : AoIState N} (H : ChannelState N M hHat) (a : SchedulingAction N M)
    (n : Fin N) {τn' : ℕ+} (hτn : τ n ≤ τn') (τPlus : ℕ+) :
    env.restExpectation (updateAoI τ n τn') H a n τPlus V ≤
      env.restExpectation τ H a n τPlus V := by
  refine restExpectation_mono env (updateAoI τ n τn') τ H a n τPlus τPlus V fun rxRest H' ↦ ?_
  dsimp only
  let rx : Fin N → Bool := fun k ↦ if h : k = n then false else rxRest ⟨k, h⟩
  have hnext : nextAoI τ rx ≤ nextAoI (updateAoI τ n τn') rx :=
    nextAoI_mono (le_updateAoI τ n hτn) rx
  have haoi : updateAoI (nextAoI τ rx) n τPlus ≤
      updateAoI (nextAoI (updateAoI τ n τn') rx) n τPlus := by
    intro k
    by_cases hk : k = n
    · subst hk
      simp
    · simp only [updateAoI_of_ne _ hk]
      exact hnext k
  exact antitone_aoi_of_updateAoI hV_aoi H' haoi

/-- Increasing the fixed post-transition AoI of device `n` increases (or preserves) the
rest-of-devices continuation expectation `restExpectation` in the antitone direction. -/
private theorem restExpectation_antitone_nextAoI (env : ChannelEnvironment N M hHat)
    {V : SchedulingState N M hHat → ℝ}
    (hV_aoi : ∀ (τ : AoIState N) (H : ChannelState N M hHat) (n : Fin N) (τn' : ℕ+),
      τ n ≤ τn' → V (updateAoI τ n τn', H) ≤ V (τ, H))
    (τ : AoIState N) (H : ChannelState N M hHat) (a : SchedulingAction N M)
    (n : Fin N) {τ₁ τ₂ : ℕ+} (hτ : τ₁ ≤ τ₂) :
    env.restExpectation τ H a n τ₂ V ≤ env.restExpectation τ H a n τ₁ V := by
  refine restExpectation_mono env τ τ H a n τ₂ τ₁ V fun rxRest H' ↦ ?_
  dsimp only
  let τBase := nextAoI τ (fun k ↦ if h : k = n then false else rxRest ⟨k, h⟩)
  have hcoord : (updateAoI τBase n τ₁) n ≤ τ₂ := by
    simpa only [updateAoI_self] using hτ
  have heq : updateAoI τBase n τ₂ = updateAoI (updateAoI τBase n τ₁) n τ₂ :=
    (updateAoI_updateAoI_self τBase n τ₁ τ₂).symm
  rw [heq]
  exact hV_aoi (updateAoI τBase n τ₁) H' n τ₂ hcoord

/-- Comparing the packet-drop branch (`τ n + 1`) against the successful-reception branch (`1`)
in `restExpectation` (`\label{ineq: pV' < pV channel 2}`). -/
theorem restExpectation_one_le_succ (env : ChannelEnvironment N M hHat)
    {V : SchedulingState N M hHat → ℝ}
    (hV_aoi : ∀ (τ : AoIState N) (H : ChannelState N M hHat) (n : Fin N) (τn' : ℕ+),
      τ n ≤ τn' → V (updateAoI τ n τn', H) ≤ V (τ, H))
    (τ : AoIState N) (H : ChannelState N M hHat) (a : SchedulingAction N M) (n : Fin N) :
    env.restExpectation τ H a n (τ n + 1) V ≤ env.restExpectation τ H a n 1 V :=
  restExpectation_antitone_nextAoI env hV_aoi τ H a n one_le

end ContinuationExpectations

/-! ### 2. General Bellman-coupled Q-monotonicity theorems -/

section BellmanMonotonicity

variable {N M hHat : ℕ}

/-- General Bellman-coupled Theorem on AoI monotonicity (`\label{theo: AoI}`,
`\label{ineq: Q aoi}`): for any value pair `(V, Q)` satisfying the one-step Bellman equation
with `0 ≤ γ` and `V` antitone in each device's AoI coordinate, increasing device `n`'s AoI
from `τ n` to `τn'` does not increase `Q (τ, H) a`. -/
theorem bellmanQ_antitone_aoi (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ : 0 ≤ γ) {V : SchedulingState N M hHat → ℝ}
    {Q : SchedulingState N M hHat → SchedulingAction N M → ℝ}
    (hBellman : ∀ s a, Q s a = c.reward s + γ * env.stateExpectation s a V)
    (hV_aoi : ∀ (τ : AoIState N) (H : ChannelState N M hHat) (n : Fin N) (τn' : ℕ+),
      τ n ≤ τn' → V (updateAoI τ n τn', H) ≤ V (τ, H))
    (a : SchedulingAction N M) (n : Fin N) (τ : AoIState N) {τn' : ℕ+}
    (hτn : τ n ≤ τn') (H : ChannelState N M hHat) :
    Q (updateAoI τ n τn', H) a ≤ Q (τ, H) a := by
  rw [hBellman (updateAoI τ n τn', H) a, hBellman (τ, H) a,
    env.stateExpectation_split (updateAoI τ n τn') H a n V,
    env.stateExpectation_split τ H a n V, updateAoI_self]
  have hrew : c.reward (M := M) (hHat := hHat) (updateAoI τ n τn', H) ≤ c.reward (τ, H) :=
    c.reward_antitone H (le_updateAoI τ n hτn)
  have hp0 : 0 ≤ env.deviceDropProb H n (a n) := env.deviceDropProb_nonneg H n (a n)
  have hp1 : 0 ≤ 1 - env.deviceDropProb H n (a n) :=
    sub_nonneg.mpr (env.deviceDropProb_le_one H n (a n))
  have hrest1 : env.restExpectation (updateAoI τ n τn') H a n 1 V ≤
      env.restExpectation τ H a n 1 V :=
    restExpectation_updateAoI_le env hV_aoi H a n hτn 1
  have hrest2_step1 : env.restExpectation (updateAoI τ n τn') H a n (τn' + 1) V ≤
      env.restExpectation (updateAoI τ n τn') H a n (τ n + 1) V :=
    restExpectation_antitone_nextAoI env hV_aoi (updateAoI τ n τn') H a n
      (add_le_add_left hτn 1)
  have hrest2_step2 : env.restExpectation (updateAoI τ n τn') H a n (τ n + 1) V ≤
      env.restExpectation τ H a n (τ n + 1) V :=
    restExpectation_updateAoI_le env hV_aoi H a n hτn (τ n + 1)
  have hrest2 : env.restExpectation (updateAoI τ n τn') H a n (τn' + 1) V ≤
      env.restExpectation τ H a n (τ n + 1) V :=
    hrest2_step1.trans hrest2_step2
  have hexp :
      (1 - env.deviceDropProb H n (a n)) *
        env.restExpectation (updateAoI τ n τn') H a n 1 V +
      env.deviceDropProb H n (a n) *
        env.restExpectation (updateAoI τ n τn') H a n (τn' + 1) V ≤
      (1 - env.deviceDropProb H n (a n)) * env.restExpectation τ H a n 1 V +
      env.deviceDropProb H n (a n) * env.restExpectation τ H a n (τ n + 1) V :=
    add_le_add (mul_le_mul_of_nonneg_left hrest1 hp1) (mul_le_mul_of_nonneg_left hrest2 hp0)
  linarith [mul_le_mul_of_nonneg_left hexp hγ]

/-- Vector AoI antitonicity for any Bellman-coupled pair `(V, Q)`. -/
theorem bellmanQ_antitone_aoi_vec (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ : 0 ≤ γ) {V : SchedulingState N M hHat → ℝ}
    {Q : SchedulingState N M hHat → SchedulingAction N M → ℝ}
    (hBellman : ∀ s a, Q s a = c.reward s + γ * env.stateExpectation s a V)
    (hV_aoi : ∀ (τ : AoIState N) (H : ChannelState N M hHat) (n : Fin N) (τn' : ℕ+),
      τ n ≤ τn' → V (updateAoI τ n τn', H) ≤ V (τ, H))
    {τ₁ τ₂ : AoIState N} (H : ChannelState N M hHat) (a : SchedulingAction N M)
    (hτ : τ₁ ≤ τ₂) :
    Q (τ₂, H) a ≤ Q (τ₁, H) a := by
  let blend : ℕ → AoIState N := fun k i ↦ if i.1 < k then τ₂ i else τ₁ i
  have hstep : ∀ k ≤ N, Q (blend k, H) a ≤ Q (τ₁, H) a := by
    intro k hk
    induction k with
    | zero =>
      have h0 : blend 0 = τ₁ := funext fun i ↦ by simp [blend]
      rw [h0]
    | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hk
      let n : Fin N := ⟨k, hkN⟩
      have hupd : blend (k + 1) = updateAoI (blend k) n (τ₂ n) := by
        ext i
        by_cases hi : i = n
        · subst hi
          simp [blend, n]
        · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
          have hlt : (i.1 < k + 1) ↔ (i.1 < k) := by omega
          simp [blend, hi, hlt]
      have hcoord : blend k n ≤ τ₂ n := by
        simpa [blend, n] using hτ n
      rw [hupd]
      exact (bellmanQ_antitone_aoi env c hγ hBellman hV_aoi a n (blend k) hcoord H).trans
        (ih (Nat.le_of_succ_le hk))
  have hN : blend N = τ₂ := funext fun i ↦ by simp [blend, i.2]
  rw [← hN]
  exact hstep N le_rfl

/-- Exact single-link channel perturbation identity (`\label{ineq: pV' < pV channel 2}`):
changing `H n m` to `h'` alters `Q (τ, H) a` by `γ` times the change in device `n`'s packet
drop probability times the continuation value difference between drop (`τ n + 1`) and
reception (`1`). -/
theorem bellmanQ_updateChannel_sub (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    (γ : ℝ) {V : SchedulingState N M hHat → ℝ}
    {Q : SchedulingState N M hHat → SchedulingAction N M → ℝ}
    (hBellman : ∀ s a, Q s a = c.reward s + γ * env.stateExpectation s a V)
    (τ : AoIState N) (H : ChannelState N M hHat) (a : SchedulingAction N M)
    (n : Fin N) (m : Fin M) (h' : Fin hHat) :
    Q (τ, updateChannel H n m h') a - Q (τ, H) a =
      γ * (env.deviceDropProb (updateChannel H n m h') n (a n) -
        env.deviceDropProb H n (a n)) *
        (env.restExpectation τ H a n (τ n + 1) V - env.restExpectation τ H a n 1 V) := by
  rw [hBellman (τ, updateChannel H n m h') a, hBellman (τ, H) a,
    env.stateExpectation_split τ (updateChannel H n m h') a n V,
    env.stateExpectation_split τ H a n V,
    env.restExpectation_updateChannel, env.restExpectation_updateChannel]
  have hrew : c.reward (M := M) (hHat := hHat) (τ, updateChannel H n m h') =
      c.reward (τ, H) := rfl
  rw [hrew]
  ring

/-- General Bellman-coupled Theorem on channel monotonicity, active-link case
(`\label{theo: channel}`, `\label{ineq: Q channel}`): when device `n` is scheduled on channel `m`
(`a n = m.succ`), increasing `H n m` to `h'` does not increase `Q (τ, H) a`. -/
theorem bellmanQ_antitone_channel_of_eq (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ : 0 ≤ γ) {V : SchedulingState N M hHat → ℝ}
    {Q : SchedulingState N M hHat → SchedulingAction N M → ℝ}
    (hBellman : ∀ s a, Q s a = c.reward s + γ * env.stateExpectation s a V)
    (hV_aoi : ∀ (τ : AoIState N) (H : ChannelState N M hHat) (n : Fin N) (τn' : ℕ+),
      τ n ≤ τn' → V (updateAoI τ n τn', H) ≤ V (τ, H))
    {τ : AoIState N} {H : ChannelState N M hHat} {a : SchedulingAction N M}
    {n : Fin N} {m : Fin M} (ha : a n = m.succ) {h' : Fin hHat} (hh : H n m ≤ h') :
    Q (τ, updateChannel H n m h') a ≤ Q (τ, H) a := by
  rw [← sub_nonpos, bellmanQ_updateChannel_sub env c γ hBellman τ H a n m h', ha,
    ChannelEnvironment.deviceDropProb_succ, ChannelEnvironment.deviceDropProb_succ,
    updateChannel_self]
  have hp : 0 ≤ env.dropProb n m h' - env.dropProb n m (H n m) :=
    sub_nonneg.mpr (env.dropProb_mono n m hh)
  have hR : env.restExpectation τ H a n (τ n + 1) V - env.restExpectation τ H a n 1 V ≤ 0 :=
    sub_nonpos.mpr (restExpectation_one_le_succ env hV_aoi τ H a n)
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hγ hp) hR

/-- General Bellman-coupled Theorem on channel monotonicity, inactive-link invariance
(`\label{theo: channel}`, `\label{eq: Q channel}`): when device `n` is not scheduled on channel
`m` (`a n ≠ m.succ`), perturbing `H n m` to `h'` leaves `Q (τ, H) a` unchanged. -/
theorem bellmanQ_eq_of_ne_channel (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    (γ : ℝ) {V : SchedulingState N M hHat → ℝ}
    {Q : SchedulingState N M hHat → SchedulingAction N M → ℝ}
    (hBellman : ∀ s a, Q s a = c.reward s + γ * env.stateExpectation s a V)
    {τ : AoIState N} {H : ChannelState N M hHat} {a : SchedulingAction N M}
    {n : Fin N} {m : Fin M} (ha : a n ≠ m.succ) (h' : Fin hHat) :
    Q (τ, updateChannel H n m h') a = Q (τ, H) a := by
  rw [← sub_eq_zero, bellmanQ_updateChannel_sub env c γ hBellman τ H a n m h',
    env.deviceDropProb_updateChannel_ne (Or.inr ha), sub_self, mul_zero, zero_mul]

/-- General Bellman-coupled Theorem on channel monotonicity (`\label{theo: channel}`,
`\label{ineq: Q channel}`, `\label{eq: Q channel}`): unifying active-link antitonicity
(`a n = m.succ`) and inactive-link invariance (`a n ≠ m.succ`) for any `H n m ≤ h'`. -/
theorem bellmanQ_antitone_channel (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ : 0 ≤ γ) {V : SchedulingState N M hHat → ℝ}
    {Q : SchedulingState N M hHat → SchedulingAction N M → ℝ}
    (hBellman : ∀ s a, Q s a = c.reward s + γ * env.stateExpectation s a V)
    (hV_aoi : ∀ (τ : AoIState N) (H : ChannelState N M hHat) (n : Fin N) (τn' : ℕ+),
      τ n ≤ τn' → V (updateAoI τ n τn', H) ≤ V (τ, H))
    (τ : AoIState N) (H : ChannelState N M hHat) (a : SchedulingAction N M)
    (n : Fin N) (m : Fin M) {h' : Fin hHat} (hh : H n m ≤ h') :
    Q (τ, updateChannel H n m h') a ≤ Q (τ, H) a := by
  by_cases ha : a n = m.succ
  · exact bellmanQ_antitone_channel_of_eq env c hγ hBellman hV_aoi ha hh
  · exact le_of_eq (bellmanQ_eq_of_ne_channel env c γ hBellman ha h')

/-- Vector channel antitonicity for any Bellman-coupled pair `(V, Q)` (`\label{theo: channel}`).
-/
theorem bellmanQ_antitone_channel_vec (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ : 0 ≤ γ) {V : SchedulingState N M hHat → ℝ}
    {Q : SchedulingState N M hHat → SchedulingAction N M → ℝ}
    (hBellman : ∀ s a, Q s a = c.reward s + γ * env.stateExpectation s a V)
    (hV_aoi : ∀ (τ : AoIState N) (H : ChannelState N M hHat) (n : Fin N) (τn' : ℕ+),
      τ n ≤ τn' → V (updateAoI τ n τn', H) ≤ V (τ, H))
    (τ : AoIState N) {H₁ H₂ : ChannelState N M hHat} (a : SchedulingAction N M)
    (hH : H₁ ≤ H₂) :
    Q (τ, H₂) a ≤ Q (τ, H₁) a := by
  have hrow : ∀ (H : ChannelState N M hHat) (n : Fin N) {r₁ r₂ : Fin M → Fin hHat},
      r₁ ≤ r₂ → Q (τ, Function.update H n r₂) a ≤ Q (τ, Function.update H n r₁) a := by
    intro H n r₁ r₂ hr
    let rowBlend : ℕ → Fin M → Fin hHat := fun k m ↦ if m.1 < k then r₂ m else r₁ m
    have hstep : ∀ k ≤ M,
        Q (τ, Function.update H n (rowBlend k)) a ≤
          Q (τ, Function.update H n r₁) a := by
      intro k hk
      induction k with
      | zero =>
        have h0 : rowBlend 0 = r₁ := funext fun m ↦ by simp [rowBlend]
        rw [h0]
      | succ k ih =>
        have hkM : k < M := Nat.lt_of_succ_le hk
        let m : Fin M := ⟨k, hkM⟩
        have hupd : Function.update H n (rowBlend (k + 1)) =
            updateChannel (Function.update H n (rowBlend k)) n m (r₂ m) := by
          funext i j
          by_cases hi : i = n
          · subst hi
            by_cases hj : j = m
            · subst hj
              simp [rowBlend, m]
            · have hne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
              have hlt : (j.1 < k + 1) ↔ (j.1 < k) := by omega
              simp only [updateChannel_of_ne_col _ _ hj, Function.update_self, rowBlend, hlt]
          · simp [hi]
        have hcoord : (Function.update H n (rowBlend k)) n m ≤ r₂ m := by
          simpa [rowBlend, m] using hr m
        rw [hupd]
        exact (bellmanQ_antitone_channel env c hγ hBellman hV_aoi τ
          (Function.update H n (rowBlend k)) a n m hcoord).trans (ih (Nat.le_of_succ_le hk))
    have hM : rowBlend M = r₂ := funext fun m ↦ by simp [rowBlend, m.2]
    rw [← hM]
    exact hstep M le_rfl
  let matBlend : ℕ → ChannelState N M hHat := fun k n ↦ if n.1 < k then H₂ n else H₁ n
  have hmat : ∀ k ≤ N, Q (τ, matBlend k) a ≤ Q (τ, H₁) a := by
    intro k hk
    induction k with
    | zero =>
      have h0 : matBlend 0 = H₁ := funext fun n ↦ by simp [matBlend]
      rw [h0]
    | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hk
      let n : Fin N := ⟨k, hkN⟩
      have hupd1 : matBlend k = Function.update (matBlend k) n (H₁ n) := by
        funext i j
        by_cases hi : i = n
        · subst hi
          simp [matBlend, n]
        · simp [hi]
      have hupd2 : matBlend (k + 1) = Function.update (matBlend k) n (H₂ n) := by
        funext i j
        by_cases hi : i = n
        · subst hi
          simp [matBlend, n]
        · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
          have hlt : (i.1 < k + 1) ↔ (i.1 < k) := by omega
          simp [matBlend, hi, hlt]
      rw [hupd2]
      have hle : Q (τ, Function.update (matBlend k) n (H₂ n)) a ≤
          Q (τ, Function.update (matBlend k) n (H₁ n)) a := hrow (matBlend k) n (hH n)
      rw [← hupd1] at hle
      exact hle.trans (ih (Nat.le_of_succ_le hk))
  have hN : matBlend N = H₂ := funext fun n ↦ by simp [matBlend, n.2]
  rw [← hN]
  exact hmat N le_rfl

/-- Joint state antitonicity for any Bellman-coupled pair `(V, Q)` combining Theorem 1
(`\label{theo: AoI}`) and Theorem 2 (`\label{theo: channel}`). -/
theorem bellmanQ_antitone_state (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ : 0 ≤ γ) {V : SchedulingState N M hHat → ℝ}
    {Q : SchedulingState N M hHat → SchedulingAction N M → ℝ}
    (hBellman : ∀ s a, Q s a = c.reward s + γ * env.stateExpectation s a V)
    (hV_aoi : ∀ (τ : AoIState N) (H : ChannelState N M hHat) (n : Fin N) (τn' : ℕ+),
      τ n ≤ τn' → V (updateAoI τ n τn', H) ≤ V (τ, H))
    {s₁ s₂ : SchedulingState N M hHat} (a : SchedulingAction N M)
    (hs : s₁.1 ≤ s₂.1 ∧ s₁.2 ≤ s₂.2) :
    Q s₂ a ≤ Q s₁ a := by
  rcases s₁ with ⟨τ₁, H₁⟩
  rcases s₂ with ⟨τ₂, H₂⟩
  exact (bellmanQ_antitone_channel_vec env c hγ hBellman hV_aoi τ₂ a hs.2).trans
    (bellmanQ_antitone_aoi_vec env c hγ hBellman hV_aoi H₁ a hs.1)

end BellmanMonotonicity

/-! ### 3. Concrete instantiations for optimal infinite- and finite-horizon Q-functions -/

section OptimalQMonotonicity

variable {N M hHat : ℕ}

/-- Monotonicity of the optimal action-value function `optQ` with respect to a single device's
AoI coordinate (`\label{theo: AoI}`, `\label{ineq: Q aoi}`). -/
theorem optQ_antitone_aoi (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (a : SchedulingAction N M) (n : Fin N) (τ : AoIState N) {τn' : ℕ+}
    (hτn : τ n ≤ τn') (H : ChannelState N M hHat) :
    optQ env c γ (updateAoI τ n τn', H) a ≤ optQ env c γ (τ, H) a :=
  bellmanQ_antitone_aoi env c hγ₀ (optQ_eq_bellman env c γ)
    (fun τ' H' k _ hτk ↦ optV_updateAoI_le env c hγ₀ hc τ' H' k hτk) a n τ hτn H

/-- Vector AoI antitonicity of the optimal action-value function `optQ`
(`\label{theo: AoI}`). -/
theorem optQ_antitone_aoi_vec (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    {τ₁ τ₂ : AoIState N} (H : ChannelState N M hHat) (a : SchedulingAction N M)
    (hτ : τ₁ ≤ τ₂) :
    optQ env c γ (τ₂, H) a ≤ optQ env c γ (τ₁, H) a :=
  bellmanQ_antitone_aoi_vec env c hγ₀ (optQ_eq_bellman env c γ)
    (fun τ' H' k _ hτk ↦ optV_updateAoI_le env c hγ₀ hc τ' H' k hτk) H a hτ

/-- Monotonicity of the optimal action-value function `optQ` along an actively scheduled link
(`a n = m.succ`, `\label{theo: channel}`, `\label{ineq: Q channel}`). -/
theorem optQ_antitone_channel_of_eq (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    {τ : AoIState N} {H : ChannelState N M hHat} {a : SchedulingAction N M}
    {n : Fin N} {m : Fin M} (ha : a n = m.succ) {h' : Fin hHat} (hh : H n m ≤ h') :
    optQ env c γ (τ, updateChannel H n m h') a ≤ optQ env c γ (τ, H) a :=
  bellmanQ_antitone_channel_of_eq env c hγ₀ (optQ_eq_bellman env c γ)
    (fun τ' H' k _ hτk ↦ optV_updateAoI_le env c hγ₀ hc τ' H' k hτk) ha hh

/-- Invariance of the optimal action-value function `optQ` along an unscheduled link
(`a n ≠ m.succ`, `\label{theo: channel}`, `\label{eq: Q channel}`). -/
theorem optQ_eq_of_ne_channel (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    (γ : ℝ) [Nonempty (SchedulingAction N M)]
    {τ : AoIState N} {H : ChannelState N M hHat} {a : SchedulingAction N M}
    {n : Fin N} {m : Fin M} (ha : a n ≠ m.succ) (h' : Fin hHat) :
    optQ env c γ (τ, updateChannel H n m h') a = optQ env c γ (τ, H) a :=
  bellmanQ_eq_of_ne_channel env c γ (optQ_eq_bellman env c γ) ha h'

/-- Single-link channel antitonicity of the optimal action-value function `optQ`
(`\label{theo: channel}`). -/
theorem optQ_antitone_channel (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (τ : AoIState N) (H : ChannelState N M hHat) (a : SchedulingAction N M)
    (n : Fin N) (m : Fin M) {h' : Fin hHat} (hh : H n m ≤ h') :
    optQ env c γ (τ, updateChannel H n m h') a ≤ optQ env c γ (τ, H) a :=
  bellmanQ_antitone_channel env c hγ₀ (optQ_eq_bellman env c γ)
    (fun τ' H' k _ hτk ↦ optV_updateAoI_le env c hγ₀ hc τ' H' k hτk) τ H a n m hh

/-- Vector channel antitonicity of the optimal action-value function `optQ`
(`\label{theo: channel}`). -/
theorem optQ_antitone_channel_vec (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (τ : AoIState N) {H₁ H₂ : ChannelState N M hHat} (a : SchedulingAction N M)
    (hH : H₁ ≤ H₂) :
    optQ env c γ (τ, H₂) a ≤ optQ env c γ (τ, H₁) a :=
  bellmanQ_antitone_channel_vec env c hγ₀ (optQ_eq_bellman env c γ)
    (fun τ' H' k _ hτk ↦ optV_updateAoI_le env c hγ₀ hc τ' H' k hτk) τ a hH

/-- Joint state antitonicity of the optimal action-value function `optQ` combining Theorem 1
(`\label{theo: AoI}`) and Theorem 2 (`\label{theo: channel}`). -/
theorem optQ_antitone_state (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    {s₁ s₂ : SchedulingState N M hHat} (a : SchedulingAction N M)
    (hs : s₁.1 ≤ s₂.1 ∧ s₁.2 ≤ s₂.2) :
    optQ env c γ s₂ a ≤ optQ env c γ s₁ a :=
  bellmanQ_antitone_state env c hγ₀ (optQ_eq_bellman env c γ)
    (fun τ' H' k _ hτk ↦ optV_updateAoI_le env c hγ₀ hc τ' H' k hτk) a hs

/-- Any channel coordinate outside `effectiveIndexSet a` (`\label{eq: J set}`) leaves
`optQ env c γ (τ, H) a` invariant under arbitrary updates, justifying pruning inactive channel
coordinates in stochastic monotonicity regularization. -/
theorem optQ_eq_of_not_mem_effectiveIndexSet (env : ChannelEnvironment N M hHat)
    (c : SemanticCost N) (γ : ℝ) [Nonempty (SchedulingAction N M)]
    {τ : AoIState N} {H : ChannelState N M hHat} {a : SchedulingAction N M}
    {n : Fin N} {m : Fin M} (hmem : channelCoordIndex n m ∉ effectiveIndexSet a)
    (h' : Fin hHat) :
    optQ env c γ (τ, updateChannel H n m h') a = optQ env c γ (τ, H) a :=
  optQ_eq_of_ne_channel env c γ
    (fun h ↦ hmem ((mem_effectiveIndexSet_channel_iff a n m).mpr h)) h'

/-- Finite-horizon counterpart of AoI antitonicity for `optQFin`. -/
theorem optQFin_antitone_aoi (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) [Nonempty (SchedulingAction N M)] (T : ℕ)
    (a : SchedulingAction N M) (n : Fin N) (τ : AoIState N) {τn' : ℕ+}
    (hτn : τ n ≤ τn') (H : ChannelState N M hHat) :
    optQFin env c γ T (updateAoI τ n τn', H) a ≤ optQFin env c γ T (τ, H) a :=
  bellmanQ_antitone_aoi env c hγ₀ (optQFin_apply env c γ T)
    (fun τ' H' k _ hτk ↦ optValFin_antitone_aoi env c hγ₀ T H' (le_updateAoI τ' k hτk))
    a n τ hτn H

/-- Finite-horizon counterpart of active-link channel antitonicity for `optQFin`. -/
theorem optQFin_antitone_channel_of_eq (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) [Nonempty (SchedulingAction N M)] (T : ℕ)
    {τ : AoIState N} {H : ChannelState N M hHat} {a : SchedulingAction N M}
    {n : Fin N} {m : Fin M} (ha : a n = m.succ) {h' : Fin hHat} (hh : H n m ≤ h') :
    optQFin env c γ T (τ, updateChannel H n m h') a ≤ optQFin env c γ T (τ, H) a :=
  bellmanQ_antitone_channel_of_eq env c hγ₀ (optQFin_apply env c γ T)
    (fun τ' H' k _ hτk ↦ optValFin_antitone_aoi env c hγ₀ T H' (le_updateAoI τ' k hτk))
    ha hh

/-- Finite-horizon counterpart of inactive-link channel invariance for `optQFin`. -/
theorem optQFin_eq_of_ne_channel (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    (γ : ℝ) [Nonempty (SchedulingAction N M)] (T : ℕ)
    {τ : AoIState N} {H : ChannelState N M hHat} {a : SchedulingAction N M}
    {n : Fin N} {m : Fin M} (ha : a n ≠ m.succ) (h' : Fin hHat) :
    optQFin env c γ T (τ, updateChannel H n m h') a = optQFin env c γ T (τ, H) a :=
  bellmanQ_eq_of_ne_channel env c γ (optQFin_apply env c γ T) ha h'

/-- Finite-horizon counterpart of single-link channel antitonicity for `optQFin`. -/
theorem optQFin_antitone_channel (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) [Nonempty (SchedulingAction N M)] (T : ℕ)
    (τ : AoIState N) (H : ChannelState N M hHat) (a : SchedulingAction N M)
    (n : Fin N) (m : Fin M) {h' : Fin hHat} (hh : H n m ≤ h') :
    optQFin env c γ T (τ, updateChannel H n m h') a ≤ optQFin env c γ T (τ, H) a :=
  bellmanQ_antitone_channel env c hγ₀ (optQFin_apply env c γ T)
    (fun τ' H' k _ hτk ↦ optValFin_antitone_aoi env c hγ₀ T H' (le_updateAoI τ' k hτk))
    τ H a n m hh

/-- Finite-horizon counterpart of vector channel antitonicity for `optQFin`. -/
theorem optQFin_antitone_channel_vec (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) [Nonempty (SchedulingAction N M)] (T : ℕ)
    (τ : AoIState N) {H₁ H₂ : ChannelState N M hHat} (a : SchedulingAction N M)
    (hH : H₁ ≤ H₂) :
    optQFin env c γ T (τ, H₂) a ≤ optQFin env c γ T (τ, H₁) a :=
  bellmanQ_antitone_channel_vec env c hγ₀ (optQFin_apply env c γ T)
    (fun τ' H' k _ hτk ↦ optValFin_antitone_aoi env c hγ₀ T H' (le_updateAoI τ' k hτk))
    τ a hH

/-- Finite-horizon counterpart of joint state antitonicity for `optQFin`. -/
theorem optQFin_antitone_state (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) [Nonempty (SchedulingAction N M)] (T : ℕ)
    {s₁ s₂ : SchedulingState N M hHat} (a : SchedulingAction N M)
    (hs : s₁.1 ≤ s₂.1 ∧ s₁.2 ≤ s₂.2) :
    optQFin env c γ T s₂ a ≤ optQFin env c γ T s₁ a :=
  bellmanQ_antitone_state env c hγ₀ (optQFin_apply env c γ T)
    (fun τ' H' k _ hτk ↦ optValFin_antitone_aoi env c hγ₀ T H' (le_updateAoI τ' k hτk))
    a hs

end OptimalQMonotonicity

/-! ### 4. Discrete-state decoding and Type II penalty bridge (Section V-B2) -/

section DiscreteStateBridge

/-- Decode a real-valued state vector `sVec : Fin (N * (M + 1)) → ℝ` back into an `AoIState N`
by flooring each AoI coordinate and clamping below at `1`. -/
@[expose] noncomputable def decodeAoI {N M : ℕ} (sVec : Fin (N * (M + 1)) → ℝ) : AoIState N :=
  fun n ↦ ⟨max 1 ⌊sVec (aoiCoordIndex n)⌋₊, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)⟩

lemma decodeAoI_def {N M : ℕ} (sVec : Fin (N * (M + 1)) → ℝ) :
    decodeAoI sVec = fun n ↦
      ⟨max 1 ⌊sVec (aoiCoordIndex n)⌋₊, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)⟩ :=
  rfl

@[simp, grind =]
lemma decodeAoI_apply {N M : ℕ} (sVec : Fin (N * (M + 1)) → ℝ) (n : Fin N) :
    (decodeAoI sVec n : ℕ) = max 1 ⌊sVec (aoiCoordIndex n)⌋₊ := rfl

/-- Monotonicity of `decodeAoI` in the real-valued state vector `sVec`. -/
theorem decodeAoI_mono {N M : ℕ} {sVec₁ sVec₂ : Fin (N * (M + 1)) → ℝ}
    (hs : sVec₁ ≤ sVec₂) : decodeAoI sVec₁ ≤ decodeAoI sVec₂ := by
  intro n
  rw [← PNat.coe_le_coe, decodeAoI_apply, decodeAoI_apply]
  exact max_le_max_left 1 (Nat.floor_mono (hs (aoiCoordIndex n)))

/-- Left-inverse property of `decodeAoI` on encoded discrete states `encodeState s`. -/
theorem decodeAoI_encodeState {N M hHat : ℕ} (s : SchedulingState N M hHat) :
    decodeAoI (encodeState s) = s.1 := by
  funext n
  apply PNat.eq
  rw [decodeAoI_apply, encodeState_apply_aoi, Nat.floor_natCast]
  exact Nat.max_eq_right (s.1 n).pos

/-- Decode a real-valued state vector `sVec : Fin (N * (M + 1)) → ℝ` back into a
`ChannelState N M hHat` by flooring each channel coordinate and clamping above at `hHat - 1`. -/
@[expose] noncomputable def decodeChannel {N M : ℕ} (hHat : ℕ) [NeZero hHat]
    (sVec : Fin (N * (M + 1)) → ℝ) : ChannelState N M hHat :=
  fun n m ↦ ⟨min ⌊sVec (channelCoordIndex n m)⌋₊ (hHat - 1),
    lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos hHat) Nat.zero_lt_one)⟩

lemma decodeChannel_def {N M : ℕ} (hHat : ℕ) [NeZero hHat]
    (sVec : Fin (N * (M + 1)) → ℝ) :
    decodeChannel hHat sVec = fun n m ↦
      ⟨min ⌊sVec (channelCoordIndex n m)⌋₊ (hHat - 1),
        lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos hHat) Nat.zero_lt_one)⟩ :=
  rfl

@[simp, grind =]
lemma decodeChannel_apply {N M : ℕ} (hHat : ℕ) [NeZero hHat]
    (sVec : Fin (N * (M + 1)) → ℝ) (n : Fin N) (m : Fin M) :
    (decodeChannel hHat sVec n m : ℕ) = min ⌊sVec (channelCoordIndex n m)⌋₊ (hHat - 1) := rfl

/-- Monotonicity of `decodeChannel` in the real-valued state vector `sVec`. -/
theorem decodeChannel_mono {N M : ℕ} (hHat : ℕ) [NeZero hHat]
    {sVec₁ sVec₂ : Fin (N * (M + 1)) → ℝ} (hs : sVec₁ ≤ sVec₂) :
    decodeChannel hHat sVec₁ ≤ decodeChannel hHat sVec₂ := by
  intro n m
  rw [Fin.le_def, decodeChannel_apply, decodeChannel_apply]
  exact min_le_min_right (hHat - 1) (Nat.floor_mono (hs (channelCoordIndex n m)))

/-- Left-inverse property of `decodeChannel` on encoded discrete states `encodeState s`. -/
theorem decodeChannel_encodeState {N M hHat : ℕ} [NeZero hHat]
    (s : SchedulingState N M hHat) :
    decodeChannel hHat (encodeState s) = s.2 := by
  funext n m
  apply Fin.ext
  rw [decodeChannel_apply, encodeState_apply_channel, Nat.floor_natCast]
  exact Nat.min_eq_left (Nat.le_sub_one_of_lt (s.2 n m).2)

/-- Decode a real-valued state vector `sVec : Fin (N * (M + 1)) → ℝ` back into a discrete
`SchedulingState N M hHat`. -/
@[expose] noncomputable def decodeState {N M : ℕ} (hHat : ℕ) [NeZero hHat]
    (sVec : Fin (N * (M + 1)) → ℝ) : SchedulingState N M hHat :=
  (decodeAoI sVec, decodeChannel hHat sVec)

lemma decodeState_def {N M : ℕ} (hHat : ℕ) [NeZero hHat]
    (sVec : Fin (N * (M + 1)) → ℝ) :
    decodeState hHat sVec = (decodeAoI sVec, decodeChannel hHat sVec) := rfl

/-- Left-inverse property of `decodeState` on encoded discrete states `encodeState s`. -/
@[simp, grind =]
theorem decodeState_encodeState {N M hHat : ℕ} [NeZero hHat] (s : SchedulingState N M hHat) :
    decodeState hHat (encodeState s) = s := by
  rw [decodeState_def, decodeAoI_encodeState, decodeChannel_encodeState]

/-- Joint componentwise monotonicity of `decodeState` in the real state vector `sVec`. -/
theorem decodeState_mono {N M : ℕ} (hHat : ℕ) [NeZero hHat]
    {sVec₁ sVec₂ : Fin (N * (M + 1)) → ℝ} (hs : sVec₁ ≤ sVec₂) :
    (decodeState hHat sVec₁).1 ≤ (decodeState hHat sVec₂).1 ∧
      (decodeState hHat sVec₁).2 ≤ (decodeState hHat sVec₂).2 :=
  ⟨decodeAoI_mono hs, decodeChannel_mono hHat hs⟩

/-- Injectivity of the real-vector action encoding `encodeAction`. -/
theorem encodeAction_injective {N M : ℕ} :
    Function.Injective (encodeAction (N := N) (M := M)) := by
  intro a₁ a₂ h
  apply DFunLike.coe_injective
  funext n
  have hn : ((a₁ n : ℕ) : ℝ) = ((a₂ n : ℕ) : ℝ) := by
    simpa only [encodeAction_apply] using congrFun h n
  exact Fin.ext (Nat.cast_injective hn)

/-- Real-vector extension of the optimal action-value function `optQ` via discrete-state
decoding `decodeState` (`\label{eq: MD error}`, `\label{eq: J set}`). -/
@[expose] noncomputable def optQEncoded {N M hHat : ℕ} [NeZero hHat]
    (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    [Nonempty (SchedulingAction N M)] (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) : ℝ := by
  classical
  exact if h : ∃ a : SchedulingAction N M, encodeAction a = aVec then
    optQ env c γ (decodeState hHat sVec) h.choose
  else 0

lemma optQEncoded_def {N M hHat : ℕ} [NeZero hHat]
    (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    [Nonempty (SchedulingAction N M)] (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) :
    optQEncoded env c γ sVec aVec = by
      classical
      exact if h : ∃ a : SchedulingAction N M, encodeAction a = aVec then
        optQ env c γ (decodeState hHat sVec) h.choose
      else 0 := rfl

/-- Evaluation of `optQEncoded` on an encoded scheduling action `encodeAction a`. -/
theorem optQEncoded_apply_encode {N M hHat : ℕ} [NeZero hHat]
    (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    [Nonempty (SchedulingAction N M)] (sVec : Fin (N * (M + 1)) → ℝ)
    (a : SchedulingAction N M) :
    optQEncoded env c γ sVec (encodeAction a) = optQ env c γ (decodeState hHat sVec) a := by
  classical
  have h : ∃ a' : SchedulingAction N M, encodeAction a' = encodeAction a := ⟨a, rfl⟩
  simp only [optQEncoded_def, h, ↓reduceDIte]
  rw [encodeAction_injective h.choose_spec]

/-- Antitonicity of `optQEncoded` in the real state vector `sVec`. -/
theorem optQEncoded_antitone {N M hHat : ℕ} [NeZero hHat]
    (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (aVec : Fin N → ℝ) :
    Antitone (fun sVec ↦ optQEncoded env c γ sVec aVec) := by
  classical
  intro sVec₁ sVec₂ hs
  dsimp only
  rw [optQEncoded_def, optQEncoded_def]
  split_ifs with h
  · exact optQ_antitone_state env c hγ₀ hc h.choose (decodeState_mono hHat hs)
  · exact le_rfl

/-- Globally vanishing Type II positive increment penalty (`\label{eq: MD error}`) for the
decoded optimal Q-function `optQEncoded`. -/
theorem optQEncoded_typeIIPenalty_eq_zero {N M hHat : ℕ} [NeZero hHat]
    (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (sVec : Fin (N * (M + 1)) → ℝ) (aVec : Fin N → ℝ) (j : Fin (N * (M + 1))) :
    typeIIPenalty (optQEncoded env c γ) sVec aVec j = 0 := by
  rw [typeIIPenalty_eq_zero_iff, stateIncrement_apply, sub_nonpos]
  have hle : sVec ≤ sVec + Pi.single j (1 : ℝ) := by
    intro i
    rw [Pi.add_apply]
    by_cases hi : i = j
    · subst hi
      simp
    · simp [hi]
  exact optQEncoded_antitone env c hγ₀ hc aVec hle

/-- Vanishing Type II positive increment penalty (`\label{eq: MD error}`) for `optQEncoded` at
encoded discrete states and actions `(encodeState s, encodeAction a)`. -/
theorem optQEncoded_typeIIPenalty_encode_eq_zero {N M hHat : ℕ} [NeZero hHat]
    (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (s : SchedulingState N M hHat) (a : SchedulingAction N M) (j : Fin (N * (M + 1))) :
    typeIIPenalty (optQEncoded env c γ) (encodeState s) (encodeAction a) j = 0 :=
  optQEncoded_typeIIPenalty_eq_zero env c hγ₀ hc (encodeState s) (encodeAction a) j

/-- Zero one-step increment (`\label{eq: MD error}`, `\label{eq: J set}`) along any channel
coordinate outside `effectiveIndexSet a`. -/
theorem optQEncoded_stateIncrement_eq_zero_of_not_mem {N M hHat : ℕ} [NeZero hHat]
    (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    [Nonempty (SchedulingAction N M)] (sVec : Fin (N * (M + 1)) → ℝ)
    (a : SchedulingAction N M) {n : Fin N} {m : Fin M}
    (hmem : channelCoordIndex n m ∉ effectiveIndexSet a) :
    stateIncrement (optQEncoded env c γ) sVec (encodeAction a) (channelCoordIndex n m) = 0 := by
  rw [stateIncrement_apply, optQEncoded_apply_encode, optQEncoded_apply_encode, sub_eq_zero]
  have haoi : decodeAoI (sVec + Pi.single (channelCoordIndex n m) (1 : ℝ)) = decodeAoI sVec := by
    funext k
    apply PNat.eq
    rw [decodeAoI_apply, decodeAoI_apply, Pi.add_apply,
      Pi.single_eq_of_ne (aoiCoordIndex_ne_channelCoordIndex k n m), add_zero]
  have hch : decodeChannel hHat (sVec + Pi.single (channelCoordIndex n m) (1 : ℝ)) =
      updateChannel (decodeChannel hHat sVec) n m
        (decodeChannel hHat (sVec + Pi.single (channelCoordIndex n m) (1 : ℝ)) n m) := by
    funext r j
    by_cases hr : r = n
    · subst hr
      by_cases hj : j = m
      · subst hj
        simp
      · apply Fin.ext
        have hne : channelCoordIndex r j ≠ channelCoordIndex r m :=
          fun h ↦ hj (Prod.ext_iff.mp (@channelCoordIndex_injective N M (r, j) (r, m) h)).2
        simp [decodeChannel_apply, hj, hne]
    · apply Fin.ext
      have hne : channelCoordIndex r j ≠ channelCoordIndex n m :=
        fun h ↦ hr (Prod.ext_iff.mp (@channelCoordIndex_injective N M (r, j) (n, m) h)).1
      simp [decodeChannel_apply, hr, hne]
  rw [decodeState_def, decodeState_def, haoi, hch]
  exact optQ_eq_of_not_mem_effectiveIndexSet env c γ hmem _

end DiscreteStateBridge

end Papers.arxiv_2305_13706
