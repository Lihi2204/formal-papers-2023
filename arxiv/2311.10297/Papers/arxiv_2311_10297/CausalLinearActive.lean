module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, "Secure network coding
   with adaptive and active attack", arXiv:2311.10297 (v2), https://arxiv.org/abs/2311.10297v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Data.ZMod.Basic

/-!
# Causal Linear Network Coding and Active-to-Passive Attack Simulation

Formalization of Section 4 (`\Label{SS}`, Theorem 1 `\Label{NMT}`) of Masahito Hayashi,
*"Secure network coding with adaptive and active attack"* (`arXiv:2311.10297v2`), proved in Lean
with standard axioms.

## Main declarations

- `Papers.arxiv_2311_10297.CausalLinearNetwork`: multi-edge causal linear network code over a
  commutative ring `R` with global input space `W` and `m` causally ordered edges `Fin m`.
- `Papers.arxiv_2311_10297.CausalLinearNetwork.edgeSignal`,
  `Papers.arxiv_2311_10297.CausalLinearNetwork.passiveSignal`,
  `Papers.arxiv_2311_10297.CausalLinearNetwork.impulseResponse`: recursive causal edge signal,
  passive signal, and edge-to-edge impulse response.
- `Papers.arxiv_2311_10297.CausalLinearNetwork.edgeSignal_eq_passiveSignal_add_impulseResponse`:
  linear superposition of passive signal and adversarial impulse response.
- `Papers.arxiv_2311_10297.CausalLinearNetwork.activeAttackObs`,
  `Papers.arxiv_2311_10297.CausalLinearNetwork.passiveAttackObs`,
  `Papers.arxiv_2311_10297.CausalLinearNetwork.simulateActiveFromPassive`,
  `Papers.arxiv_2311_10297.CausalLinearNetwork.recoverPassiveFromActive`,
  `Papers.arxiv_2311_10297.CausalLinearNetwork.activeToPassiveEquiv`: active and passive
  eavesdropper observations and the input-independent deterministic bijection simulating active
  observations from passive observations on the same edges.
- `Papers.arxiv_2311_10297.CausalLinearNetwork.simulateActiveFromPassive_passiveAttackObs`,
  `Papers.arxiv_2311_10297.CausalLinearNetwork.condEntropyRVReal_activeAttackObs_eq`,
  `Papers.arxiv_2311_10297.CausalLinearNetwork.toReal_mutualInfoRV_activeAttackObs_eq`,
  `Papers.arxiv_2311_10297.CausalLinearNetwork.indepFun_activeAttackObs_iff`:
  Theorem 1 (`\Label{NMT}`): active-to-passive simulation and invariance of conditional entropy,
  mutual information, and statistical independence under active attacks.
- `Papers.arxiv_2311_10297.CausalLinearNetwork.exists_nonvacuous_causalLinearNetwork`:
  concrete non-vacuity witness over `ZMod 2`.

## Source correspondence

In `Hayashi2.tex` (`\Label{SS}`, lines 264–329):
- Theorem 1 (`\Label{NMT}`, lines 286–292):
  `CausalLinearNetwork.edgeSignal_eq_passiveSignal_add_impulseResponse`,
  `CausalLinearNetwork.simulateActiveFromPassive`,
  `CausalLinearNetwork.recoverPassiveFromActive`,
  `CausalLinearNetwork.activeToPassiveEquiv`,
  `CausalLinearNetwork.simulateActiveFromPassive_passiveAttackObs`,
  `CausalLinearNetwork.recoverPassiveFromActive_activeAttackObs`,
  `CausalLinearNetwork.activeAttackObs_eq_edgeSignal`,
  `CausalLinearNetwork.condEntropyRVReal_activeAttackObs_eq`,
  `CausalLinearNetwork.toReal_mutualInfoRV_activeAttackObs_eq`,
  `CausalLinearNetwork.indepFun_activeAttackObs_iff`,
  `CausalLinearNetwork.exists_nonvacuous_causalLinearNetwork`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2311_10297

/-- A multi-edge causal linear network code over a commutative ring `R` with global input space `W`
(combining source messages and all node random scramble variables) and `m` edges indexed in causal
time-order `Fin m`. At each edge `e : Fin m`, the transmitting node forms a linear combination
`inputMap e x` of the global input `x : W` together with an `R`-linear combination
`∑ e', localCoeff e e' * y e'` of the signals `y e'` received on strictly earlier edges `e' < e`. -/
structure CausalLinearNetwork (R W : Type*) [CommRing R] [AddCommGroup W] [Module R W]
    (m : ℕ) where
  /-- Linear combination of the global input vector `x : W` injected onto edge `e`. -/
  inputMap : Fin m → (W →ₗ[R] R)
  /-- Local coding coefficient from edge `e'` into outgoing edge `e`. -/
  localCoeff : Fin m → Fin m → R
  /-- Strict causal ordering: edge `e` depends only on strictly earlier edges `e' < e`. -/
  strictCausal : ∀ e e' : Fin m, e ≤ e' → localCoeff e e' = 0

namespace CausalLinearNetwork

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W] {m r : ℕ}

/-- Signal transmitted on each edge `e : Fin m` of a causal linear network `N` on global input
`x : W` when an active adversary adds modification `δ e'` to the signal delivered by edge `e'`. -/
def edgeSignal (N : CausalLinearNetwork R W m) (x : W) (δ : Fin m → R) : Fin m → R :=
  WellFounded.fix (measure (fun e : Fin m ↦ e.val)).wf fun e ih ↦
    N.inputMap e x + ∑ e' : Fin m,
      if h : e' < e then N.localCoeff e e' * (ih e' h + δ e') else 0

/-- Unfolding of `edgeSignal` restricted to strictly earlier edges `e' < e`. -/
theorem edgeSignal_eq_sum_lt (N : CausalLinearNetwork R W m) (x : W) (δ : Fin m → R)
    (e : Fin m) :
    N.edgeSignal x δ e = N.inputMap e x + ∑ e' : Fin m,
      if e' < e then N.localCoeff e e' * (N.edgeSignal x δ e' + δ e') else 0 := by
  rw [edgeSignal, WellFounded.fix_eq]
  rfl

/-- Causal linear recurrence satisfied by the edge signals of `N` under additive edge modifications
`δ : Fin m → R`. -/
theorem edgeSignal_apply (N : CausalLinearNetwork R W m) (x : W) (δ : Fin m → R) (e : Fin m) :
    N.edgeSignal x δ e =
      N.inputMap e x + ∑ e' : Fin m, N.localCoeff e e' * (N.edgeSignal x δ e' + δ e') := by
  rw [N.edgeSignal_eq_sum_lt x δ e]
  congr 1
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  split_ifs with h
  · rfl
  · rw [N.strictCausal e e' (not_lt.mp h), zero_mul]

/-- Passive edge signal transmitted on each edge of `N` when no active modification is made
(`δ = 0`). -/
def passiveSignal (N : CausalLinearNetwork R W m) (x : W) : Fin m → R :=
  N.edgeSignal x 0

/-- Definitional unfolding of `passiveSignal`. -/
theorem passiveSignal_def (N : CausalLinearNetwork R W m) (x : W) :
    N.passiveSignal x = N.edgeSignal x 0 := by rfl

/-- Causal linear recurrence for `passiveSignal`. -/
theorem passiveSignal_apply (N : CausalLinearNetwork R W m) (x : W) (e : Fin m) :
    N.passiveSignal x e =
      N.inputMap e x + ∑ e' : Fin m, N.localCoeff e e' * N.passiveSignal x e' := by
  rw [passiveSignal_def, N.edgeSignal_apply]
  simp

/-- Pure edge-to-edge adversarial impulse response of `N` to additive edge modifications `δ` when
the global input is `0`. -/
def impulseResponse (N : CausalLinearNetwork R W m) (δ : Fin m → R) : Fin m → R :=
  N.edgeSignal 0 δ

/-- Definitional unfolding of `impulseResponse`. -/
theorem impulseResponse_def (N : CausalLinearNetwork R W m) (δ : Fin m → R) :
    N.impulseResponse δ = N.edgeSignal 0 δ := by rfl

/-- Causal linear recurrence for `impulseResponse`. -/
theorem impulseResponse_apply (N : CausalLinearNetwork R W m) (δ : Fin m → R) (e : Fin m) :
    N.impulseResponse δ e =
      ∑ e' : Fin m, N.localCoeff e e' * (N.impulseResponse δ e' + δ e') := by
  rw [impulseResponse_def, N.edgeSignal_apply]
  simp

/-- When no edge modifications are injected (`δ = 0`), the impulse response vanishes identically. -/
@[simp, grind =]
theorem impulseResponse_zero (N : CausalLinearNetwork R W m) :
    N.impulseResponse (0 : Fin m → R) = 0 := by
  ext e
  induction e using WellFounded.induction (measure (fun e : Fin m ↦ e.val)).wf with
  | h e ih =>
    rw [N.impulseResponse_def, N.edgeSignal_eq_sum_lt]
    simp only [map_zero, Pi.zero_apply, add_zero, zero_add]
    refine Finset.sum_eq_zero fun e' _ ↦ ?_
    split_ifs with h
    · have h0 : N.edgeSignal 0 0 e' = 0 := ih e' h
      rw [h0, mul_zero]
    · rfl

/-- **Linear superposition principle for causal linear network coding**: under any input `x : W` and
any additive edge perturbation vector `δ : Fin m → R`, the perturbed edge signal decomposes into the
sum of the passive edge signal `N.passiveSignal x` and the input-independent impulse response
`N.impulseResponse δ`. -/
theorem edgeSignal_eq_passiveSignal_add_impulseResponse (N : CausalLinearNetwork R W m)
    (x : W) (δ : Fin m → R) (e : Fin m) :
    N.edgeSignal x δ e = N.passiveSignal x e + N.impulseResponse δ e := by
  induction e using WellFounded.induction (measure (fun e : Fin m ↦ e.val)).wf with
  | h e ih =>
    rw [N.edgeSignal_eq_sum_lt, N.passiveSignal_def, N.edgeSignal_eq_sum_lt x 0 e,
      N.impulseResponse_def, N.edgeSignal_eq_sum_lt 0 δ e]
    simp only [Pi.zero_apply, add_zero, map_zero, zero_add]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    split_ifs with h
    · have he' : N.edgeSignal x δ e' = N.passiveSignal x e' + N.impulseResponse δ e' := ih e' h
      rw [he', N.passiveSignal_def, N.impulseResponse_def]
      ring
    · ring

/-- Functional form of `edgeSignal_eq_passiveSignal_add_impulseResponse`. -/
theorem edgeSignal_eq_add (N : CausalLinearNetwork R W m) (x : W) (δ : Fin m → R) :
    N.edgeSignal x δ = N.passiveSignal x + N.impulseResponse δ := by
  ext e
  exact N.edgeSignal_eq_passiveSignal_add_impulseResponse x δ e

/-- **Strict causality of the impulse response**: the impulse response on edge `e` depends only on
the additive modifications `δ e'` injected on strictly earlier edges `e' < e`. -/
theorem impulseResponse_congr_lt (N : CausalLinearNetwork R W m) {δ₁ δ₂ : Fin m → R} {e : Fin m}
    (hδ : ∀ e' : Fin m, e' < e → δ₁ e' = δ₂ e') :
    N.impulseResponse δ₁ e = N.impulseResponse δ₂ e := by
  induction e using WellFounded.induction (measure (fun e : Fin m ↦ e.val)).wf with
  | h e ih =>
    rw [N.impulseResponse_def, N.edgeSignal_eq_sum_lt 0 δ₁ e,
      N.impulseResponse_def, N.edgeSignal_eq_sum_lt 0 δ₂ e]
    congr 1
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    split_ifs with h
    · have ih' : N.edgeSignal 0 δ₁ e' = N.edgeSignal 0 δ₂ e' :=
        ih e' h fun e'' he'' ↦ hδ e'' (he''.trans h)
      rw [ih', hδ e' h]
    · rfl

/-- Given an observation trajectory `z : Fin r → R` and an active modification strategy
`modFn : Fin r → (Fin r → R) → R → R`, `stepMod modFn z j` is the additive modification injected
at attack step `j : Fin r`, computed from the strictly earlier observations
`(fun i ↦ if i < j then z i else 0)` and the current observation `z j`. -/
def stepMod (modFn : Fin r → (Fin r → R) → R → R) (z : Fin r → R) (j : Fin r) : R :=
  modFn j (fun i ↦ if i < j then z i else 0) (z j)

/-- Definitional unfolding of `stepMod`. -/
theorem stepMod_def (modFn : Fin r → (Fin r → R) → R → R) (z : Fin r → R) (j : Fin r) :
    stepMod modFn z j = modFn j (fun i ↦ if i < j then z i else 0) (z j) := by rfl

private lemma stepMod_congr_le (modFn : Fin r → (Fin r → R) → R → R) {z₁ z₂ : Fin r → R}
    {j : Fin r} (hz : ∀ i : Fin r, i ≤ j → z₁ i = z₂ i) :
    stepMod modFn z₁ j = stepMod modFn z₂ j := by
  dsimp [stepMod]
  have hprev : (fun i : Fin r ↦ if i < j then z₁ i else 0) =
      (fun i : Fin r ↦ if i < j then z₂ i else 0) := by
    ext i
    split_ifs with h
    · exact hz i h.le
    · rfl
  rw [hprev, hz j le_rfl]

/-- Cumulative edge modification vector on `Fin m` injected by the active attacker during attack
steps `j < k` prior to observing edge `s k`. -/
def priorEdgeMod (s : Fin r → Fin m) (modFn : Fin r → (Fin r → R) → R → R)
    (z : Fin r → R) (k : Fin r) (e : Fin m) : R :=
  ∑ j : Fin r, if j < k ∧ s j = e then stepMod modFn z j else 0

/-- Full edge modification vector on `Fin m` injected by the active attacker across all `r` steps
`j : Fin r` along the attacked edge sequence `s : Fin r → Fin m`. -/
def fullEdgeMod (s : Fin r → Fin m) (modFn : Fin r → (Fin r → R) → R → R)
    (z : Fin r → R) (e : Fin m) : R :=
  ∑ j : Fin r, if s j = e then stepMod modFn z j else 0

private lemma priorEdgeMod_congr_lt (s : Fin r → Fin m) (modFn : Fin r → (Fin r → R) → R → R)
    {z₁ z₂ : Fin r → R} {k : Fin r} (hz : ∀ j : Fin r, j < k → z₁ j = z₂ j) :
    priorEdgeMod s modFn z₁ k = priorEdgeMod s modFn z₂ k := by
  ext e
  dsimp [priorEdgeMod]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · exact stepMod_congr_le modFn fun i hi ↦ hz i (hi.trans_lt h.1)
  · rfl

/-- When the attacked edges `s : Fin r → Fin m` are in strictly increasing causal order
(`StrictMono s`), the full edge modification vector `fullEdgeMod s modFn z` agrees with
`priorEdgeMod s modFn z k` on every edge `e' < s k`. -/
theorem fullEdgeMod_eq_priorEdgeMod_of_lt {s : Fin r → Fin m} (hs : StrictMono s)
    (modFn : Fin r → (Fin r → R) → R → R) (z : Fin r → R) (k : Fin r) {e' : Fin m}
    (he' : e' < s k) :
    fullEdgeMod s modFn z e' = priorEdgeMod s modFn z k e' := by
  dsimp [fullEdgeMod, priorEdgeMod]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : (j < k ∧ s j = e') ↔ s j = e' :=
    ⟨fun h ↦ h.2, fun h ↦ ⟨hs.lt_iff_lt.mp (h.symm ▸ he'), h⟩⟩
  simp [hiff]

/-- Under `StrictMono s`, the impulse response at the `k`-th attacked edge `s k` produced by
`fullEdgeMod s modFn z` equals the impulse response produced by `priorEdgeMod s modFn z k`. -/
theorem impulseResponse_fullEdgeMod_eq_priorEdgeMod (N : CausalLinearNetwork R W m)
    {s : Fin r → Fin m} (hs : StrictMono s) (modFn : Fin r → (Fin r → R) → R → R)
    (z : Fin r → R) (k : Fin r) :
    N.impulseResponse (fullEdgeMod s modFn z) (s k) =
      N.impulseResponse (priorEdgeMod s modFn z k) (s k) :=
  N.impulseResponse_congr_lt fun _ he' ↦ fullEdgeMod_eq_priorEdgeMod_of_lt hs modFn z k he'

/-- Under `StrictMono s`, the modification injected by `fullEdgeMod s modFn z` on edge `s k` is
`stepMod modFn z k`. -/
theorem fullEdgeMod_apply_attacked {s : Fin r → Fin m} (hs : StrictMono s)
    (modFn : Fin r → (Fin r → R) → R → R) (z : Fin r → R) (k : Fin r) :
    fullEdgeMod s modFn z (s k) = stepMod modFn z k := by
  dsimp [fullEdgeMod]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hsjk : s j ≠ s k := hs.injective.ne hjk
    simp [hsjk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- On any edge `e` outside the attacked set `Set.range s`, `fullEdgeMod s modFn z e = 0`. -/
theorem fullEdgeMod_apply_of_notMem_range (s : Fin r → Fin m)
    (modFn : Fin r → (Fin r → R) → R → R) (z : Fin r → R) {e : Fin m} (he : e ∉ Set.range s) :
    fullEdgeMod s modFn z e = 0 := by
  dsimp [fullEdgeMod]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : s j ≠ e := fun h ↦ he ⟨j, h⟩
  simp [hne]

/-- **Passive attack observation tuple**: Eve's observation on the `r` wiretapped edges
`s : Fin r → Fin m` under a passive attack (`δ = 0`) on input `x : W`. -/
def passiveAttackObs (N : CausalLinearNetwork R W m) (s : Fin r → Fin m) (x : W) : Fin r → R :=
  fun k ↦ N.passiveSignal x (s k)

/-- Definitional unfolding of `passiveAttackObs`. -/
@[simp, grind =]
theorem passiveAttackObs_apply (N : CausalLinearNetwork R W m) (s : Fin r → Fin m) (x : W)
    (k : Fin r) :
    N.passiveAttackObs s x k = N.passiveSignal x (s k) := by rfl

/-- **Deterministic active-from-passive simulator**: given any passive observation tuple
`zPass : Fin r → R` on the wiretapped edges `s : Fin r → Fin m`, Eve recursively simulates the
active observation tuple `zAct : Fin r → R` produced by her active modification strategy `modFn`
without knowing the global input `x : W`. -/
def simulateActiveFromPassive (N : CausalLinearNetwork R W m) (s : Fin r → Fin m)
    (modFn : Fin r → (Fin r → R) → R → R) (zPass : Fin r → R) : Fin r → R :=
  WellFounded.fix (measure (fun k : Fin r ↦ k.val)).wf fun k ih ↦
    let zPrev : Fin r → R := fun j ↦ if h : j < k then ih j h else 0
    zPass k + N.impulseResponse (priorEdgeMod s modFn zPrev k) (s k)

/-- Unfolding recurrence for `simulateActiveFromPassive`: at step `k`, the simulated active
observation is the sum of the passive observation `zPass k` and the causal impulse response
generated by the modifications at steps `j < k`. -/
theorem simulateActiveFromPassive_apply (N : CausalLinearNetwork R W m) (s : Fin r → Fin m)
    (modFn : Fin r → (Fin r → R) → R → R) (zPass : Fin r → R) (k : Fin r) :
    N.simulateActiveFromPassive s modFn zPass k =
      zPass k + N.impulseResponse
        (priorEdgeMod s modFn (N.simulateActiveFromPassive s modFn zPass) k) (s k) := by
  conv_lhs => rw [simulateActiveFromPassive, WellFounded.fix_eq]
  dsimp only
  congr 2
  refine priorEdgeMod_congr_lt s modFn fun j hj ↦ ?_
  rw [dite_eq_left hj]
  rfl

/-- **Deterministic passive-from-active recovery map**: given any active observation tuple
`zAct : Fin r → R` on the wiretapped edges `s : Fin r → Fin m`, Eve recovers the underlying passive
observation tuple by subtracting the causal impulse response of her own prior modifications. -/
def recoverPassiveFromActive (N : CausalLinearNetwork R W m) (s : Fin r → Fin m)
    (modFn : Fin r → (Fin r → R) → R → R) (zAct : Fin r → R) : Fin r → R :=
  fun k ↦ zAct k - N.impulseResponse (priorEdgeMod s modFn zAct k) (s k)

/-- Definitional unfolding of `recoverPassiveFromActive`. -/
@[simp, grind =]
theorem recoverPassiveFromActive_apply (N : CausalLinearNetwork R W m) (s : Fin r → Fin m)
    (modFn : Fin r → (Fin r → R) → R → R) (zAct : Fin r → R) (k : Fin r) :
    N.recoverPassiveFromActive s modFn zAct k =
      zAct k - N.impulseResponse (priorEdgeMod s modFn zAct k) (s k) := by rfl

/-- `recoverPassiveFromActive` is a left inverse to `simulateActiveFromPassive`. -/
@[simp, grind =]
theorem recoverPassiveFromActive_simulateActiveFromPassive (N : CausalLinearNetwork R W m)
    (s : Fin r → Fin m) (modFn : Fin r → (Fin r → R) → R → R) (zPass : Fin r → R) :
    N.recoverPassiveFromActive s modFn (N.simulateActiveFromPassive s modFn zPass) = zPass := by
  ext k
  rw [recoverPassiveFromActive_apply, simulateActiveFromPassive_apply, add_sub_cancel_right]

/-- `simulateActiveFromPassive` is a right inverse to `recoverPassiveFromActive`. -/
@[simp, grind =]
theorem simulateActiveFromPassive_recoverPassiveFromActive (N : CausalLinearNetwork R W m)
    (s : Fin r → Fin m) (modFn : Fin r → (Fin r → R) → R → R) (zAct : Fin r → R) :
    N.simulateActiveFromPassive s modFn (N.recoverPassiveFromActive s modFn zAct) = zAct := by
  ext k
  induction k using WellFounded.induction (measure (fun k : Fin r ↦ k.val)).wf with
  | h k ih =>
    rw [simulateActiveFromPassive_apply, recoverPassiveFromActive_apply]
    have hprev : priorEdgeMod s modFn
        (N.simulateActiveFromPassive s modFn (N.recoverPassiveFromActive s modFn zAct)) k =
        priorEdgeMod s modFn zAct k :=
      priorEdgeMod_congr_lt s modFn fun j hj ↦ ih j hj
    rw [hprev, sub_add_cancel]

/-- **Bijection between passive and active attack observation spaces**: for any causal linear
network `N`, attacked edge sequence `s : Fin r → Fin m`, and (possibly nonlinear) active
modification strategy `modFn`, `simulateActiveFromPassive` and `recoverPassiveFromActive` form a
bijection `(Fin r → R) ≃ (Fin r → R)` independent of the network input `x : W`. -/
def activeToPassiveEquiv (N : CausalLinearNetwork R W m) (s : Fin r → Fin m)
    (modFn : Fin r → (Fin r → R) → R → R) : (Fin r → R) ≃ (Fin r → R) where
  toFun := N.simulateActiveFromPassive s modFn
  invFun := N.recoverPassiveFromActive s modFn
  left_inv := N.recoverPassiveFromActive_simulateActiveFromPassive s modFn
  right_inv := N.simulateActiveFromPassive_recoverPassiveFromActive s modFn

@[simp, grind =]
theorem activeToPassiveEquiv_apply (N : CausalLinearNetwork R W m) (s : Fin r → Fin m)
    (modFn : Fin r → (Fin r → R) → R → R) (zPass : Fin r → R) :
    N.activeToPassiveEquiv s modFn zPass = N.simulateActiveFromPassive s modFn zPass := by rfl

@[simp, grind =]
theorem activeToPassiveEquiv_symm_apply (N : CausalLinearNetwork R W m) (s : Fin r → Fin m)
    (modFn : Fin r → (Fin r → R) → R → R) (zAct : Fin r → R) :
    (N.activeToPassiveEquiv s modFn).symm zAct = N.recoverPassiveFromActive s modFn zAct := by rfl

/-- **Active attack observation tuple**: Eve's observation trajectory on the `r` wiretapped edges
`s : Fin r → Fin m` under the causal active attack `(s, modFn)` on global input `x : W`. -/
def activeAttackObs (N : CausalLinearNetwork R W m) (s : Fin r → Fin m)
    (modFn : Fin r → (Fin r → R) → R → R) (x : W) : Fin r → R :=
  N.simulateActiveFromPassive s modFn (N.passiveAttackObs s x)

/-- Edge modification vector on `Fin m` generated during the closed-loop execution of the active
attack `(s, modFn)` on global input `x : W`. -/
def activeEdgeMod (N : CausalLinearNetwork R W m) (s : Fin r → Fin m)
    (modFn : Fin r → (Fin r → R) → R → R) (x : W) : Fin m → R :=
  fullEdgeMod s modFn (N.activeAttackObs s modFn x)

/-- **Closed-loop physical execution of an active attack**: when the attacked edges `s` are in
strictly increasing causal order (`StrictMono s`), Eve's active observation `N.activeAttackObs` at
each step `k : Fin r` is the exact signal transmitted on edge `s k` in the perturbed network with
edge modification vector `N.activeEdgeMod s modFn x`. -/
theorem activeAttackObs_eq_edgeSignal (N : CausalLinearNetwork R W m) {s : Fin r → Fin m}
    (hs : StrictMono s) (modFn : Fin r → (Fin r → R) → R → R) (x : W) (k : Fin r) :
    N.activeAttackObs s modFn x k = N.edgeSignal x (N.activeEdgeMod s modFn x) (s k) := by
  rw [activeAttackObs, simulateActiveFromPassive_apply, passiveAttackObs_apply,
    N.edgeSignal_eq_passiveSignal_add_impulseResponse, activeEdgeMod,
    N.impulseResponse_fullEdgeMod_eq_priorEdgeMod hs modFn (N.activeAttackObs s modFn x) k]
  rfl

/-- **Uniqueness of the closed-loop active attack trajectory**: under `StrictMono s`, any
observation tuple `z : Fin r → R` satisfying the closed-loop network equation
`∀ k, z k = N.edgeSignal x (fullEdgeMod s modFn z) (s k)` equals `N.activeAttackObs s modFn x`. -/
theorem eq_activeAttackObs_of_closedLoop (N : CausalLinearNetwork R W m) {s : Fin r → Fin m}
    (hs : StrictMono s) (modFn : Fin r → (Fin r → R) → R → R) (x : W) {z : Fin r → R}
    (hz : ∀ k : Fin r, z k = N.edgeSignal x (fullEdgeMod s modFn z) (s k)) :
    z = N.activeAttackObs s modFn x := by
  have hrec : N.recoverPassiveFromActive s modFn z = N.passiveAttackObs s x := by
    ext k
    rw [recoverPassiveFromActive_apply, hz k, N.edgeSignal_eq_passiveSignal_add_impulseResponse,
      N.impulseResponse_fullEdgeMod_eq_priorEdgeMod hs modFn z k, add_sub_cancel_right,
      passiveAttackObs_apply]
  rw [activeAttackObs, ← hrec, simulateActiveFromPassive_recoverPassiveFromActive]

/-- **Active-to-passive simulation theorem**: in any causal linear network code `N`, the observation
tuple that Eve obtains via an active attack `(s, modFn)` on edges `s` is deterministically simulated
from the observation tuple `N.passiveAttackObs s x` that Eve obtains via a passive attack on the
same edges `s`. -/
@[simp, grind =]
theorem simulateActiveFromPassive_passiveAttackObs (N : CausalLinearNetwork R W m)
    (s : Fin r → Fin m) (modFn : Fin r → (Fin r → R) → R → R) (x : W) :
    N.simulateActiveFromPassive s modFn (N.passiveAttackObs s x) =
      N.activeAttackObs s modFn x := by rfl

/-- **Passive-from-active recovery theorem**: Eve's passive observation tuple
`N.passiveAttackObs s x` is deterministically recovered from her active observation tuple
`N.activeAttackObs s modFn x` via `N.recoverPassiveFromActive s modFn`. -/
@[simp, grind =]
theorem recoverPassiveFromActive_activeAttackObs (N : CausalLinearNetwork R W m)
    (s : Fin r → Fin m) (modFn : Fin r → (Fin r → R) → R → R) (x : W) :
    N.recoverPassiveFromActive s modFn (N.activeAttackObs s modFn x) =
      N.passiveAttackObs s x :=
  N.recoverPassiveFromActive_simulateActiveFromPassive s modFn (N.passiveAttackObs s x)

/-- **Conditional Shannon entropy invariance under active attacks on linear network codes**: for any
probability space `(Ω, P)`, message random variable `M : Ω → α`, and network input random variable
`X : Ω → W`, the conditional entropy of `M` given Eve's active attack observation equals the
conditional entropy of `M` given Eve's passive attack observation on the same edges. -/
theorem condEntropyRVReal_activeAttackObs_eq {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype R] [MeasurableSpace R] [DiscreteMeasurableSpace R]
    (N : CausalLinearNetwork R W m) (s : Fin r → Fin m)
    (modFn : Fin r → (Fin r → R) → R → R) {M : Ω → α} {X : Ω → W} {P : Measure Ω}
    (hM : AEMeasurable M P) (hX : AEMeasurable (fun ω ↦ N.passiveAttackObs s (X ω)) P) :
    InformationTheory.condEntropyRVReal M (fun ω ↦ N.activeAttackObs s modFn (X ω)) P =
      InformationTheory.condEntropyRVReal M (fun ω ↦ N.passiveAttackObs s (X ω)) P := by
  let e : (Fin r → R) ≃ᵐ (Fin r → R) :=
    ⟨N.activeToPassiveEquiv s modFn, Measurable.of_discrete, Measurable.of_discrete⟩
  change InformationTheory.condEntropyRVReal M
      (e ∘ fun ω ↦ N.passiveAttackObs s (X ω)) P =
    InformationTheory.condEntropyRVReal M (fun ω ↦ N.passiveAttackObs s (X ω)) P
  exact InformationTheory.condEntropyRVReal_comp_equiv_right e hM hX

/-- **Mutual information invariance under active attacks on linear network codes**: for any
probability space `(Ω, P)`, message random variable `M : Ω → α`, and network input random variable
`X : Ω → W`, the mutual information between `M` and Eve's active attack observation equals the
mutual information between `M` and Eve's passive attack observation on the same edges. -/
theorem toReal_mutualInfoRV_activeAttackObs_eq {Ω α : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite R] [MeasurableSpace R] [DiscreteMeasurableSpace R]
    (N : CausalLinearNetwork R W m) (s : Fin r → Fin m)
    (modFn : Fin r → (Fin r → R) → R → R) {M : Ω → α} {X : Ω → W} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hM : AEMeasurable M P) (hX : AEMeasurable (fun ω ↦ N.passiveAttackObs s (X ω)) P) :
    (InformationTheory.mutualInfoRV M (fun ω ↦ N.activeAttackObs s modFn (X ω)) P).toReal =
      (InformationTheory.mutualInfoRV M (fun ω ↦ N.passiveAttackObs s (X ω)) P).toReal := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype R := Fintype.ofFinite R
  have hAct : AEMeasurable (fun ω ↦ N.activeAttackObs s modFn (X ω)) P :=
    (Measurable.of_discrete (f := N.simulateActiveFromPassive s modFn)).comp_aemeasurable hX
  rw [InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hM hAct,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hM hX,
    N.condEntropyRVReal_activeAttackObs_eq s modFn hM hX]

/-- **Statistical independence invariance under active attacks on linear network codes**: the secret
message `M` is statistically independent of Eve's active attack observations if and only if `M` is
statistically independent of Eve's passive attack observations on the same edges. -/
theorem indepFun_activeAttackObs_iff {Ω α : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite R] [MeasurableSpace R] [DiscreteMeasurableSpace R]
    (N : CausalLinearNetwork R W m) (s : Fin r → Fin m)
    (modFn : Fin r → (Fin r → R) → R → R) {M : Ω → α} {X : Ω → W} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hM : AEMeasurable M P) (hX : AEMeasurable (fun ω ↦ N.passiveAttackObs s (X ω)) P) :
    M ⟂ᵢ[P] (fun ω ↦ N.activeAttackObs s modFn (X ω)) ↔
      M ⟂ᵢ[P] (fun ω ↦ N.passiveAttackObs s (X ω)) := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype R := Fintype.ofFinite R
  have hAct : AEMeasurable (fun ω ↦ N.activeAttackObs s modFn (X ω)) P :=
    (Measurable.of_discrete (f := N.simulateActiveFromPassive s modFn)).comp_aemeasurable hX
  rw [← InformationTheory.condEntropyRVReal_eq_shannonEntropyRVReal_iff hM hAct,
    ← InformationTheory.condEntropyRVReal_eq_shannonEntropyRVReal_iff hM hX,
    N.condEntropyRVReal_activeAttackObs_eq s modFn hM hX]

/-- Non-vacuity witness for `CausalLinearNetwork`: over `ZMod 2` with global input space
`ZMod 2 × ZMod 2` and `2` causally ordered edges, there exist a nontrivial causal linear network
`N` (with `N.localCoeff 1 0 = 1 ≠ 0`), a strictly increasing attacked edge sequence
`s = id : Fin 2 → Fin 2`, and a nontrivial nonlinear active modification strategy `modFn`
(constant replacement `1`) satisfying both the closed-loop execution identity
`activeAttackObs_eq_edgeSignal` and the mutual-information invariance identity
`toReal_mutualInfoRV_activeAttackObs_eq` under the uniform measure on `ZMod 2 × ZMod 2`. -/
theorem exists_nonvacuous_causalLinearNetwork :
    ∃ (N : CausalLinearNetwork (ZMod 2) (ZMod 2 × ZMod 2) 2)
      (s : Fin 2 → Fin 2)
      (modFn : Fin 2 → (Fin 2 → ZMod 2) → ZMod 2 → ZMod 2),
      N.localCoeff 1 0 = 1 ∧ N.localCoeff 1 0 ≠ 0 ∧
      StrictMono s ∧ modFn 0 0 0 ≠ 0 ∧
      (∀ (x : ZMod 2 × ZMod 2) (k : Fin 2),
        N.activeAttackObs s modFn x k = N.edgeSignal x (N.activeEdgeMod s modFn x) (s k)) ∧
      (let P := (PMF.uniformFintype (ZMod 2 × ZMod 2)).toMeasure
       (InformationTheory.mutualInfoRV Prod.fst
         (fun ω : ZMod 2 × ZMod 2 ↦ N.activeAttackObs s modFn ω) P).toReal =
       (InformationTheory.mutualInfoRV Prod.fst
         (fun ω : ZMod 2 × ZMod 2 ↦ N.passiveAttackObs s ω) P).toReal) := by
  let N : CausalLinearNetwork (ZMod 2) (ZMod 2 × ZMod 2) 2 :=
    { inputMap := fun e ↦
        if e = 0 then LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)
        else LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)
      localCoeff := fun e e' ↦ if e = 1 ∧ e' = 0 then 1 else 0
      strictCausal := fun e e' hle ↦ by
        have hnot : ¬ (e = 1 ∧ e' = 0) := by
          rintro ⟨rfl, rfl⟩
          exact absurd hle (by decide)
        simp [hnot] }
  let modFn : Fin 2 → (Fin 2 → ZMod 2) → ZMod 2 → ZMod 2 := fun _ _ _ ↦ 1
  refine ⟨N, id, modFn, ?_, ?_, strictMono_id, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro x k
    exact N.activeAttackObs_eq_edgeSignal strictMono_id modFn x k
  · exact N.toReal_mutualInfoRV_activeAttackObs_eq id modFn
      measurable_fst.aemeasurable Measurable.of_discrete.aemeasurable

end CausalLinearNetwork

end Papers.arxiv_2311_10297

end
