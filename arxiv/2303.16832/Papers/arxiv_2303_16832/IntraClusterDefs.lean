module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Uniting General-Graph and
   Geometric-Based Radio Networks via Independence Number Parametrization", arXiv:2303.16832,
   https://arxiv.org/abs/2303.16832. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16832.ScheduleBuild

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intra-Cluster Propagation Definitions & Downward Pass (`alg:ICP` Core)

This module formalizes **Algorithm `alg:ICP`** (`Intra-Cluster Propagation(ℓ)`) and
**Algorithm `alg:ICP-B`** (Appendix A of Peter Davies, `arXiv:2303.16832`) in the general-graph
radio network model without collision detection, built on `ScheduleGood` (`ScheduleBuild.lean`):

- `prodDetDecay`: exact round-alternating `RadioProtocol.interleave` combining a deterministic
  fast-schedule channel (even rounds) with a static `R * L`-round `Decay` slow channel (odd rounds).
- `downwardICPProtocol`: polymorphic `O(ℓ + R * L^2) = O(ℓ + log^3 n)`-round downward broadcast
  inside isolated cluster interiors `I(C_w) ∩ {lvl ≤ ℓ}` (used for Steps 1 & 3 of `alg:ICP` and
  for coarse-cluster sequence dissemination in Step 7 of `alg:CC`).
- `upwardICPProtocol`: `O(ℓ + R * L^2) = O(ℓ + log^3 n)`-round upward convergecast for arbitrary
  `[LinearOrder Msg]` delivering a strictly larger genuine message to every cluster center whose
  `ℓ`-interior holds one (Step 2 of `alg:ICP`).
- `icpProtocol` (**Algorithm `alg:ICP`**): 3-phase downward → upward → downward propagation in
  `O(ℓ + log^3 n)` rounds satisfying `ICPOk` w.h.p.
- `icpBackgroundProtocol` (**Algorithm `alg:ICP-B`**): `L`-level geometric-probability `Decay`
  background protocol with proven soundness and monotonicity.
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Set
open scoped ENNReal

section OptionOrderHelpers

/-- Strict comparison on `Option Msg` treating `none` as bottom (`⊥`). -/
def optGt {Msg : Type*} [LinearOrder Msg] : Option Msg → Option Msg → Bool
  | some a, some b => decide (b < a)
  | some _, none => true
  | none, _ => false

/-- Maximum of two `Option Msg` values treating `none` as bottom (`⊥`). -/
def optMax {Msg : Type*} [LinearOrder Msg] : Option Msg → Option Msg → Option Msg
  | some a, some b => some (max a b)
  | some a, none => some a
  | none, b => b

/-- Non-strict order on `Option Msg` treating `none` as bottom (`⊥`). -/
def optLe {Msg : Type*} [LinearOrder Msg] (a b : Option Msg) : Prop :=
  ∀ m, a = some m → ∃ m', b = some m' ∧ m ≤ m'

theorem optGt_some_some {Msg : Type*} [LinearOrder Msg] (a b : Msg) :
    optGt (some a) (some b) = decide (b < a) := by rw [optGt]

theorem optGt_some_none {Msg : Type*} [LinearOrder Msg] (a : Msg) :
    optGt (some a) none = true := by rw [optGt]

theorem optGt_none_left {Msg : Type*} [LinearOrder Msg] (b : Option Msg) :
    optGt none b = false := by rw [optGt]

theorem optMax_some_some {Msg : Type*} [LinearOrder Msg] (a b : Msg) :
    optMax (some a) (some b) = some (max a b) := by rw [optMax]

theorem optMax_some_none {Msg : Type*} [LinearOrder Msg] (a : Msg) :
    optMax (some a) none = some a := by rw [optMax]

theorem optMax_none_left {Msg : Type*} [LinearOrder Msg] (b : Option Msg) :
    optMax none b = b := by cases b <;> rw [optMax]

theorem optLe_refl {Msg : Type*} [LinearOrder Msg] (a : Option Msg) : optLe a a :=
  fun m hm ↦ ⟨m, hm, le_rfl⟩

theorem optLe_trans {Msg : Type*} [LinearOrder Msg] {a b c : Option Msg}
    (hab : optLe a b) (hbc : optLe b c) : optLe a c := fun m hm ↦ by
  rcases hab m hm with ⟨m', hm', h1⟩
  rcases hbc m' hm' with ⟨m'', hm'', h2⟩
  exact ⟨m'', hm'', h1.trans h2⟩

theorem optLe_none {Msg : Type*} [LinearOrder Msg] (b : Option Msg) : optLe none b :=
  fun _ h ↦ by cases h

theorem optLe_some_iff {Msg : Type*} [LinearOrder Msg] (m₁ m₂ : Msg) :
    optLe (some m₁) (some m₂) ↔ m₁ ≤ m₂ := by
  constructor
  · intro h; rcases h m₁ rfl with ⟨m', h', hle⟩; cases h'; exact hle
  · intro h m hm; cases hm; exact ⟨m₂, rfl, h⟩

theorem optLe_optMax_left {Msg : Type*} [LinearOrder Msg] (a b : Option Msg) :
    optLe a (optMax a b) := by
  cases a with
  | none => exact optLe_none _
  | some x =>
    cases b with
    | none => exact optLe_refl _
    | some y => exact (optLe_some_iff x (max x y)).mpr (le_max_left x y)

theorem optLe_optMax_right {Msg : Type*} [LinearOrder Msg] (a b : Option Msg) :
    optLe b (optMax a b) := by
  cases a with
  | none => exact optLe_refl _
  | some x =>
    cases b with
    | none => exact optLe_none _
    | some y => exact (optLe_some_iff y (max x y)).mpr (le_max_right x y)

theorem optMax_eq_left_or_right {Msg : Type*} [LinearOrder Msg] (a b : Option Msg) :
    optMax a b = a ∨ optMax a b = b := by
  cases a with
  | none => exact Or.inr rfl
  | some x =>
    cases b with
    | none => exact Or.inl rfl
    | some y =>
      rcases le_total x y with h | h
      · exact Or.inr (by simp [optMax, max_eq_right h])
      · exact Or.inl (by simp [optMax, max_eq_left h])

theorem optMax_some_mem {Msg : Type*} [LinearOrder Msg] {a b : Option Msg} {m : Msg}
    (h : optMax a b = some m) : a = some m ∨ b = some m := by
  rcases optMax_eq_left_or_right a b with heq | heq
  · exact Or.inl (heq.symm.trans h)
  · exact Or.inr (heq.symm.trans h)

theorem optMax_isSome_left {Msg : Type*} [LinearOrder Msg] {a b : Option Msg}
    (h : a.isSome = true) : (optMax a b).isSome = true := by
  cases a with
  | none => cases h
  | some x => cases b <;> rfl

theorem optMax_isSome_right {Msg : Type*} [LinearOrder Msg] {a b : Option Msg}
    (h : b.isSome = true) : (optMax a b).isSome = true := by
  cases b with
  | none => cases h
  | some y => cases a <;> rfl

theorem optGt_iff {Msg : Type*} [LinearOrder Msg] (a b : Option Msg) :
    optGt a b = true ↔ ∃ m, a = some m ∧ ∀ m', b = some m' → m' < m := by
  cases a with
  | none => simp [optGt]
  | some x =>
    cases b with
    | none => simp [optGt]
    | some y =>
      simp only [optGt, decide_eq_true_eq, Option.some.injEq]
      exact ⟨fun h ↦ ⟨x, rfl, fun m' hm' ↦ hm' ▸ h⟩, fun ⟨_, hx, h⟩ ↦ hx ▸ h y rfl⟩

theorem optGt_of_optLe {Msg : Type*} [LinearOrder Msg] {a b c : Option Msg}
    (hgt : optGt a b = true) (hle : optLe a c) : optGt c b = true := by
  rw [optGt_iff] at hgt ⊢
  rcases hgt with ⟨m, ha, hlt⟩
  rcases hle m ha with ⟨m', hc, hmm'⟩
  exact ⟨m', hc, fun y hy ↦ lt_of_lt_of_le (hlt y hy) hmm'⟩

theorem optLe_or_optGt {Msg : Type*} [LinearOrder Msg] (a b : Option Msg) :
    optLe a b ∨ optGt a b = true := by
  cases a with
  | none => exact Or.inl (optLe_none b)
  | some x =>
    cases b with
    | none => exact Or.inr rfl
    | some y =>
      rcases le_or_gt x y with h | h
      · exact Or.inl ((optLe_some_iff x y).mpr h)
      · exact Or.inr (by simp [optGt, h])

end OptionOrderHelpers

section ProductDetDecayInterleave

/-- One deterministic synchronous radio step without local randomness. -/
noncomputable def detStep {V S₁ M₁ : Type*} (G : SimpleGraph V)
    (detSend : ℕ → S₁ → Option M₁) (detRecv : ℕ → S₁ → Option M₁ → S₁)
    (r : ℕ) (cfg : V → S₁) : V → S₁ :=
  fun v ↦ detRecv r (cfg v) (radioDeliver G (fun u ↦ detSend r (cfg u)) v)

/-- `k`-round deterministic synchronous radio execution. -/
noncomputable def detRun {V S₁ M₁ : Type*} (G : SimpleGraph V)
    (detSend : ℕ → S₁ → Option M₁) (detRecv : ℕ → S₁ → Option M₁ → S₁)
    (x : V → S₁) : ℕ → V → S₁
  | 0 => x
  | k + 1 => detStep G detSend detRecv k (detRun G detSend detRecv x k)

theorem detStep_eq {V S₁ M₁ : Type*} (G : SimpleGraph V)
    (detSend : ℕ → S₁ → Option M₁) (detRecv : ℕ → S₁ → Option M₁ → S₁)
    (r : ℕ) (cfg : V → S₁) (v : V) :
    detStep G detSend detRecv r cfg v =
      detRecv r (cfg v) (radioDeliver G (fun u ↦ detSend r (cfg u)) v) := by
  rw [detStep]

theorem detRun_zero {V S₁ M₁ : Type*} (G : SimpleGraph V)
    (detSend : ℕ → S₁ → Option M₁) (detRecv : ℕ → S₁ → Option M₁ → S₁)
    (x : V → S₁) : detRun G detSend detRecv x 0 = x := by
  rw [detRun]

theorem detRun_succ {V S₁ M₁ : Type*} (G : SimpleGraph V)
    (detSend : ℕ → S₁ → Option M₁) (detRecv : ℕ → S₁ → Option M₁ → S₁)
    (x : V → S₁) (k : ℕ) :
    detRun G detSend detRecv x (k + 1) =
      detStep G detSend detRecv k (detRun G detSend detRecv x k) := by
  rw [detRun]

/-- Round-alternating time multiplexing of a deterministic fast schedule channel (even rounds)
and a static `Decay` slow channel (odd rounds) on independent product coordinates
`S₁ × DecayState M₂`. -/
noncomputable def prodDetDecay {S₁ M₁ M₂ : Type*} (L : ℕ)
    (detSend : ℕ → S₁ → Option M₁)
    (detRecv : ℕ → S₁ → Option M₁ → S₁)
    (decayMsg : S₁ → Option M₂) :
    RadioProtocol S₁ (S₁ × DecayState M₂) (Unit ⊕ Bool) (M₁ ⊕ M₂) (S₁ × Option M₂) where
  init s := (s, (decayProtocol M₂ L).init (decayMsg s))
  coin r st :=
    if r % 2 = 0 then (PMF.pure ()).map Sum.inl
    else ((decayProtocol M₂ L).coin (r / 2) st.2).map Sum.inr
  send r st c :=
    if r % 2 = 0 then
      match c with
      | Sum.inl _ => (detSend (r / 2) st.1).map Sum.inl
      | Sum.inr _ => none
    else
      match c with
      | Sum.inr b => ((decayProtocol M₂ L).send (r / 2) st.2 b).map Sum.inr
      | Sum.inl _ => none
  recv r st c h :=
    if r % 2 = 0 then
      match c with
      | Sum.inl _ =>
        let h₁ := match h with | some (Sum.inl m) => some m | _ => none
        (detRecv (r / 2) st.1 h₁, st.2)
      | Sum.inr _ => st
    else
      match c with
      | Sum.inr b =>
        let h₂ := match h with | some (Sum.inr m) => some m | _ => none
        (st.1, (decayProtocol M₂ L).recv (r / 2) st.2 b h₂)
      | Sum.inl _ => st
  output st := (st.1, (decayProtocol M₂ L).output st.2)

theorem prodDetDecay_init {S₁ M₁ M₂ : Type*} (L : ℕ)
    (detSend : ℕ → S₁ → Option M₁) (detRecv : ℕ → S₁ → Option M₁ → S₁)
    (decayMsg : S₁ → Option M₂) (s : S₁) :
    (prodDetDecay L detSend detRecv decayMsg).init s =
      (s, (decayProtocol M₂ L).init (decayMsg s)) := by simp only [prodDetDecay]

theorem prodDetDecay_send {S₁ M₁ M₂ : Type*} (L : ℕ)
    (detSend : ℕ → S₁ → Option M₁) (detRecv : ℕ → S₁ → Option M₁ → S₁)
    (decayMsg : S₁ → Option M₂) (r : ℕ) (st : S₁ × DecayState M₂) (c : Unit ⊕ Bool) :
    (prodDetDecay L detSend detRecv decayMsg).send r st c =
      if r % 2 = 0 then
        match c with | Sum.inl _ => (detSend (r / 2) st.1).map Sum.inl | Sum.inr _ => none
      else
        match c with
        | Sum.inr b => ((decayProtocol M₂ L).send (r / 2) st.2 b).map Sum.inr
        | Sum.inl _ => none := by simp only [prodDetDecay]; rfl

theorem prodDetDecay_recv {S₁ M₁ M₂ : Type*} (L : ℕ)
    (detSend : ℕ → S₁ → Option M₁) (detRecv : ℕ → S₁ → Option M₁ → S₁)
    (decayMsg : S₁ → Option M₂) (r : ℕ) (st : S₁ × DecayState M₂) (c : Unit ⊕ Bool)
    (h : Option (M₁ ⊕ M₂)) :
    (prodDetDecay L detSend detRecv decayMsg).recv r st c h =
      if r % 2 = 0 then
        match c with
        | Sum.inl _ =>
          let h₁ := match h with | some (Sum.inl m) => some m | _ => none
          (detRecv (r / 2) st.1 h₁, st.2)
        | Sum.inr _ => st
      else
        match c with
        | Sum.inr b =>
          let h₂ := match h with | some (Sum.inr m) => some m | _ => none
          (st.1, (decayProtocol M₂ L).recv (r / 2) st.2 b h₂)
        | Sum.inl _ => st := by simp only [prodDetDecay]; rfl

theorem prodDetDecay_output {S₁ M₁ M₂ : Type*} (L : ℕ)
    (detSend : ℕ → S₁ → Option M₁) (detRecv : ℕ → S₁ → Option M₁ → S₁)
    (decayMsg : S₁ → Option M₂) (st : S₁ × DecayState M₂) :
    (prodDetDecay L detSend detRecv decayMsg).output st =
      (st.1, (decayProtocol M₂ L).output st.2) := by simp only [prodDetDecay]

private theorem pi_pure_inl {V : Type*} [Fintype V] {β : Type*} [Finite β] :
    (Cslib.Probability.PMF.pi fun _ : V ↦ (PMF.pure (Sum.inl ()) : PMF (Unit ⊕ β))) =
      PMF.pure (fun _ : V ↦ Sum.inl ()) := by
  classical
  ext f
  by_cases hf : f = fun _ : V ↦ Sum.inl ()
  · subst hf
    simp [Cslib.Probability.PMF.pi_apply]
  · simp only [PMF.pure_apply, hf, ↓reduceIte, Cslib.Probability.PMF.pi_apply]
    have hex : ∃ v, f v ≠ Sum.inl () := by
      by_contra hall; push Not at hall; exact hf (funext hall)
    rcases hex with ⟨v, hv⟩
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

private theorem radioDeliver_option_map {V M M' : Type*} (G : SimpleGraph V)
    (f : M → M') (tx : V → Option M) (v : V) :
    radioDeliver G (fun u ↦ (tx u).map f) v = (radioDeliver G tx v).map f := by
  cases h : radioDeliver G tx v with
  | none =>
    cases h' : radioDeliver G (fun u ↦ (tx u).map f) v with
    | none => rfl
    | some m' =>
      rcases (radioDeliver_eq_some_iff ..).mp h' with ⟨hv0, u, hvu, hu, huniq⟩
      have hv0' : tx v = none := by cases htxv : tx v <;> simp [htxv] at hv0 ⊢
      cases htxu : tx u with
      | none => simp [htxu] at hu
      | some m =>
        have hdel : radioDeliver G tx v = some m := by
          rw [radioDeliver_eq_some_iff]
          refine ⟨hv0', u, hvu, htxu, fun w hvw htw ↦ huniq w hvw ?_⟩
          cases htxw : tx w with
          | none => simp [htxw] at htw
          | some mw => simp
        rw [hdel] at h; cases h
  | some m =>
    rcases (radioDeliver_eq_some_iff ..).mp h with ⟨hv0, u, hvu, hu, huniq⟩
    rw [Option.map_some, radioDeliver_eq_some_iff]
    refine ⟨by simp [hv0], u, hvu, by simp [hu], fun w hvw htw ↦ ?_⟩
    exact huniq w hvw (by cases htxw : tx w <;> simp [htxw] at htw ⊢)

private theorem pi_map_inr {V α β : Type*} [Fintype V] [Finite α] [Finite β]
    (p : V → PMF β) :
    (Cslib.Probability.PMF.pi fun v ↦ (p v).map (Sum.inr : β → α ⊕ β)) =
      (Cslib.Probability.PMF.pi p).map (fun f v ↦ Sum.inr (f v)) := by
  classical
  ext g
  by_cases hall : ∀ v, ∃ b, g v = Sum.inr b
  · choose b hb using hall
    have hge : g = fun v ↦ Sum.inr (b v) := funext hb
    subst hge
    rw [Cslib.Probability.PMF.pi_apply, PMF.map_apply, tsum_eq_single b]
    · simp only [↓reduceIte, Cslib.Probability.PMF.pi_apply]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [PMF.map_apply, tsum_eq_single (b v)]
      · simp
      · intro x hxb; simp [Ne.symm hxb]
    · intro f hfb
      have hne : (fun v ↦ (Sum.inr (b v) : α ⊕ β)) ≠ fun v ↦ Sum.inr (f v) := fun h ↦
        hfb (funext fun v ↦ Sum.inr.inj (congrFun h v).symm)
      simp [hne]
  · push Not at hall
    rcases hall with ⟨v, hv⟩
    have hnone : ∀ f : V → β, g ≠ fun u ↦ Sum.inr (f u) := fun f h ↦ hv (f v) (congrFun h v)
    rw [PMF.map_apply, Cslib.Probability.PMF.pi_apply]
    rw [tsum_eq_zero_iff.mpr fun a ↦ by simp [hnone a]]
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    rw [PMF.map_apply]
    exact tsum_eq_zero_iff.mpr fun x ↦ by simp [hv x]

/-- Exact state distribution of `prodDetDecay` after `2 * k` rounds: deterministic `detRun` on
coordinate 1 and independent `(decayProtocol M₂ L).runState` on coordinate 2. -/
theorem prodDetDecay_runState {V S₁ M₁ M₂ : Type*} [Fintype V]
    (G : SimpleGraph V) (L : ℕ)
    (detSend : ℕ → S₁ → Option M₁) (detRecv : ℕ → S₁ → Option M₁ → S₁)
    (decayMsg : S₁ → Option M₂) (x : V → S₁) (k : ℕ) :
    (prodDetDecay L detSend detRecv decayMsg).runState G x (2 * k) =
      ((decayProtocol M₂ L).runState G (fun v ↦ decayMsg (x v)) k).map
        (fun dcfg v ↦ (detRun G detSend detRecv x k v, dcfg v)) := by
  induction k with
  | zero =>
    simp [RadioProtocol.runState_zero, PMF.pure_map, prodDetDecay, detRun_zero]
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, RadioProtocol.runState_succ,
      RadioProtocol.runState_succ, ih, PMF.bind_map]
    have heven : ∀ dcfg : V → DecayState M₂,
        (prodDetDecay L detSend detRecv decayMsg).step G (2 * k)
            (fun v ↦ (detRun G detSend detRecv x k v, dcfg v)) =
          PMF.pure (fun v ↦ (detRun G detSend detRecv x (k + 1) v, dcfg v)) := fun dcfg ↦ by
      rw [RadioProtocol.step_eq_map_pi]
      have hmod : 2 * k % 2 = 0 := Nat.mul_mod_right 2 k
      have hdiv : 2 * k / 2 = k := Nat.mul_div_right k (by omega)
      simp only [prodDetDecay, hmod, ↓reduceIte, PMF.pure_map, pi_pure_inl, hdiv]
      congr 1; funext v
      rw [radioDeliver_option_map G Sum.inl, detRun_succ, detStep]
      cases radioDeliver G (fun u ↦ detSend k (detRun G detSend detRecv x k u)) v <;> rfl
    have hstep_even :
        ((decayProtocol M₂ L).runState G (fun v ↦ decayMsg (x v)) k).bind
          ((prodDetDecay L detSend detRecv decayMsg).step G (2 * k) ∘
            fun dcfg v ↦ (detRun G detSend detRecv x k v, dcfg v)) =
        ((decayProtocol M₂ L).runState G (fun v ↦ decayMsg (x v)) k).bind
          (fun dcfg ↦ PMF.pure (fun v ↦ (detRun G detSend detRecv x (k + 1) v, dcfg v))) := by
      congr 1; funext dcfg; exact heven dcfg
    rw [hstep_even, PMF.bind_bind]
    simp_rw [PMF.pure_bind]
    rw [RadioProtocol.runState_succ, PMF.map_bind]
    congr 1
    funext dcfg
    rw [RadioProtocol.step_eq_map_pi, RadioProtocol.step_eq_map_pi]
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp only [prodDetDecay, hmod, one_ne_zero, ↓reduceIte, hdiv, pi_map_inr, PMF.map_comp]
    congr 1; funext coins v
    dsimp only [Function.comp_def]
    rw [radioDeliver_option_map G Sum.inr]
    cases radioDeliver G (fun u ↦ (decayProtocol M₂ L).send k (dcfg u) (coins u)) v <;> rfl

/-- Exact output distribution of `prodDetDecay` after `2 * k` rounds. -/
theorem prodDetDecay_run {V S₁ M₁ M₂ : Type*} [Fintype V]
    (G : SimpleGraph V) (L : ℕ)
    (detSend : ℕ → S₁ → Option M₁) (detRecv : ℕ → S₁ → Option M₁ → S₁)
    (decayMsg : S₁ → Option M₂) (x : V → S₁) (k : ℕ) :
    (prodDetDecay L detSend detRecv decayMsg).run G x (2 * k) =
      ((decayProtocol M₂ L).run G (fun v ↦ decayMsg (x v)) k).map
        (fun heard v ↦ (detRun G detSend detRecv x k v, heard v)) := by
  rw [RadioProtocol.run_eq_map_runState, prodDetDecay_runState, PMF.map_comp,
    RadioProtocol.run_eq_map_runState, PMF.map_comp]
  rfl

/-- Deterministic-reduction failure bound for `prodDetDecay` composed with a local merge function
`merge`: if `DecayOK` on the block-start `decayMsg` implies `good`, then `2 * (R * L)` rounds
fail with probability at most `n ^ (-c)`. -/
theorem prodDetDecay_map_failure_le {V S₁ M₁ M₂ O : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) (c L R : ℕ) (hL : 1 ≤ L)
    (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R : ℝ))
    (detSend : ℕ → S₁ → Option M₁) (detRecv : ℕ → S₁ → Option M₁ → S₁)
    (decayMsg : S₁ → Option M₂) (merge : S₁ → Option M₂ → O)
    (x : V → S₁) (good : (V → O) → Prop)
    (hgood : ∀ heard : V → Option M₂, DecayOK G (fun v ↦ decayMsg (x v)) heard →
      good (fun v ↦ merge (detRun G detSend detRecv x (R * L) v) (heard v))) :
    ((((prodDetDecay L detSend detRecv decayMsg).mapOutput fun p ↦ merge p.1 p.2).run G x
        (2 * (R * L))).toOuterMeasure {y | ¬ good y}).toReal ≤
      (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
  rw [RadioProtocol.mapOutput_run, prodDetDecay_run, PMF.map_comp, PMF.toOuterMeasure_map_apply]
  let f : (V → Option M₂) → V → O := fun heard v ↦
    merge (detRun G detSend detRecv x (R * L) v) (heard v)
  have hsub : f ⁻¹' {y | ¬ good y} ⊆ {heard | ¬ DecayOK G (fun v ↦ decayMsg (x v)) heard} :=
    fun heard hnot hok ↦ hnot (hgood heard hok)
  let μ := (decayProtocol M₂ L).run G (fun v ↦ decayMsg (x v)) (R * L)
  have hmono : (μ.toOuterMeasure (f ⁻¹' {y | ¬ good y})).toReal ≤
      (μ.toOuterMeasure {heard | ¬ DecayOK G (fun v ↦ decayMsg (x v)) heard}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (MeasureTheory.OuterMeasure.mono μ.toOuterMeasure hsub)
  exact hmono.trans (decayProtocol_ok_whp G hn c L R hL hcard hR (fun v ↦ decayMsg (x v)))

end ProductDetDecayInterleave

section DownwardAndUpwardICP

/-- Rank-gap spacing `S_gap = 2 * (R * L) + 4` between consecutive Strahler ranks in fast/slow
intra-cluster propagation schedules. -/
def icpGap (L R : ℕ) : ℕ := 2 * (R * L) + 4

/-- Downward fast-schedule transmission tick for an interior node at layer `i` and rank `rk`. -/
def icpDownTime (L R i rk : ℕ) : ℕ := i + (L - rk) * icpGap L R

/-- Upward fast-schedule transmission tick for an interior node at layer `i ≤ ℓ` and rank `rk`. -/
def icpUpTime (L R ℓ i rk : ℕ) : ℕ := (ℓ - i) + rk * icpGap L R

/-- Number of `(2 * R * L)`-round macro-blocks for one downward or upward ICP pass of cutoff `ℓ`. -/
def icpNumBlocks (L R ℓ : ℕ) : ℕ := (ℓ + L * icpGap L R) / (R * L) + 2

/-- Total synchronous radio rounds of one downward or upward ICP pass (`O(ℓ + R * L^2)`). -/
def icpPhaseRounds (L R ℓ : ℕ) : ℕ := icpNumBlocks L R ℓ * (2 * (R * L))

theorem icpGap_eq (L R : ℕ) : icpGap L R = 2 * (R * L) + 4 := by rw [icpGap]

theorem icpDownTime_eq (L R i rk : ℕ) : icpDownTime L R i rk = i + (L - rk) * icpGap L R := by
  rw [icpDownTime]

theorem icpUpTime_eq (L R ℓ i rk : ℕ) : icpUpTime L R ℓ i rk = (ℓ - i) + rk * icpGap L R := by
  rw [icpUpTime]

theorem icpNumBlocks_eq (L R ℓ : ℕ) :
    icpNumBlocks L R ℓ = (ℓ + L * icpGap L R) / (R * L) + 2 := by
  rw [icpNumBlocks]

theorem icpPhaseRounds_eq (L R ℓ : ℕ) :
    icpPhaseRounds L R ℓ = icpNumBlocks L R ℓ * (2 * (R * L)) := by
  rw [icpPhaseRounds]

theorem icpDownTime_lt_total {L R ℓ i rk : ℕ} (hRL : 0 < R * L) (hi : i ≤ ℓ) :
    icpDownTime L R i rk < icpNumBlocks L R ℓ * (R * L) := by
  rw [icpDownTime, icpNumBlocks]
  have hle : i + (L - rk) * icpGap L R ≤ ℓ + L * icpGap L R := by
    have : (L - rk) * icpGap L R ≤ L * icpGap L R := Nat.mul_le_mul_right _ (Nat.sub_le L rk)
    omega
  have hdiv := Nat.lt_mul_div_succ (ℓ + L * icpGap L R) hRL
  rw [Nat.mul_comm (R * L), Nat.add_mul, one_mul] at hdiv
  rw [Nat.add_mul]
  omega

theorem icpUpTime_lt_total {L R ℓ i rk : ℕ} (hRL : 0 < R * L) (hrk : rk ≤ L) :
    icpUpTime L R ℓ i rk < icpNumBlocks L R ℓ * (R * L) := by
  rw [icpUpTime, icpNumBlocks]
  have hle : (ℓ - i) + rk * icpGap L R ≤ ℓ + L * icpGap L R := by
    have h1 : ℓ - i ≤ ℓ := Nat.sub_le ℓ i
    have h2 : rk * icpGap L R ≤ L * icpGap L R := Nat.mul_le_mul_right _ hrk
    omega
  have hdiv := Nat.lt_mul_div_succ (ℓ + L * icpGap L R) hRL
  rw [Nat.mul_comm (R * L), Nat.add_mul, one_mul] at hdiv
  rw [Nat.add_mul]
  omega

theorem partition_layer_zero_centerId {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {M : Finset V} {T B : ℕ} {info : V → ClusterNodeInfo T B} (hpart : PartitionGood G M T B info)
    {w : V} (hw : (info w).interiorLvl = some 0) :
    (info w).centerId = (info w).selfId := by
  have h0 := (hpart.interior_layer_zero_iff w).mp hw
  rcases hpart.claimed_winner w with ⟨w', hcid, hd, _, _⟩
  have hd0 : G.dist w w'.1 = 0 := hd.symm.trans h0.2
  have hww' : w = w'.1 :=
    (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
      (not_not.mpr (hconn w w'.1))
  subst hww'
  exact hcid

private theorem downTime_inj_near {L R i₁ i₂ r₁ r₂ : ℕ}
    (hr₁ : r₁ ≤ L) (hr₂ : r₂ ≤ L) (hi : i₁ ≤ i₂ + 2 ∧ i₂ ≤ i₁ + 2)
    (heq : icpDownTime L R i₁ r₁ = icpDownTime L R i₂ r₂) :
    r₁ = r₂ ∧ i₁ = i₂ := by
  rw [icpDownTime_eq, icpDownTime_eq, icpGap_eq] at heq
  have h1 : L - r₁ = L - r₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (L - r₁ + 1) * (2 * (R * L) + 4) ≤ (L - r₂) * (2 * (R * L) + 4) :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, one_mul] at this; omega
    · have : (L - r₂ + 1) * (2 * (R * L) + 4) ≤ (L - r₁) * (2 * (R * L) + 4) :=
        Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, one_mul] at this; omega
  have hr : r₁ = r₂ := by omega
  subst hr
  exact ⟨rfl, by omega⟩

/-- Local node state during one downward ICP pass, carrying arbitrary auxiliary data `Carry`. -/
@[ext]
structure DownICPState (T B : ℕ) (Msg Carry : Type*) where
  /-- Precomputed fast/slow intra-cluster schedule info at this node. -/
  sched : ScheduleNodeInfo T B
  /-- Payload received from this node's cluster center so far (`none` if not yet received). -/
  val : Option Msg
  /-- Current macro-block counter `0, 1, ..., icpNumBlocks L R ℓ`. -/
  blockIdx : ℕ
  /-- Auxiliary local payload preserved untouched across the pass. -/
  carry : Carry

/-- Fast-channel transmit rule for round `j < R * L` of a downward ICP macro-block. -/
def downICPFastSend {T B : ℕ} {Msg Carry : Type*} (L R ℓ : ℕ)
    (j : ℕ) (st : DownICPState T B Msg Carry) : Option ((Fin B → Bool) × Msg) :=
  match st.sched.cluster.interiorLvl, st.val with
  | some i, some m =>
    if i ≤ ℓ && st.sched.isFastParent &&
        decide (icpDownTime L R i st.sched.rk = st.blockIdx * (R * L) + j) then
      some (st.sched.cluster.selfId, m)
    else none
  | _, _ => none

/-- Fast-channel receive rule for round `j < R * L` of a downward ICP macro-block. -/
def downICPFastRecv {T B : ℕ} {Msg Carry : Type*} (ℓ : ℕ)
    (_j : ℕ) (st : DownICPState T B Msg Carry) (heard : Option ((Fin B → Bool) × Msg)) :
    DownICPState T B Msg Carry :=
  match st.sched.cluster.interiorLvl, st.val, heard with
  | some i, none, some (pid, m) =>
    if i ≤ ℓ && (some pid == st.sched.parentId) then { st with val := some m } else st
  | _, _, _ => st

/-- Slow-channel `Decay` message snapshot at the start of a downward ICP macro-block. -/
def downICPSlowMsg {T B : ℕ} {Msg Carry : Type*} (ℓ : ℕ)
    (st : DownICPState T B Msg Carry) : Option ((Fin B → Bool) × Msg) :=
  match st.sched.cluster.interiorLvl, st.val with
  | some i, some m => if i ≤ ℓ then some (st.sched.cluster.centerId, m) else none
  | _, _ => none

/-- End-of-block merge for one downward ICP macro-block. -/
def downICPMerge {T B : ℕ} {Msg Carry : Type*} (ℓ : ℕ)
    (st : DownICPState T B Msg Carry) (heard : Option ((Fin B → Bool) × Msg)) :
    DownICPState T B Msg Carry :=
  let val' :=
    match st.sched.cluster.interiorLvl, st.val, heard with
    | some i, none, some (cid, m) =>
      if i ≤ ℓ && (cid == st.sched.cluster.centerId) then some m else none
    | _, v, _ => v
  { st with val := val', blockIdx := st.blockIdx + 1 }

/-- One `(2 * R * L)`-round interleaved macro-block of downward ICP. -/
noncomputable def downICPBlockProtocol (T B L R ℓ : ℕ) (Msg Carry : Type*) :=
  (prodDetDecay L
    (downICPFastSend (T := T) (B := B) (Msg := Msg) (Carry := Carry) L R ℓ)
    (downICPFastRecv (T := T) (B := B) (Msg := Msg) (Carry := Carry) ℓ)
    (downICPSlowMsg (T := T) (B := B) (Msg := Msg) (Carry := Carry) ℓ)).mapOutput
    fun p ↦ downICPMerge ℓ p.1 p.2

/-- Full downward intra-cluster broadcast protocol (`icpPhaseRounds L R ℓ = O(ℓ + log^3 n)` rounds),
polymorphic in arbitrary payload `Msg` and carried state `Carry`. Input is
`(sched, initCenterVal, carry)` and output is `(downVal, carry)`. -/
noncomputable def downwardICPProtocol (T B L R ℓ : ℕ) (Msg Carry : Type*) :=
  ((radioIterate (downICPBlockProtocol T B L R ℓ Msg Carry) (2 * (R * L))).comapInput
    fun inp : ScheduleNodeInfo T B × Option Msg × Carry ↦
      let val0 := if inp.1.cluster.interiorLvl == some 0 then inp.2.1 else none
      ({ sched := inp.1, val := val0, blockIdx := 0, carry := inp.2.2 } :
        DownICPState T B Msg Carry)).mapOutput
    fun st ↦ (st.val, st.carry)

/-- **Downward ICP Correctness Theorem**: given `PartitionGood` and `ScheduleGood`,
`downwardICPProtocol` runs in `icpPhaseRounds L R ℓ = O(ℓ + R * L^2)` rounds and w.h.p.
(failure `≤ icpNumBlocks L R ℓ * n^(-c)`) delivers `initVal w` to every interior node in `I(C_w)`
at depth `≤ ℓ`, preserving `carry` identically and never corrupting values across clusters. -/
theorem downwardICPProtocol_correct_whp {V Msg Carry : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {M : Finset V} {T B L R ℓ c : ℕ}
    (hL : 1 ≤ L) (hRpos : 0 < R) (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R : ℝ))
    {info : V → ClusterNodeInfo T B} (hpart : PartitionGood G M T B info)
    {sched : V → ScheduleNodeInfo T B} (hsched : ScheduleGood G M T B L info sched)
    (initVal : V → Option Msg) (carry : V → Carry) :
    (((downwardICPProtocol T B L R ℓ Msg Carry).run G
        (fun v ↦ (sched v, initVal v, carry v)) (icpPhaseRounds L R ℓ)).toOuterMeasure
      {out | ¬ ((∀ v, (out v).2 = carry v) ∧
        (∀ v m, (out v).1 = some m →
          ∃ w, (info w).interiorLvl = some 0 ∧ (info v).centerId = (info w).selfId ∧
            initVal w = some m) ∧
        (∀ w, (info w).interiorLvl = some 0 →
          ∀ v i, (info v).interiorLvl = some i → i ≤ ℓ →
            (info v).centerId = (info w).selfId → (out v).1 = initVal w))}).toReal ≤
      (icpNumBlocks L R ℓ : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
  classical
  have hRL : 0 < R * L := Nat.mul_pos hRpos (by omega)
  have h2RL : 0 < 2 * (R * L) := by omega
  rw [downwardICPProtocol, icpPhaseRounds, RadioProtocol.mapOutput_run,
    RadioProtocol.comapInput_run,
    radioIterate_run_eq_iterBind _ _ h2RL, PMF.toOuterMeasure_map_apply]
  let initSt : V → DownICPState T B Msg Carry := fun v ↦
    { sched := sched v,
      val := if (sched v).cluster.interiorLvl == some 0 then initVal v else none,
      blockIdx := 0, carry := carry v }
  -- Soundness predicate: every non-`none` value comes from the node's own layer-0 cluster center.
  let ValSound (st : V → DownICPState T B Msg Carry) : Prop :=
    ∀ v m, (st v).val = some m →
      ∃ w, (info w).interiorLvl = some 0 ∧ (info v).centerId = (info w).selfId ∧
        initVal w = some m
  -- Block invariant at the start of macro-block `b`:
  let BlockInv (b : ℕ) (st : V → DownICPState T B Msg Carry) : Prop :=
    (∀ v, (st v).sched = sched v ∧ (st v).blockIdx = b ∧ (st v).carry = carry v) ∧
    ValSound st ∧
    (∀ w, (info w).interiorLvl = some 0 → ∀ m, initVal w = some m →
      ∀ v i, (info v).interiorLvl = some i → i ≤ ℓ → (info v).centerId = (info w).selfId →
        (i = 0 ∨ icpDownTime L R i (sched v).rk ≤ b * (R * L)) → (st v).val = some m) ∧
    (∀ w, (info w).interiorLvl = some 0 → ∀ m, initVal w = some m →
      ∀ v i_p, (info v).interiorLvl = some (i_p + 1) → i_p + 1 ≤ ℓ →
        (info v).centerId = (info w).selfId →
        ∀ p, G.Adj p v → (info p).interiorLvl = some i_p →
          (sched v).isFastChild = false → (sched v).rk < (sched p).rk →
          icpDownTime L R i_p (sched p).rk + (R * L) ≤ b * (R * L) → (st v).val = some m)
  -- Helper: given `ValSound st` and `centerId v = selfId w` with `lvl w = some 0`, if `(st v).val =
  -- some m'` then `some m' = initVal w`!
  have hval_eq_of_sound : ∀ st, ValSound st → ∀ w, (info w).interiorLvl = some 0 →
      ∀ v m', (info v).centerId = (info w).selfId → (st v).val = some m' →
      initVal w = some m' := fun st hsnd w hw v m' hcid hvm ↦ by
    rcases hsnd v m' hvm with ⟨w', _, hcid', hw'm⟩
    have hww' : w' = w := hpart.ids_injective (hcid'.symm.trans hcid)
    subst hww'; exact hw'm
  -- Helper: `downICPFastRecv` preserves `sched`, `blockIdx`, `carry`, and any existing `some m`.
  have hrecv_pres : ∀ j (st : DownICPState T B Msg Carry) heard,
      (downICPFastRecv ℓ j st heard).sched = st.sched ∧
      (downICPFastRecv ℓ j st heard).blockIdx = st.blockIdx ∧
      (downICPFastRecv ℓ j st heard).carry = st.carry ∧
      (∀ m, st.val = some m → (downICPFastRecv ℓ j st heard).val = some m) := by
    intro j st heard
    unfold downICPFastRecv
    cases hl : st.sched.cluster.interiorLvl with
    | none => exact ⟨rfl, rfl, rfl, fun _ h ↦ h⟩
    | some i =>
      cases hv : st.val with
      | some m₀ =>
        cases heard <;> exact ⟨rfl, rfl, rfl, fun _ h ↦ by rw [hv]; exact h⟩
      | none =>
        cases heard with
        | none => exact ⟨rfl, rfl, rfl, fun _ h ↦ by cases h⟩
        | some hm =>
          dsimp only
          split_ifs <;> exact ⟨rfl, rfl, rfl, fun _ h ↦ by cases h⟩
  -- Prove one macro-block preserves `BlockInv b → BlockInv (b + 1)` with failure `≤ n ^ (-c)`!
  have hstep : ∀ b st, BlockInv b st →
      (((downICPBlockProtocol T B L R ℓ Msg Carry).run G st (2 * (R * L))).toOuterMeasure
        {st' | ¬ BlockInv (b + 1) st'}).toReal ≤ (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    intro b st ⟨hmeta, hsnd, hdown, hslow⟩
    refine prodDetDecay_map_failure_le G hn c L R hL hcard hR _ _ _ _ st (BlockInv (b + 1))
      fun heard hok ↦ ?_
    let fRun := detRun G
      (downICPFastSend (T := T) (B := B) (Msg := Msg) (Carry := Carry) L R ℓ)
      (downICPFastRecv (T := T) (B := B) (Msg := Msg) (Carry := Carry) ℓ) st
    -- Inner deterministic fast-channel induction for `j = 0, ..., R * L`:
    have hfast : ∀ j ≤ R * L,
        (∀ v, (fRun j v).sched = sched v ∧ (fRun j v).blockIdx = b ∧ (fRun j v).carry = carry v) ∧
        ValSound (fRun j) ∧
        (∀ v m, (st v).val = some m → (fRun j v).val = some m) ∧
        (∀ w, (info w).interiorLvl = some 0 → ∀ m, initVal w = some m →
          ∀ v i, (info v).interiorLvl = some i → i ≤ ℓ → (info v).centerId = (info w).selfId →
            (i = 0 ∨ icpDownTime L R i (sched v).rk ≤ b * (R * L) + j) →
            (fRun j v).val = some m) := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨hmeta, hsnd, fun _ _ h ↦ h, fun w hw m hm v i hvi hi hcid hor ↦
          hdown w hw m hm v i hvi hi hcid (by simpa using hor)⟩
      | succ j ih =>
        intro hj
        rcases ih (by omega) with ⟨hm_j, hsnd_j, hmono_j, hdown_j⟩
        have hfStep : ∀ v, fRun (j + 1) v = downICPFastRecv ℓ j (fRun j v)
            (radioDeliver G (fun u ↦ downICPFastSend L R ℓ j (fRun j u)) v) := fun v ↦ by
          dsimp only [fRun]; rw [detRun_succ, detStep]
        have hmeta_s : ∀ v, (fRun (j + 1) v).sched = sched v ∧
            (fRun (j + 1) v).blockIdx = b ∧ (fRun (j + 1) v).carry = carry v := fun v ↦ by
          rw [hfStep v]
          have hr := hrecv_pres j (fRun j v)
            (radioDeliver G (fun u ↦ downICPFastSend L R ℓ j (fRun j u)) v)
          exact ⟨hr.1.trans (hm_j v).1, hr.2.1.trans (hm_j v).2.1, hr.2.2.1.trans (hm_j v).2.2⟩
        have hmono_s : ∀ v m, (fRun j v).val = some m → (fRun (j + 1) v).val = some m :=
          fun v m hv ↦ by rw [hfStep v]; exact (hrecv_pres j (fRun j v) _).2.2.2 m hv
        have hsnd_s : ValSound (fRun (j + 1)) := by
          intro v m hvm
          rw [hfStep v] at hvm
          unfold downICPFastRecv at hvm
          cases hv0 : (fRun j v).val with
          | some m₀ =>
            have heq : m₀ = m := by
              cases hlv : (fRun j v).sched.cluster.interiorLvl <;>
                cases hdel : radioDeliver G (fun u ↦ downICPFastSend L R ℓ j (fRun j u)) v <;>
                (simp only [hlv, hv0, hdel] at hvm; exact Option.some.inj hvm)
            subst heq; exact hsnd_j v m₀ hv0
          | none =>
            cases hlv : (fRun j v).sched.cluster.interiorLvl with
            | none =>
              rw [hlv, hv0] at hvm; cases hvm
            | some i =>
              cases hdel : radioDeliver G (fun u ↦ downICPFastSend L R ℓ j (fRun j u)) v with
              | none =>
                rw [hlv, hv0, hdel] at hvm; dsimp only at hvm; rw [hv0] at hvm; cases hvm
              | some pm =>
                rcases pm with ⟨pid, m'⟩
                rw [hlv, hv0, hdel] at hvm; dsimp only at hvm
                split_ifs at hvm with hcond
                · have hm' : m' = m := Option.some.inj hvm
                  subst hm'
                  rcases (radioDeliver_eq_some_iff ..).mp hdel with ⟨_, u, hvu, htxu, _⟩
                  unfold downICPFastSend at htxu
                  cases hlu : (fRun j u).sched.cluster.interiorLvl with
                  | none => rw [hlu] at htxu; cases htxu
                  | some iu =>
                    cases hvu_val : (fRun j u).val with
                    | none => rw [hlu, hvu_val] at htxu; cases htxu
                    | some mu =>
                      rw [hlu, hvu_val] at htxu; dsimp only at htxu
                      split_ifs at htxu with hcu
                      have hmu : mu = m' := congrArg Prod.snd (Option.some.inj htxu)
                      subst hmu
                      rcases hsnd_j u mu hvu_val with ⟨w, hw0, hcid_u, hwm⟩
                      have hvi : (info v).interiorLvl = some i := by
                        rwa [(hm_j v).1, hsched.cluster_eq v] at hlv
                      have hui : (info u).interiorLvl = some iu := by
                        rwa [(hm_j u).1, hsched.cluster_eq u] at hlu
                      have hsame := (hpart.interior_adj v u i iu hvu hvi hui).1
                      exact ⟨w, hw0, hsame.trans hcid_u, hwm⟩
                · rw [hv0] at hvm; cases hvm
        refine ⟨hmeta_s, hsnd_s, fun v m h ↦ hmono_s v m (hmono_j v m h),
          fun w hw m hm v i hvi hi hcid hor ↦ ?_⟩
        by_cases hold : i = 0 ∨ icpDownTime L R i (sched v).rk ≤ b * (R * L) + j
        · exact hmono_s v m (hdown_j w hw m hm v i hvi hi hcid hold)
        · have hne0 : i ≠ 0 := fun h0 ↦ hold (Or.inl h0)
          have htime : icpDownTime L R i (sched v).rk = b * (R * L) + j + 1 := by omega
          rcases Nat.exists_eq_succ_of_ne_zero hne0 with ⟨ip, rfl⟩
          rw [Nat.succ_eq_add_one] at htime hvi hi
          rcases hsched.parent_spec v ip hvi with ⟨p, hpv, hpl, hpc, hppar, hfp_spec | hsp_spec⟩
          · -- FAST parent `p`: zero-collision delivery at fast tick `b * (R * L) + j`!
            rcases hfp_spec with ⟨_, hpfp, hprk, huniq_u, _⟩
            have hp_time : icpDownTime L R ip (sched p).rk = b * (R * L) + j := by
              rw [icpDownTime_eq, hprk]; rw [icpDownTime_eq] at htime; omega
            have hp_val : (fRun j p).val = some m :=
              hdown_j w hw m hm p ip hpl (by omega) (hpc.trans hcid) (Or.inr (le_of_eq hp_time))
            have htx_p : downICPFastSend L R ℓ j (fRun j p) = some ((info p).selfId, m) := by
              unfold downICPFastSend
              rw [(hm_j p).1, (hm_j p).2.1, hsched.cluster_eq p, hpl, hp_val]
              have hle_p : ip ≤ ℓ := by omega
              simp [hle_p, hpfp, hp_time]
            have htx_v : downICPFastSend L R ℓ j (fRun j v) = none := by
              unfold downICPFastSend
              rw [(hm_j v).1, (hm_j v).2.1, hsched.cluster_eq v, hvi]
              cases (fRun j v).val with
              | none => rfl
              | some mv => simp [show icpDownTime L R (ip + 1) (sched v).rk ≠ b * (R * L) + j
                  by omega]
            have hdel : radioDeliver G (fun u ↦ downICPFastSend L R ℓ j (fRun j u)) v =
                some ((info p).selfId, m) := by
              rw [radioDeliver_eq_some_iff]
              refine ⟨htx_v, p, hpv.symm, htx_p, fun u hvu htu ↦ ?_⟩
              unfold downICPFastSend at htu
              rw [(hm_j u).1, (hm_j u).2.1, hsched.cluster_eq u] at htu
              cases hlu : (info u).interiorLvl with
              | none => rw [hlu] at htu; cases htu
              | some iu =>
                cases hvu_val : (fRun j u).val with
                | none => rw [hlu, hvu_val] at htu; cases htu
                | some mu =>
                  rw [hlu, hvu_val] at htu; dsimp only at htu
                  split_ifs at htu with hcu
                  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcu
                    have hadj_lv := (hpart.interior_adj v u (ip + 1) iu hvu hvi hlu).2
                    have ⟨hurk, hui⟩ := downTime_inj_near (hsched.rk_le u) (hsched.rk_le p)
                      ⟨by omega, by omega⟩ (hcu.2.trans hp_time.symm)
                    exact huniq_u u hvu.symm (hui ▸ hlu) hcu.1.2 (hurk.trans hprk)
                  · simp at htu
            by_cases hv_already : (fRun j v).val.isSome = true
            · rcases Option.isSome_iff_exists.mp hv_already with ⟨m', hm'⟩
              have heq_m : m' = m := Option.some.inj
                ((hval_eq_of_sound (fRun j) hsnd_j w hw v m' hcid hm').symm.trans hm)
              exact hmono_s v m (heq_m ▸ hm')
            · have hv_none : (fRun j v).val = none := Option.not_isSome_iff_eq_none.mp
                (by simp [hv_already])
              rw [hfStep v]
              unfold downICPFastRecv
              rw [(hm_j v).1, hsched.cluster_eq v, hvi, hv_none, hdel, hppar]
              simp [hi]
          · -- SLOW parent `p`: `icpDownTime p + R * L ≤ b * (R * L)`, so `v` ALREADY had `some m`
            -- at the start of block `b` by `hslow`!
            rcases hsp_spec with ⟨hfc_f, hrk_lt⟩
            have hrp_le : (sched p).rk ≤ L := hsched.rk_le p
            have hgap_ge : icpDownTime L R ip (sched p).rk + (2 * (R * L) + 5) ≤
                icpDownTime L R (ip + 1) (sched v).rk := by
              rw [icpDownTime_eq, icpDownTime_eq, icpGap_eq]
              have hsub : L - (sched p).rk + 1 ≤ L - (sched v).rk := by omega
              have hmul : (L - (sched p).rk + 1) * (2 * (R * L) + 4) ≤
                  (L - (sched v).rk) * (2 * (R * L) + 4) := Nat.mul_le_mul_right _ hsub
              rw [Nat.add_mul, one_mul] at hmul; omega
            have hp_prev : icpDownTime L R ip (sched p).rk + (R * L) ≤ b * (R * L) := by omega
            have hv0 : (st v).val = some m :=
              hslow w hw m hm v ip hvi hi hcid p hpv hpl hfc_f hrk_lt hp_prev
            exact hmono_s v m (hmono_j v m hv0)
    rcases hfast (R * L) le_rfl with ⟨hm_end, hsnd_end, hmono_end, hdown_end⟩
    -- Now merge `fRun (R * L)` with `heard` (satisfying `DecayOK` on `downICPSlowMsg` of `st`)!
    let out : V → DownICPState T B Msg Carry := fun v ↦ downICPMerge ℓ (fRun (R * L) v) (heard v)
    have hmerge_pres : ∀ v, (out v).sched = sched v ∧ (out v).blockIdx = b + 1 ∧
        (out v).carry = carry v ∧ (∀ m, (fRun (R * L) v).val = some m → (out v).val = some m) :=
      fun v ↦ by
        refine ⟨(hm_end v).1, by simp [out, downICPMerge, (hm_end v).2.1], (hm_end v).2.2,
          fun m hm ↦ ?_⟩
        dsimp only [out, downICPMerge]
        cases hlv : (fRun (R * L) v).sched.cluster.interiorLvl <;> rw [hm]
    refine ⟨fun v ↦ ⟨(hmerge_pres v).1, (hmerge_pres v).2.1, (hmerge_pres v).2.2.1⟩, ?_, ?_, ?_⟩
    · -- `ValSound out`
      intro v m hvm
      dsimp only [out, downICPMerge] at hvm
      cases hv0 : (fRun (R * L) v).val with
      | some m₀ =>
        have heq : m₀ = m := by
          cases hlv : (fRun (R * L) v).sched.cluster.interiorLvl <;>
            (rw [hlv, hv0] at hvm; exact Option.some.inj hvm)
        subst heq; exact hsnd_end v m₀ hv0
      | none =>
        cases hlv : (fRun (R * L) v).sched.cluster.interiorLvl with
        | none => rw [hlv, hv0] at hvm; cases hvm
        | some i =>
          cases hhv : heard v with
          | none => rw [hlv, hv0, hhv] at hvm; cases hvm
          | some cm =>
            rcases cm with ⟨cid, m'⟩
            rw [hlv, hv0, hhv] at hvm; dsimp only at hvm
            split_ifs at hvm with hc
            have hm' : m' = m := Option.some.inj hvm
            subst hm'
            rcases hok.sound hhv with ⟨u, hvu, hu_act⟩
            unfold downICPSlowMsg at hu_act
            rw [(hmeta u).1, hsched.cluster_eq u] at hu_act
            cases hlu : (info u).interiorLvl with
            | none => rw [hlu] at hu_act; cases hu_act
            | some iu =>
              cases hvu_val : (st u).val with
              | none => rw [hlu, hvu_val] at hu_act; cases hu_act
              | some mu =>
                rw [hlu, hvu_val] at hu_act; dsimp only at hu_act
                split_ifs at hu_act with hcu
                have hmu : mu = m' := congrArg Prod.snd (Option.some.inj hu_act)
                subst hmu
                rcases hsnd u mu hvu_val with ⟨w, hw0, hcid_u, hwm⟩
                have hvi : (info v).interiorLvl = some i := by
                  rwa [(hm_end v).1, hsched.cluster_eq v] at hlv
                have hsame := (hpart.interior_adj v u i iu hvu hvi hlu).1
                exact ⟨w, hw0, hsame.trans hcid_u, hwm⟩
    · -- Downward completeness up to `(b + 1) * (R * L)`
      intro w hw m hm v i hvi hi hcid hor
      have hor' : i = 0 ∨ icpDownTime L R i (sched v).rk ≤ b * (R * L) + R * L := by
        rcases hor with h0 | hle
        · exact Or.inl h0
        · right; rw [Nat.add_mul, one_mul] at hle; exact hle
      exact (hmerge_pres v).2.2.2 m (hdown_end w hw m hm v i hvi hi hcid hor')
    · -- Slow-parent readiness for block `b + 1`: `p` held `some m` at start of block `b`,
      -- so `DecayOK` delivers `some m` to `v` during block `b`!
      intro w hw m hm v ip hvi hi hcid p hpv hpl _ _ hple
      have hp_le' : icpDownTime L R ip (sched p).rk ≤ b * (R * L) := by
        rw [Nat.add_mul, one_mul] at hple; omega
      have hpc : (info p).centerId = (info v).centerId :=
        (hpart.interior_adj p v ip (ip + 1) hpv hpl hvi).1
      have hp_val : (st p).val = some m :=
        hdown w hw m hm p ip hpl (by omega) (hpc.trans hcid) (Or.inr hp_le')
      have hp_act : (downICPSlowMsg ℓ (st p)).isSome = true := by
        unfold downICPSlowMsg
        rw [(hmeta p).1, hsched.cluster_eq p, hpl, hp_val]
        simp [show ip ≤ ℓ by omega]
      have hhs := hok.complete ⟨p, hpv.symm, hp_act⟩
      rcases Option.isSome_iff_exists.mp hhs with ⟨⟨cid, m'⟩, hhv⟩
      by_cases hv_already : (fRun (R * L) v).val.isSome = true
      · rcases Option.isSome_iff_exists.mp hv_already with ⟨m₀, hm₀⟩
        have heq : m₀ = m := Option.some.inj
          ((hval_eq_of_sound (fRun (R * L)) hsnd_end w hw v m₀ hcid hm₀).symm.trans hm)
        exact (hmerge_pres v).2.2.2 m (heq ▸ hm₀)
      · have hv_none : (fRun (R * L) v).val = none :=
          Option.not_isSome_iff_eq_none.mp (by simp [hv_already])
        rcases hok.sound hhv with ⟨u, hvu, hu_act⟩
        unfold downICPSlowMsg at hu_act
        rw [(hmeta u).1, hsched.cluster_eq u] at hu_act
        cases hlu : (info u).interiorLvl with
        | none => simp [hlu] at hu_act
        | some iu =>
          cases hu_val : (st u).val with
          | none => simp [hlu, hu_val] at hu_act
          | some mu =>
            rw [hlu, hu_val] at hu_act; dsimp only at hu_act
            split_ifs at hu_act with hcu
            have hcid_eq : cid = (info u).centerId :=
              congrArg Prod.fst (Option.some.inj hu_act).symm
            have hmu_eq : m' = mu := congrArg Prod.snd (Option.some.inj hu_act).symm
            have hsame : (info v).centerId = (info u).centerId :=
              (hpart.interior_adj v u (ip + 1) iu hvu hvi hlu).1
            have hmu_m : mu = m := Option.some.inj
              ((hval_eq_of_sound st hsnd w hw u mu (hsame.symm.trans hcid) hu_val).symm.trans hm)
            dsimp only [out, downICPMerge]
            rw [(hm_end v).1, hsched.cluster_eq v, hvi, hv_none, hhv, hcid_eq, hmu_eq, hmu_m,
              ← hsame]
            simp [hi]
  -- Base case `BlockInv 0 initSt`:
  have hinit : BlockInv 0 initSt := by
    refine ⟨fun _ ↦ ⟨rfl, rfl, rfl⟩, fun v m hvm ↦ ?_, fun w hw m hm v i hvi _ hcid hor ↦ ?_,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hle ↦ by omega⟩
    · simp only [initSt, hsched.cluster_eq v] at hvm
      split_ifs at hvm with h0
      have hv0 : (info v).interiorLvl = some 0 := by simpa using h0
      exact ⟨v, hv0, partition_layer_zero_centerId hconn hpart hv0, hvm⟩
    · have hi0 : i = 0 := by
        rcases hor with h0 | hle
        · exact h0
        · rw [Nat.zero_mul, icpDownTime_eq] at hle; omega
      subst hi0
      have hvw : v = w := by
        have hv_self := partition_layer_zero_centerId hconn hpart hvi
        exact hpart.ids_injective (hv_self.symm.trans hcid)
      subst hvw
      simp [initSt, hsched.cluster_eq v, hvi, hm]
  -- Induction over `b ≤ icpNumBlocks L R ℓ`:
  let kernel := fun y ↦ (downICPBlockProtocol T B L R ℓ Msg Carry).run G y (2 * (R * L))
  have hind : ∀ b,
      ((iterBind kernel b initSt).toOuterMeasure {st | ¬ BlockInv b st}).toReal ≤
        (b : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    intro b
    induction b with
    | zero =>
      have h0 : (PMF.pure initSt).toOuterMeasure {st | ¬ BlockInv 0 st} = 0 := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_eq_zero_iff.mpr fun y ↦ ?_
        by_cases hy : y = initSt
        · subst hy; simp [Set.indicator_of_notMem, hinit]
        · by_cases hm : y ∈ ({st | ¬ BlockInv 0 st} : Set _)
          · simp [Set.indicator_of_mem hm, PMF.pure_apply, hy]
          · simp [Set.indicator_of_notMem hm]
      simp [iterBind_zero, h0]
    | succ b ih =>
      rw [iterBind_succ]
      have hb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        (iterBind kernel b initSt) kernel {st | BlockInv b st} {st' | ¬ BlockInv (b + 1) st'}
        (by positivity : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ (-(c : ℝ)))
        (fun st _ hst ↦ hstep b st hst)
      have hc : ({st | BlockInv b st} : Set _)ᶜ = {st | ¬ BlockInv b st} := rfl
      rw [hc] at hb
      have hcast : ((b + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) =
          (b : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) + (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
        push_cast; ring
      linarith
  let mapOut : (V → DownICPState T B Msg Carry) → V → Option Msg × Carry :=
    fun st v ↦ ((st v).val, (st v).carry)
  let badOut : Set (V → Option Msg × Carry) :=
    {out | ¬ ((∀ v, (out v).2 = carry v) ∧
      (∀ v m, (out v).1 = some m →
        ∃ w, (info w).interiorLvl = some 0 ∧ (info v).centerId = (info w).selfId ∧
          initVal w = some m) ∧
      (∀ w, (info w).interiorLvl = some 0 →
        ∀ v i, (info v).interiorLvl = some i → i ≤ ℓ →
          (info v).centerId = (info w).selfId → (out v).1 = initVal w))}
  have hsub : mapOut ⁻¹' badOut ⊆ {st | ¬ BlockInv (icpNumBlocks L R ℓ) st} := by
    intro st hnot ⟨hmeta, hsnd, hdown, _⟩
    apply hnot
    refine ⟨fun v ↦ (hmeta v).2.2, hsnd, fun w hw v i hvi hi hcid ↦ ?_⟩
    cases hinitw : initVal w with
    | some m =>
      have hlt := icpDownTime_lt_total (L := L) (R := R) (rk := (sched v).rk) hRL hi
      exact hdown w hw m hinitw v i hvi hi hcid (Or.inr (le_of_lt hlt))
    | none =>
      cases hvalv : (st v).val with
      | none => exact hvalv
      | some m' =>
        have := hval_eq_of_sound st hsnd w hw v m' hcid hvalv
        rw [hinitw] at this; cases this
  let μ := iterBind kernel (icpNumBlocks L R ℓ) initSt
  have hmono : (μ.toOuterMeasure (mapOut ⁻¹' badOut)).toReal ≤
      (μ.toOuterMeasure {st | ¬ BlockInv (icpNumBlocks L R ℓ) st}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (MeasureTheory.OuterMeasure.mono μ.toOuterMeasure hsub)
  exact hmono.trans (hind (icpNumBlocks L R ℓ))

/-- Single-node reachability along arbitrary rounds, coins, and received messages satisfying
`Pmsg`. -/
inductive RadioProtocol.LocalReachableWhen {I S R M O : Type*}
    (P : RadioProtocol I S R M O) (Pmsg : M → Prop) (x₀ : I) : S → Prop
  | zero : LocalReachableWhen P Pmsg x₀ (P.init x₀)
  | succ {r s c h} : LocalReachableWhen P Pmsg x₀ s →
      (∀ m, h = some m → Pmsg m) →
      LocalReachableWhen P Pmsg x₀ (P.recv r s c h)

/-- Any state invariant holding on `P.init x₀` and preserved by `P.recv` under received messages
satisfying `Pmsg` holds on every `P.LocalReachableWhen Pmsg x₀ st`. -/
theorem RadioProtocol.localReachableWhen_invariant {I S R M O : Type*}
    {P : RadioProtocol I S R M O} {Pmsg : M → Prop} {x₀ : I}
    (Inv : S → Prop) (h0 : Inv (P.init x₀))
    (hstep : ∀ r s c h, Inv s → (∀ m, h = some m → Pmsg m) →
      Inv (P.recv r s c h)) :
    ∀ {s}, P.LocalReachableWhen Pmsg x₀ s → Inv s := by
  intro s hr
  induction hr with
  | zero => exact h0
  | succ _ hm ih => exact hstep _ _ _ _ ih hm

/-- Wire-message payload extractor for `downwardICPProtocol`. -/
def downWireMsg {B : ℕ} {Msg : Type*} :
    ((Fin B → Bool) × Msg) ⊕ ((Fin B → Bool) × Msg) → Msg
  | Sum.inl p => p.2
  | Sum.inr p => p.2

/-- Local invariant for `downwardICPProtocol`: for any `sc₀`, `m₀`, `car₀`, and any message
predicate `GoodMsg`, every locally reachable state under `GoodMsg` wire messages preserves
`sched = sc₀`, `carry = car₀`, keeps all stored/sent/output messages within `GoodMsg`, and
remains completely silent (`send = none`) whenever `∀ i ≤ ℓ, sc₀.cluster.interiorLvl ≠ some i`. -/
theorem downwardICPProtocol_local_inv {T B L R ℓ : ℕ} {Msg Carry : Type*}
    (GoodMsg : Msg → Prop) (sc₀ : ScheduleNodeInfo T B) (m₀ : Option Msg) (car₀ : Carry)
    (hm₀ : ∀ m, m₀ = some m → GoodMsg m) {st}
    (hr : (downwardICPProtocol T B L R ℓ Msg Carry).LocalReachableWhen
      (fun w ↦ GoodMsg (downWireMsg w)) (sc₀, m₀, car₀) st) :
    (∀ r c w, (downwardICPProtocol T B L R ℓ Msg Carry).send r st c = some w →
      GoodMsg (downWireMsg w)) ∧
    ((∀ i ≤ ℓ, sc₀.cluster.interiorLvl ≠ some i) →
      ∀ r c, (downwardICPProtocol T B L R ℓ Msg Carry).send r st c = none) ∧
    (∀ m, ((downwardICPProtocol T B L R ℓ Msg Carry).output st).1 = some m → GoodMsg m) ∧
    ((downwardICPProtocol T B L R ℓ Msg Carry).output st).2 = car₀ := by
  let DGood (d : DownICPState T B Msg Carry) : Prop :=
    d.sched = sc₀ ∧ (∀ m, d.val = some m → GoodMsg m) ∧ d.carry = car₀
  let DecGood (ds : DecayState ((Fin B → Bool) × Msg)) : Prop :=
    (∀ p, ds.activeMsg = some p → GoodMsg p.2) ∧
    (∀ p, ds.heard = some p → GoodMsg p.2) ∧
    ((∀ i ≤ ℓ, sc₀.cluster.interiorLvl ≠ some i) → ds.activeMsg = none)
  let BGood (p : DownICPState T B Msg Carry × DecayState ((Fin B → Bool) × Msg)) : Prop :=
    DGood p.1 ∧ DecGood p.2
  let SGood : (DownICPState T B Msg Carry × DecayState ((Fin B → Bool) × Msg)) ⊕
      DownICPState T B Msg Carry → Prop
    | Sum.inl p => BGood p
    | Sum.inr d => DGood d
  have hslow_good : ∀ d, DGood d →
      (∀ p, downICPSlowMsg ℓ d = some p → GoodMsg p.2) ∧
      ((∀ i ≤ ℓ, sc₀.cluster.interiorLvl ≠ some i) → downICPSlowMsg ℓ d = none) := by
    intro d ⟨hsc, hval, _⟩
    unfold downICPSlowMsg; rw [hsc]
    refine ⟨fun p hp ↦ ?_, fun hsil ↦ ?_⟩
    · cases hl : sc₀.cluster.interiorLvl with
      | none => rw [hl] at hp; cases hp
      | some i =>
        cases hv : d.val with
        | none => rw [hl, hv] at hp; cases hp
        | some m =>
          rw [hl, hv] at hp; dsimp only at hp
          split_ifs at hp
          have hm : p.2 = m := congrArg Prod.snd (Option.some.inj hp).symm
          exact hm ▸ hval m hv
    · cases hl : sc₀.cluster.interiorLvl with
      | none => rfl
      | some i =>
        cases hv : d.val with
        | none => rfl
        | some m =>
          dsimp only
          have hnot : ¬ i ≤ ℓ := fun hle ↦ hsil i hle hl
          simp [hnot]
  have hfast_send_good : ∀ r d, DGood d →
      (∀ p, downICPFastSend L R ℓ r d = some p → GoodMsg p.2) ∧
      ((∀ i ≤ ℓ, sc₀.cluster.interiorLvl ≠ some i) → downICPFastSend L R ℓ r d = none) := by
    intro r d ⟨hsc, hval, _⟩
    unfold downICPFastSend; rw [hsc]
    refine ⟨fun p hp ↦ ?_, fun hsil ↦ ?_⟩
    · cases hl : sc₀.cluster.interiorLvl with
      | none => rw [hl] at hp; cases hp
      | some i =>
        cases hv : d.val with
        | none => rw [hl, hv] at hp; cases hp
        | some m =>
          rw [hl, hv] at hp; dsimp only at hp
          split_ifs at hp
          have hm : p.2 = m := congrArg Prod.snd (Option.some.inj hp).symm
          exact hm ▸ hval m hv
    · cases hl : sc₀.cluster.interiorLvl with
      | none => rfl
      | some i =>
        cases hv : d.val with
        | none => rfl
        | some m =>
          dsimp only
          have hnot : ¬ i ≤ ℓ := fun hle ↦ hsil i hle hl
          simp [hnot]
  have hfast_recv_good : ∀ r d h₁, DGood d → (∀ p, h₁ = some p → GoodMsg p.2) →
      DGood (downICPFastRecv ℓ r d h₁) := by
    intro r d h₁ ⟨hsc, hval, hcar⟩ hh₁
    unfold downICPFastRecv
    cases hl : d.sched.cluster.interiorLvl with
    | none => exact ⟨hsc, hval, hcar⟩
    | some i =>
      cases hv : d.val with
      | some m₀ => exact ⟨hsc, hval, hcar⟩
      | none =>
        cases h₁ with
        | none => exact ⟨hsc, hval, hcar⟩
        | some pm =>
          dsimp only; split_ifs
          · refine ⟨hsc, fun m hm ↦ ?_, hcar⟩
            exact (Option.some.inj hm) ▸ hh₁ pm rfl
          · exact ⟨hsc, hval, hcar⟩
  have hmerge_good : ∀ p, BGood p → DGood (downICPMerge ℓ p.1 p.2.heard) := by
    intro ⟨d, ds⟩ ⟨⟨hsc, hval, hcar⟩, _, hds_h, _⟩
    unfold downICPMerge
    refine ⟨hsc, fun m hm ↦ ?_, hcar⟩
    dsimp only at hm
    cases hl : d.sched.cluster.interiorLvl with
    | none => rw [hl] at hm; exact hval m hm
    | some i =>
      cases hv : d.val with
      | some m₀ => rw [hl, hv] at hm; exact hval m (hv ▸ hm)
      | none =>
        cases hh : ds.heard with
        | none => rw [hl, hv, hh] at hm; cases hm
        | some cm =>
          rw [hl, hv, hh] at hm; dsimp only at hm
          split_ifs at hm
          exact (Option.some.inj hm) ▸ hds_h cm hh
  have hinit_b : ∀ d, DGood d → BGood (d, (decayProtocol _ L).init (downICPSlowMsg ℓ d)) := by
    intro d hd
    rw [decayProtocol_init]
    exact ⟨hd, (hslow_good d hd).1, (fun _ h ↦ by cases h), (hslow_good d hd).2⟩
  have hbi : ∀ d, DGood d → BGood ((downICPBlockProtocol T B L R ℓ Msg Carry).init d) :=
    fun d hd ↦ by
      rw [downICPBlockProtocol, RadioProtocol.mapOutput_init]
      exact hinit_b d hd
  have hbo : ∀ p, BGood p → DGood ((downICPBlockProtocol T B L R ℓ Msg Carry).output p) :=
    fun p hp ↦ by
      rw [downICPBlockProtocol, RadioProtocol.mapOutput_output]
      dsimp only [prodDetDecay]
      rw [decayProtocol_output]
      exact hmerge_good p hp
  have hblock_recv : ∀ k p c h, BGood p → (∀ w, h = some w → GoodMsg (downWireMsg w)) →
      BGood ((downICPBlockProtocol T B L R ℓ Msg Carry).recv k p c h) := by
    intro k p c h ⟨hd, hds_a, hds_h, hds_s⟩ hm
    rw [downICPBlockProtocol, RadioProtocol.mapOutput_recv]
    dsimp only [prodDetDecay]
    split_ifs with hev
    · cases c with
      | inr _ => exact ⟨hd, hds_a, hds_h, hds_s⟩
      | inl _ =>
        dsimp only
        refine ⟨hfast_recv_good (k / 2) p.1 _ hd fun q hq ↦ ?_, hds_a, hds_h, hds_s⟩
        cases h with
        | none => cases hq
        | some w =>
          cases w with
          | inl q' => exact (Option.some.inj hq) ▸ hm (Sum.inl q') rfl
          | inr _ => cases hq
    · cases c with
      | inl _ => exact ⟨hd, hds_a, hds_h, hds_s⟩
      | inr b =>
        dsimp only
        rw [decayProtocol_recv]
        refine ⟨hd, hds_a, fun q hq ↦ ?_, hds_s⟩
        cases hprev : p.2.heard with
        | some q0 =>
          rw [hprev, Option.some_or] at hq
          exact (Option.some.inj hq) ▸ hds_h q0 hprev
        | none =>
          rw [hprev, Option.none_or] at hq
          cases h with
          | none => cases hq
          | some w =>
            cases w with
            | inl _ => cases hq
            | inr q' => exact (Option.some.inj hq) ▸ hm (Sum.inr q') rfl
  have hblock_send_sound : ∀ k p c w, BGood p →
      (downICPBlockProtocol T B L R ℓ Msg Carry).send k p c = some w →
      GoodMsg (downWireMsg w) := by
    intro k p c w ⟨hd, hds_a, _, _⟩ hw
    rw [downICPBlockProtocol, RadioProtocol.mapOutput_send] at hw
    dsimp only [prodDetDecay] at hw
    split_ifs at hw with hev
    · cases c with
      | inr _ => cases hw
      | inl _ =>
        dsimp only at hw
        cases hf : downICPFastSend L R ℓ (k / 2) p.1 with
        | none => rw [hf] at hw; cases hw
        | some q =>
          rw [hf, Option.map_some] at hw
          rw [← Option.some.inj hw]; exact (hfast_send_good _ p.1 hd).1 q hf
    · cases c with
      | inl _ => cases hw
      | inr b =>
        dsimp only at hw
        rw [decayProtocol_send] at hw
        split_ifs at hw
        · cases ha : p.2.activeMsg with
          | none => rw [ha] at hw; cases hw
          | some q =>
            rw [ha, Option.map_some] at hw
            rw [← Option.some.inj hw]; exact hds_a q ha
        · cases hw
  have hblock_send_sil : ∀ k p c, BGood p → (∀ i ≤ ℓ, sc₀.cluster.interiorLvl ≠ some i) →
      (downICPBlockProtocol T B L R ℓ Msg Carry).send k p c = none := by
    intro k p c ⟨hd, _, _, hds_s⟩ hsil
    rw [downICPBlockProtocol, RadioProtocol.mapOutput_send]
    dsimp only [prodDetDecay]
    split_ifs with hev
    · cases c with
      | inr _ => rfl
      | inl _ => dsimp only; rw [(hfast_send_good _ p.1 hd).2 hsil]; rfl
    · cases c with
      | inl _ => rfl
      | inr b => dsimp only; rw [decayProtocol_send, hds_s hsil]; simp
  have hinv : SGood st := by
    refine RadioProtocol.localReachableWhen_invariant SGood ?_ ?_ hr
    · rw [downwardICPProtocol, RadioProtocol.mapOutput_init, RadioProtocol.comapInput_init,
        radioIterate_init]
      refine ⟨rfl, fun m hm ↦ ?_, rfl⟩
      dsimp only at hm
      split_ifs at hm
      exact hm₀ m hm
    · intro r s c h hs hm
      rw [downwardICPProtocol, RadioProtocol.mapOutput_recv, RadioProtocol.comapInput_recv,
        radioIterate_recv]
      dsimp only [SGood]
      split_ifs
      · cases s with
        | inl p => dsimp only; exact hblock_recv _ _ c h (hbi _ (hbo p hs)) hm
        | inr d => dsimp only; exact hblock_recv _ _ c h (hbi d hs) hm
      · cases s with
        | inl p => dsimp only; exact hblock_recv _ _ c h hs hm
        | inr d => dsimp only; exact hblock_recv _ _ c h (hbi d hs) hm
  refine ⟨fun r c w hw ↦ ?_, fun hsil r c ↦ ?_, fun m hm ↦ ?_, ?_⟩
  · rw [downwardICPProtocol, RadioProtocol.mapOutput_send, RadioProtocol.comapInput_send,
      radioIterate_send] at hw
    split_ifs at hw
    · cases st with
      | inl p => dsimp only at hw; exact hblock_send_sound _ _ c w (hbi _ (hbo p hinv)) hw
      | inr d => dsimp only at hw; exact hblock_send_sound _ _ c w (hbi d hinv) hw
    · cases st with
      | inl p => dsimp only at hw; exact hblock_send_sound _ _ c w hinv hw
      | inr d => dsimp only at hw; exact hblock_send_sound _ _ c w (hbi d hinv) hw
  · rw [downwardICPProtocol, RadioProtocol.mapOutput_send, RadioProtocol.comapInput_send,
      radioIterate_send]
    split_ifs
    · cases st with
      | inl p => dsimp only; exact hblock_send_sil _ _ c (hbi _ (hbo p hinv)) hsil
      | inr d => dsimp only; exact hblock_send_sil _ _ c (hbi d hinv) hsil
    · cases st with
      | inl p => dsimp only; exact hblock_send_sil _ _ c hinv hsil
      | inr d => dsimp only; exact hblock_send_sil _ _ c (hbi d hinv) hsil
  · rw [downwardICPProtocol, RadioProtocol.mapOutput_output, RadioProtocol.comapInput_output,
      radioIterate_output] at hm
    cases st with
    | inl p =>
      dsimp only at hm
      rw [downICPBlockProtocol, RadioProtocol.mapOutput_output] at hm
      dsimp only [prodDetDecay] at hm
      rw [decayProtocol_output] at hm
      exact (hmerge_good p hinv).2.1 m hm
    | inr d => exact hinv.2.1 m hm
  · rw [downwardICPProtocol, RadioProtocol.mapOutput_output, RadioProtocol.comapInput_output,
      radioIterate_output]
    cases st with
    | inl p =>
      dsimp only
      rw [downICPBlockProtocol, RadioProtocol.mapOutput_output]
      dsimp only [prodDetDecay]
      rw [decayProtocol_output]
      exact (hmerge_good p hinv).2.2
    | inr d => exact hinv.2.2

end DownwardAndUpwardICP

end Papers.arxiv_2303_16832
