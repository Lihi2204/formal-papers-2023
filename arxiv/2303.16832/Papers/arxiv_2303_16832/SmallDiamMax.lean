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

public import Papers.arxiv_2303_16832.IntraClusterProp

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Diameter Exact Maximum / Competition Protocol (`O(D log^4 n)` Rounds)

This module implements a self-contained randomized maximum-dissemination protocol
`smallDiamMaxProtocol` in the general-graph ad-hoc radio network model without collision detection,
used as the small-diameter (`D ≤ log^{O(1)} n`) regime of `Compete(S)` in `arXiv:2303.16832`.

Each of `K_piv` iterations runs in `1 + (B + 1) * D * (R * L) = O(D log^3 n)` rounds:
1. Every node independently samples a uniform `B`-bit random key (`uniformBitsPMF B`) and marks
   itself active in the tournament iff `optGt initVal best = true`.
2. For `b = 0, ..., B - 1`, a `D`-sweep `Decay` global OR tests whether any surviving active node
   has bit `b = 1`; surviving nodes with bit `b = 0` drop out if so. Conditioned on key injectivity,
   the unique lexicographically largest active node `u*` survives.
3. A `D`-sweep `Decay` flood disseminates `initVal u*` to all nodes in the connected graph of
   diameter `≤ D`, updating `best := optMax best winMsg`.

By coordinate-permutation symmetry of `PMF.pi (fun _ ↦ uniformBitsPMF B)` and strict-order
asymmetry, each iteration halves the expected number of nodes holding a message strictly greater
than `best`, yielding `O(D log^4 n)` total rounds with high probability for arbitrary
`[LinearOrder Msg]`.
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Set
open scoped ENNReal

section SmallDiamMaxProtocol

/-- Per-node state carried across the `K_piv` pivot-tournament iterations of `smallDiamMaxProtocol`.
-/
@[ext]
structure SmallDiamState (Msg : Type*) where
  /-- Fixed initial input message at this node (`none` if the node is not in `S`). -/
  initVal : Option Msg
  /-- Highest genuine message known by this node so far. -/
  best : Option Msg

/-- Internal per-node state during one pivot-tournament iteration (sampling, bit-elimination, and
winner flood). -/
@[ext]
structure SmallDiamWorkState (B : ℕ) (Msg : Type*) where
  /-- Fixed initial input message at this node. -/
  initVal : Option Msg
  /-- Highest genuine message known before this iteration. -/
  best : Option Msg
  /-- Fresh `B`-bit uniform random tournament key. -/
  key : Fin B → Bool
  /-- Whether this node is still alive in the current lexicographic key tournament. -/
  inTourney : Bool
  /-- Next bit index `0 ≤ bitIdx ≤ B` in the lexicographic bit-elimination loop. -/
  bitIdx : ℕ
  /-- Global OR accumulator for the current bit sweep. -/
  bitFlag : Bool
  /-- Winner message accumulator during the final `D`-sweep flood. -/
  winMsg : Option Msg

/-- Total synchronous radio rounds for one pivot-tournament iteration:
`1 + B * (D * (R * L)) + D * (R * L)`. -/
def smallDiamIterRounds (B D R L : ℕ) : ℕ :=
  (1 + B * (D * (R * L))) + D * (R * L)

/-- Total synchronous radio rounds for `K_piv` iterations of `smallDiamMaxProtocol`. -/
def smallDiamMaxRounds (K_piv B D R L : ℕ) : ℕ :=
  K_piv * smallDiamIterRounds B D R L

theorem smallDiamIterRounds_eq (B D R L : ℕ) :
    smallDiamIterRounds B D R L = (1 + B * (D * (R * L))) + D * (R * L) := by
  rw [smallDiamIterRounds]

theorem smallDiamMaxRounds_eq (K_piv B D R L : ℕ) :
    smallDiamMaxRounds K_piv B D R L = K_piv * smallDiamIterRounds B D R L := by
  rw [smallDiamMaxRounds]

/-- Single `Decay`-based 1-bit OR hop on `SmallDiamWorkState.bitFlag`. -/
noncomputable def bitOrHopProtocol (L B : ℕ) (Msg : Type*) :=
  decayStepProtocol (S := SmallDiamWorkState B Msg) (M := Unit) L
    (fun s ↦ if s.bitFlag then some () else none)
    (fun s h ↦ { s with bitFlag := s.bitFlag || h.isSome })

/-- One bit-elimination round: initialize `bitFlag` from bit `bitIdx` of surviving nodes, flood the
global OR across `D` hops (`D * (R * L)` rounds), then eliminate surviving nodes with bit `0` if
any surviving node had bit `1`, and increment `bitIdx`. -/
noncomputable def bitElimStepProtocol (L R B : ℕ) (Msg : Type*) :=
  let initFn : SmallDiamWorkState B Msg → SmallDiamWorkState B Msg := fun s ↦
    let bit := if h : s.bitIdx < B then s.key ⟨s.bitIdx, h⟩ else false
    { s with bitFlag := s.inTourney && bit }
  let outFn : SmallDiamWorkState B Msg → SmallDiamWorkState B Msg := fun s ↦
    let bit := if h : s.bitIdx < B then s.key ⟨s.bitIdx, h⟩ else false
    { s with
      inTourney := if s.bitFlag && !bit then false else s.inTourney
      bitIdx := s.bitIdx + 1
      bitFlag := false }
  ((radioIterate (bitOrHopProtocol L B Msg) (R * L)).comapInput initFn).mapOutput outFn

/-- Single `Decay`-based maximum-flood hop on `SmallDiamWorkState.winMsg`. -/
noncomputable def winFloodHopProtocol (L B : ℕ) (Msg : Type*) [LinearOrder Msg] :=
  decayStepProtocol (S := SmallDiamWorkState B Msg) (M := Msg) L
    (fun s ↦ s.winMsg)
    (fun s h ↦ { s with winMsg := optMax s.winMsg h })

/-- One full pivot-tournament iteration:
1. Silent local sampling of `B`-bit keys (`1` round).
2. `B` sequential global-OR bit-elimination rounds (`B * D * (R * L)` rounds).
3. `D`-hop flood of surviving winner's `initVal` (`D * (R * L)` rounds), updating `best`. -/
noncomputable def smallDiamIterProtocol (L R D B : ℕ) (Msg : Type*) [LinearOrder Msg] :=
  let sampleStage :=
    localSampleProtocol
      (I := SmallDiamState Msg) (R := Fin B → Bool) (O := SmallDiamWorkState B Msg)
      (fun _ ↦ uniformBitsPMF B)
      (fun s k ↦
        { initVal := s.initVal
          best := s.best
          key := k
          inTourney := optGt s.initVal s.best
          bitIdx := 0
          bitFlag := false
          winMsg := none })
      (fun s ↦
        { initVal := s.initVal
          best := s.best
          key := fun _ ↦ false
          inTourney := false
          bitIdx := 0
          bitFlag := false
          winMsg := none })
  let elimStage := radioIterate (bitElimStepProtocol L R B Msg) (D * (R * L))
  let floodStage :=
    ((radioIterate (winFloodHopProtocol L B Msg) (R * L)).comapInput
      (fun s : SmallDiamWorkState B Msg ↦
        { s with winMsg := if s.inTourney then s.initVal else none })).mapOutput
      (fun s : SmallDiamWorkState B Msg ↦
        ({ initVal := s.initVal, best := optMax s.best s.winMsg } : SmallDiamState Msg))
  (sampleStage.seq 1 elimStage).seq (1 + B * (D * (R * L))) floodStage

/-- Full `smallDiamMaxProtocol`: run `K_piv` independent pivot-tournament iterations starting from
`initVal : V → Option Msg` (with `best := none` initially so all nodes maintain a synchronized
global threshold), returning each node's final `best : Option Msg`. -/
noncomputable def smallDiamMaxProtocol (B D R L : ℕ) (Msg : Type*) [LinearOrder Msg] :=
  ((radioIterate (smallDiamIterProtocol L R D B Msg)
      (smallDiamIterRounds B D R L)).comapInput
    (fun m : Option Msg ↦ ({ initVal := m, best := none } : SmallDiamState Msg))).mapOutput
    (fun s : SmallDiamState Msg ↦ s.best)

/-- Prefix lexicographic-maximality predicate: `v` is active and no active node `u` strictly beats
`v` on any bit index `< m` (in MSB-first lexicographic order on `Fin B → Bool`). -/
def IsLexMaxPrefix {V : Type*} {B : ℕ} (m : ℕ) (active : V → Bool)
    (key : V → Fin B → Bool) (v : V) : Prop :=
  active v = true ∧
  ∀ u, active u = true → ∀ b : Fin B, b.1 < m →
    (∀ j : Fin B, j.1 < b.1 → key u j = key v j) →
    key u b = true → key v b = true

private theorem isLexMaxPrefix_zero {V : Type*} {B : ℕ} (active : V → Bool)
    (key : V → Fin B → Bool) (v : V) :
    IsLexMaxPrefix 0 active key v ↔ active v = true := by
  simp [IsLexMaxPrefix]

private theorem isLexMaxPrefix_agree {V : Type*} {B : ℕ} {m : ℕ} {active : V → Bool}
    {key : V → Fin B → Bool} {u v : V}
    (hu : IsLexMaxPrefix m active key u) (hv : IsLexMaxPrefix m active key v) :
    ∀ b : Fin B, b.1 < m → key u b = key v b := by
  intro b hb
  induction hk : b.1 using Nat.strong_induction_on generalizing b with
  | _ k ih =>
    have hpre : ∀ j : Fin B, j.1 < b.1 → key u j = key v j := fun j hj ↦
      ih j.1 (hk ▸ hj) j (by omega) rfl
    have hpre_symm : ∀ j : Fin B, j.1 < b.1 → key v j = key u j := fun j hj ↦ (hpre j hj).symm
    cases hku : key u b with
    | true =>
      have hkv := hv.2 u hu.1 b hb hpre hku
      exact hkv.symm
    | false =>
      cases hkv : key v b with
      | false => rfl
      | true =>
        have hku' := hu.2 v hv.1 b hb hpre_symm hkv
        rw [hku] at hku'; cases hku'

private theorem isLexMaxPrefix_succ_iff {V : Type*} {B : ℕ} {m : ℕ} (hm : m < B)
    {active : V → Bool} {key : V → Fin B → Bool} (v : V) :
    IsLexMaxPrefix (m + 1) active key v ↔
      IsLexMaxPrefix m active key v ∧
        ((∃ u, IsLexMaxPrefix m active key u ∧ key u ⟨m, hm⟩ = true) →
          key v ⟨m, hm⟩ = true) := by
  constructor
  · intro hv
    have hvm : IsLexMaxPrefix m active key v :=
      ⟨hv.1, fun u hu b hb ↦ hv.2 u hu b (by omega)⟩
    refine ⟨hvm, ?_⟩
    rintro ⟨u, hu, hku⟩
    exact hv.2 u hu.1 ⟨m, hm⟩ (Nat.lt_succ_self m) (isLexMaxPrefix_agree hu hvm) hku
  · rintro ⟨hvm, hstep⟩
    refine ⟨hvm.1, fun u hu b hb hpre hku ↦ ?_⟩
    by_cases hlt : b.1 < m
    · exact hvm.2 u hu b hlt hpre hku
    · have hbm : b = ⟨m, hm⟩ := Fin.ext (show b.1 = m by omega)
      subst hbm
      have hum : IsLexMaxPrefix m active key u := by
        refine ⟨hu, fun w hw c hc hprew hkw ↦ ?_⟩
        have hvc : key v c = true := by
          refine hvm.2 w hw c hc (fun j hj ↦ ?_) hkw
          exact (hprew j hj).trans (hpre j (by omega))
        exact (hpre c hc).trans hvc
      exact hstep ⟨u, hum, hku⟩

private theorem isLexMaxPrefix_nonempty {V : Type*} {B : ℕ}
    {active : V → Bool} {key : V → Fin B → Bool}
    (hne : ∃ v, active v = true) :
    ∀ m ≤ B, ∃ v, IsLexMaxPrefix m active key v := by
  intro m hm
  induction m with
  | zero =>
    rcases hne with ⟨v, hv⟩
    exact ⟨v, (isLexMaxPrefix_zero active key v).mpr hv⟩
  | succ m ih =>
    rcases ih (by omega) with ⟨v₀, hv₀⟩
    by_cases hex : ∃ u, IsLexMaxPrefix m active key u ∧ key u ⟨m, hm⟩ = true
    · rcases hex with ⟨u, hu, hku⟩
      exact ⟨u, (isLexMaxPrefix_succ_iff hm u).mpr ⟨hu, fun _ ↦ hku⟩⟩
    · exact ⟨v₀, (isLexMaxPrefix_succ_iff hm v₀).mpr ⟨hv₀, fun h ↦ absurd h hex⟩⟩

private theorem isLexMaxPrefix_unique_of_inj {V : Type*} {B : ℕ}
    {active : V → Bool} {key : V → Fin B → Bool} (hinj : Function.Injective key)
    {u v : V} (hu : IsLexMaxPrefix B active key u) (hv : IsLexMaxPrefix B active key v) :
    u = v :=
  hinj (funext fun b ↦ isLexMaxPrefix_agree hu hv b b.2)

private theorem pi_uniformBits_perm_eq {V : Type*} [Fintype V] (B : ℕ) (e : V ≃ V)
    (E : Set (V → Fin B → Bool)) :
    ((Cslib.Probability.PMF.pi fun _ : V ↦ uniformBitsPMF B).toOuterMeasure
        ((fun key v ↦ key (e v)) ⁻¹' E)).toReal =
      ((Cslib.Probability.PMF.pi fun _ : V ↦ uniformBitsPMF B).toOuterMeasure E).toReal := by
  classical
  let P : PMF (V → Fin B → Bool) := Cslib.Probability.PMF.pi fun _ : V ↦ uniformBitsPMF B
  let φ : (V → Fin B → Bool) ≃ (V → Fin B → Bool) :=
    { toFun := fun key v ↦ key (e v)
      invFun := fun key v ↦ key (e.symm v)
      left_inv := fun key ↦ funext fun v ↦ by simp
      right_inv := fun key ↦ funext fun v ↦ by simp }
  have hPφ : ∀ key, P (φ key) = P key := fun key ↦ by
    simp only [P, Cslib.Probability.PMF.pi_apply]
    exact Fintype.prod_equiv e (fun v ↦ uniformBitsPMF B (key (e v)))
      (fun v ↦ uniformBitsPMF B (key v)) (fun _ ↦ rfl)
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
    Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  exact Fintype.sum_equiv φ _ _ fun key ↦ by
    change (P key).toReal * (if φ key ∈ E then (1 : ℝ) else 0) =
      (P (φ key)).toReal * (if φ key ∈ E then (1 : ℝ) else 0)
    rw [hPφ key]

private theorem sum_strict_rem_le_half_sq {V Msg : Type*} [LinearOrder Msg]
    (A : Finset V) (f : V → Option Msg) :
    (∑ u ∈ A, ((A.filter fun w ↦ optGt (f w) (f u) = true).card : ℝ)) ≤
      (A.card : ℝ) * (A.card : ℝ) / 2 := by
  classical
  have hdouble :
      2 * (∑ u ∈ A, ((A.filter fun w ↦ optGt (f w) (f u) = true).card : ℝ)) ≤
        (A.card : ℝ) * (A.card : ℝ) := by
    have hcard : ∀ u ∈ A, ((A.filter fun w ↦ optGt (f w) (f u) = true).card : ℝ) =
        ∑ w ∈ A, if optGt (f w) (f u) = true then (1 : ℝ) else 0 := fun u _ ↦ by
      simp [Finset.sum_boole]
    calc 2 * (∑ u ∈ A, ((A.filter fun w ↦ optGt (f w) (f u) = true).card : ℝ))
        = (∑ u ∈ A, ∑ w ∈ A, if optGt (f w) (f u) = true then (1 : ℝ) else 0) +
          (∑ u ∈ A, ∑ w ∈ A, if optGt (f w) (f u) = true then (1 : ℝ) else 0) := by
            rw [two_mul]; congr 1 <;> exact Finset.sum_congr rfl hcard
      _ = (∑ u ∈ A, ∑ w ∈ A, if optGt (f w) (f u) = true then (1 : ℝ) else 0) +
          (∑ u ∈ A, ∑ w ∈ A, if optGt (f u) (f w) = true then (1 : ℝ) else 0) := by
            congr 1; exact Finset.sum_comm
      _ = ∑ u ∈ A, ∑ w ∈ A,
            ((if optGt (f w) (f u) = true then (1 : ℝ) else 0) +
             (if optGt (f u) (f w) = true then (1 : ℝ) else 0)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ (Finset.sum_add_distrib).symm
      _ ≤ ∑ _u ∈ A, ∑ _w ∈ A, (1 : ℝ) := by
            refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
            by_cases h1 : optGt (f w) (f u) = true
            · have h2 : optGt (f u) (f w) ≠ true := by
                intro h2
                cases hfu : f u with
                | none => rw [hfu, optGt_none_left] at h2; cases h2
                | some mu =>
                  cases hfw : f w with
                  | none => rw [hfw, optGt_none_left] at h1; cases h1
                  | some mw =>
                    rw [hfu, hfw, optGt_some_some, decide_eq_true_eq] at h1 h2
                    exact lt_asymm h1 h2
              simp [h1, h2]
            · split_ifs <;> linarith
      _ = (A.card : ℝ) * (A.card : ℝ) := by simp [nsmul_eq_mul]
  linarith

/-- One bit-elimination step advances `bitIdx` by 1 and updates `inTourney` according to
`isLexMaxPrefix_succ_iff`, with failure probability at most `D * n^(-c)`. -/
private theorem bitElimStep_correct_whp {V Msg : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {D L R B c : ℕ} (hdiam : ∀ u v : V, G.dist u v ≤ D)
    (hL : 1 ≤ L) (hRpos : 0 < R) (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R : ℝ))
    (st : V → SmallDiamWorkState B Msg) {m : ℕ} (hm : m < B)
    (active : V → Bool) (key : V → Fin B → Bool)
    (hmeta : ∀ v, (st v).key = key v ∧ (st v).bitIdx = m ∧
      ((st v).inTourney = true ↔ IsLexMaxPrefix m active key v)) :
    (((bitElimStepProtocol L R B Msg).run G st (D * (R * L))).toOuterMeasure
      {out | ¬ (∀ v, (out v).initVal = (st v).initVal ∧ (out v).best = (st v).best ∧
        (out v).key = key v ∧ (out v).bitIdx = m + 1 ∧
        ((out v).inTourney = true ↔ IsLexMaxPrefix (m + 1) active key v))}).toReal ≤
      (D : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
  classical
  let initFn : SmallDiamWorkState B Msg → SmallDiamWorkState B Msg := fun s ↦
    let bit := if h : s.bitIdx < B then s.key ⟨s.bitIdx, h⟩ else false
    { s with bitFlag := s.inTourney && bit }
  let outFn : SmallDiamWorkState B Msg → SmallDiamWorkState B Msg := fun s ↦
    let bit := if h : s.bitIdx < B then s.key ⟨s.bitIdx, h⟩ else false
    { s with
      inTourney := if s.bitFlag && !bit then false else s.inTourney
      bitIdx := s.bitIdx + 1
      bitFlag := false }
  let st0 : V → SmallDiamWorkState B Msg := fun v ↦ initFn (st v)
  let hasOne (u : V) : Prop := IsLexMaxPrefix m active key u ∧ key u ⟨m, hm⟩ = true
  let HopInv (d : ℕ) (s : V → SmallDiamWorkState B Msg) : Prop :=
    (∀ v, (s v).initVal = (st v).initVal ∧ (s v).best = (st v).best ∧
      (s v).key = key v ∧ (s v).inTourney = (st v).inTourney ∧ (s v).bitIdx = m) ∧
    (∀ v, (s v).bitFlag = true → ∃ u, hasOne u) ∧
    (∀ v, (∃ u, hasOne u ∧ G.dist u v ≤ d) → (s v).bitFlag = true)
  have hst0_flag : ∀ v, (st0 v).bitFlag = true ↔ hasOne v := fun v ↦ by
    simp only [st0, initFn, (hmeta v).2.1, hm, ↓reduceDIte, (hmeta v).1, Bool.and_eq_true,
      (hmeta v).2.2, hasOne]
  have hinv0 : HopInv 0 st0 := by
    refine ⟨fun v ↦ ⟨rfl, rfl, (hmeta v).1, rfl, (hmeta v).2.1⟩,
      fun v hv ↦ ⟨v, (hst0_flag v).mp hv⟩, ?_⟩
    rintro v ⟨u, hu, hd0⟩
    have huv : u = v :=
      (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp
        (Nat.eq_zero_of_le_zero hd0)).resolve_right (not_not.mpr (hconn u v))
    subst huv
    exact (hst0_flag u).mpr hu
  let kern : (V → SmallDiamWorkState B Msg) → PMF (V → SmallDiamWorkState B Msg) :=
    fun s ↦ (bitOrHopProtocol L B Msg).run G s (R * L)
  have hstep : ∀ d s, HopInv d s →
      ((kern s).toOuterMeasure {s' | ¬ HopInv (d + 1) s'}).toReal ≤
        (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    intro d s ⟨hm_s, hsnd_s, hreach_s⟩
    refine decayStepProtocol_failure_le G hn c L R hL hcard hR _ _ s (HopInv (d + 1))
      fun heard hok ↦ ?_
    refine ⟨fun v ↦ hm_s v, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · simp only [Bool.or_eq_true] at hv
      rcases hv with hfv | hhv
      · exact hsnd_s v hfv
      · rcases Option.isSome_iff_exists.mp hhv with ⟨_, hhs⟩
        rcases hok.sound hhs with ⟨u, _, hu_act⟩
        split_ifs at hu_act with hfu
        exact hsnd_s u hfu
    · rcases hv with ⟨u, hu, hduv⟩
      by_cases hle : G.dist u v ≤ d
      · simp [hreach_s v ⟨u, hu, hle⟩]
      · have hdist : G.dist v u = d + 1 := by rw [SimpleGraph.dist_comm]; omega
        rcases exists_adj_dist_pred hconn hdist with ⟨z, hvz, hzu⟩
        have hduz_le : G.dist u z ≤ d := by rw [SimpleGraph.dist_comm]; omega
        have hfz : (s z).bitFlag = true := hreach_s z ⟨u, hu, hduz_le⟩
        have hhv : (heard v).isSome = true :=
          hok.complete ⟨z, hvz, by simp [hfz]⟩
        simp [hhv]
  have hind : ∀ d, ((iterBind kern d st0).toOuterMeasure {s | ¬ HopInv d s}).toReal ≤
      (d : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    intro d
    induction d with
    | zero =>
      have h0 : (PMF.pure st0).toOuterMeasure {s | ¬ HopInv 0 s} = 0 := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_eq_zero_iff.mpr fun s ↦ ?_
        by_cases hs : s = st0
        · subst hs; simp [Set.indicator_of_notMem, hinv0]
        · by_cases hm' : s ∈ ({s | ¬ HopInv 0 s} : Set _)
          · simp [Set.indicator_of_mem hm', PMF.pure_apply, hs]
          · simp [Set.indicator_of_notMem hm']
      simp [iterBind_zero, h0]
    | succ d ih =>
      rw [iterBind_succ]
      have hb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        (iterBind kern d st0) kern {s | HopInv d s} {s' | ¬ HopInv (d + 1) s'}
        (by positivity : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ (-(c : ℝ)))
        (fun s _ hs ↦ hstep d s hs)
      have hc : ({s | HopInv d s} : Set _)ᶜ = {s | ¬ HopInv d s} := rfl
      rw [hc] at hb
      have hcast : ((d + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) =
          (d : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) + (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
        push_cast; ring
      linarith
  have hRL : 0 < R * L := Nat.mul_pos hRpos (by omega)
  have hrun : (bitElimStepProtocol L R B Msg).run G st (D * (R * L)) =
      (iterBind kern D st0).map (fun s v ↦ outFn (s v)) := by
    rw [bitElimStepProtocol, RadioProtocol.mapOutput_run, RadioProtocol.comapInput_run,
      radioIterate_run_eq_iterBind _ _ hRL]
    rfl
  rw [hrun, PMF.toOuterMeasure_map_apply]
  let mapOut : (V → SmallDiamWorkState B Msg) → V → SmallDiamWorkState B Msg :=
    fun s v ↦ outFn (s v)
  let badOut : Set (V → SmallDiamWorkState B Msg) :=
    {out | ¬ (∀ v, (out v).initVal = (st v).initVal ∧ (out v).best = (st v).best ∧
      (out v).key = key v ∧ (out v).bitIdx = m + 1 ∧
      ((out v).inTourney = true ↔ IsLexMaxPrefix (m + 1) active key v))}
  have hsub : mapOut ⁻¹' badOut ⊆ {s | ¬ HopInv D s} := by
    intro s hnot ⟨hm_s, hsnd_s, hreach_s⟩
    apply hnot
    intro v
    rcases hm_s v with ⟨hi_v, hb_v, hk_v, ht_v, hbi_v⟩
    refine ⟨hi_v, hb_v, hk_v, by simp [mapOut, outFn, hbi_v], ?_⟩
    rw [isLexMaxPrefix_succ_iff hm v]
    have hflag_iff : (s v).bitFlag = true ↔ ∃ u, hasOne u :=
      ⟨hsnd_s v, fun ⟨u, hu⟩ ↦ hreach_s v ⟨u, hu, hdiam u v⟩⟩
    dsimp only [mapOut, outFn]
    rw [hbi_v, dite_eq_left hm, hk_v, ht_v]
    by_cases hfb : (s v).bitFlag = true
    · have hex : ∃ u, hasOne u := hflag_iff.mp hfb
      cases hkv : key v ⟨m, hm⟩ with
      | true =>
        simp [hfb, (hmeta v).2.2]
      | false =>
        simp only [hfb, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.false_eq_true,
          false_iff, not_and]
        intro _ hreq
        have hfalse := hreq hex; cases hfalse
    · have hno : ¬ ∃ u, hasOne u := fun h ↦ hfb (hflag_iff.mpr h)
      have hff : (s v).bitFlag = false := Bool.eq_false_iff.mpr hfb
      simp only [hff, Bool.false_and, Bool.false_eq_true, ↓reduceIte, (hmeta v).2.2]
      exact ⟨fun h ↦ ⟨h, fun hex ↦ absurd hex hno⟩, fun h ↦ h.1⟩
  have hmono : ((iterBind kern D st0).toOuterMeasure (mapOut ⁻¹' badOut)).toReal ≤
      ((iterBind kern D st0).toOuterMeasure {s | ¬ HopInv D s}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.OuterMeasure.mono _ hsub)
  exact hmono.trans (hind D)

/-- Deterministic soundness and monotonicity of `smallDiamIterProtocol` on its ENTIRE support
(`δ = 0`): every output message comes from some node's `initVal`, `initVal` is preserved, and
`best` only increases (`optLe`). -/
private theorem smallDiamIter_support_sound {V Msg : Type*} [Fintype V] [LinearOrder Msg]
    (G : SimpleGraph V) (L R D B : ℕ) (hRL : 0 < R * L) (hDpos : 0 < D)
    (initVal : V → Option Msg) (st : V → SmallDiamState Msg)
    (hinit : ∀ v, (st v).initVal = initVal v)
    (hsnd : ∀ v m, (st v).best = some m → ∃ u, initVal u = some m)
    {out : V → SmallDiamState Msg}
    (hout : out ∈ ((smallDiamIterProtocol L R D B Msg).run G st
      (smallDiamIterRounds B D R L)).support) :
    (∀ v, (out v).initVal = initVal v) ∧
    (∀ v, optLe (st v).best (out v).best) ∧
    (∀ v m, (out v).best = some m → ∃ u, initVal u = some m) := by
  have hDRL : 0 < D * (R * L) := Nat.mul_pos hDpos hRL
  rw [smallDiamIterProtocol, smallDiamIterRounds_eq, RadioProtocol.seq_run,
    PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨s2, hs2, hout⟩
  rw [RadioProtocol.seq_run, PMF.mem_support_bind_iff] at hs2
  rcases hs2 with ⟨s1, hs1, hs2⟩
  rw [localSampleProtocol_run, PMF.mem_support_map_iff] at hs1
  rcases hs1 with ⟨k, _, rfl⟩
  -- `elimStage` preserves `initVal` and `best` on support:
  have helim_pres : ∀ b s,
      (∀ v, (s v).initVal = initVal v ∧ (s v).best = (st v).best) →
      ∀ s' ∈ ((radioIterate (bitElimStepProtocol L R B Msg) (D * (R * L))).run G s
        (b * (D * (R * L)))).support,
        ∀ v, (s' v).initVal = initVal v ∧ (s' v).best = (st v).best := by
    intro b
    induction b with
    | zero =>
      intro s hs s' hs'
      rw [radioIterate_run_eq_iterBind _ _ hDRL, iterBind_zero, PMF.mem_support_pure_iff] at hs'
      subst hs'; exact hs
    | succ b ih =>
      intro s hs s' hs'
      rw [radioIterate_run_eq_iterBind _ _ hDRL, iterBind_succ, PMF.mem_support_bind_iff] at hs'
      rcases hs' with ⟨sm, hsm, hs'⟩
      rw [← radioIterate_run_eq_iterBind _ _ hDRL] at hsm
      have hm := ih s hs sm hsm
      rw [bitElimStepProtocol, RadioProtocol.mapOutput_run, RadioProtocol.comapInput_run,
        PMF.mem_support_map_iff] at hs'
      rcases hs' with ⟨sf, hsf, rfl⟩
      have hhop : ∀ d u,
          (∀ v, (u v).initVal = initVal v ∧ (u v).best = (st v).best) →
          ∀ u' ∈ ((radioIterate (bitOrHopProtocol L B Msg) (R * L)).run G u
            (d * (R * L))).support,
            ∀ v, (u' v).initVal = initVal v ∧ (u' v).best = (st v).best := by
        intro d
        induction d with
        | zero =>
          intro u hu u' hu'
          rw [radioIterate_run_eq_iterBind _ _ hRL, iterBind_zero, PMF.mem_support_pure_iff] at hu'
          subst hu'; exact hu
        | succ d ihd =>
          intro u hu u' hu'
          rw [radioIterate_run_eq_iterBind _ _ hRL, iterBind_succ, PMF.mem_support_bind_iff] at hu'
          rcases hu' with ⟨um, hum, hu'⟩
          rw [← radioIterate_run_eq_iterBind _ _ hRL] at hum
          have hum' := ihd u hu um hum
          rw [bitOrHopProtocol, decayStepProtocol_run, PMF.mem_support_map_iff] at hu'
          rcases hu' with ⟨_, _, rfl⟩
          exact hum'
      exact hhop D
        ((fun s : SmallDiamWorkState B Msg ↦
          let bit := if h : s.bitIdx < B then s.key ⟨s.bitIdx, h⟩ else false
          { s with bitFlag := s.inTourney && bit }) ∘ sm)
        (fun v ↦ hm v) sf hsf
  have hs2_pres : ∀ v, (s2 v).initVal = initVal v ∧ (s2 v).best = (st v).best :=
    helim_pres B _ (fun v ↦ ⟨hinit v, rfl⟩) s2 hs2
  -- `floodStage` preserves `initVal`, `best`, and soundness of `winMsg`:
  rw [RadioProtocol.mapOutput_run, RadioProtocol.comapInput_run, PMF.mem_support_map_iff] at hout
  rcases hout with ⟨sf, hsf, rfl⟩
  have hflood : ∀ d u,
      (∀ v, (u v).initVal = initVal v ∧ (u v).best = (st v).best ∧
        ∀ m, (u v).winMsg = some m → ∃ z, initVal z = some m) →
      ∀ u' ∈ ((radioIterate (winFloodHopProtocol L B Msg) (R * L)).run G u
        (d * (R * L))).support,
        ∀ v, (u' v).initVal = initVal v ∧ (u' v).best = (st v).best ∧
          ∀ m, (u' v).winMsg = some m → ∃ z, initVal z = some m := by
    intro d
    induction d with
    | zero =>
      intro u hu u' hu'
      rw [radioIterate_run_eq_iterBind _ _ hRL, iterBind_zero, PMF.mem_support_pure_iff] at hu'
      subst hu'; exact hu
    | succ d ihd =>
      intro u hu u' hu'
      rw [radioIterate_run_eq_iterBind _ _ hRL, iterBind_succ, PMF.mem_support_bind_iff] at hu'
      rcases hu' with ⟨um, hum, hu'⟩
      rw [← radioIterate_run_eq_iterBind _ _ hRL] at hum
      have hum' := ihd u hu um hum
      rw [winFloodHopProtocol, decayStepProtocol_run, PMF.mem_support_map_iff] at hu'
      rcases hu' with ⟨heard, hheard, rfl⟩
      intro v
      refine ⟨(hum' v).1, (hum' v).2.1, fun m hm ↦ ?_⟩
      rcases optMax_some_mem hm with h1 | h2
      · exact (hum' v).2.2 m h1
      · rcases decayProtocol_run_heard_mem_neighbors G L _ (R * L) hheard h2 with ⟨z, _, hz⟩
        exact (hum' z).2.2 m hz
  have hsf_ok := hflood D
    ((fun s : SmallDiamWorkState B Msg ↦
      { s with winMsg := if s.inTourney then s.initVal else none }) ∘ s2)
    (fun v ↦ ⟨(hs2_pres v).1, (hs2_pres v).2, fun m hm ↦ by
      dsimp only [Function.comp_def] at hm
      split_ifs at hm
      exact ⟨v, (hs2_pres v).1 ▸ hm⟩⟩) sf hsf
  refine ⟨fun v ↦ (hsf_ok v).1, fun v ↦ ?_, fun v m hm ↦ ?_⟩
  · dsimp only; rw [(hsf_ok v).2.1]; exact optLe_optMax_left _ _
  · dsimp only at hm
    rcases optMax_some_mem hm with h1 | h2
    · rw [(hsf_ok v).2.1] at h1; exact hsnd v m h1
    · exact (hsf_ok v).2.2 m h2

/-- One full pivot-tournament iteration, conditioned on a fixed injective key `key`:
delivers the unique lexicographically largest active node's message (if any active node exists)
to all nodes in `V`, preserving global synchronization of `best`, with failure probability at most
`(B + 1) * D * n^(-c)`. -/
private theorem smallDiamIter_given_key_whp {V Msg : Type*} [Fintype V] [LinearOrder Msg]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {B D L R c : ℕ} (hdiam : ∀ u v : V, G.dist u v ≤ D)
    (hL : 1 ≤ L) (hRpos : 0 < R) (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R : ℝ))
    (initVal : V → Option Msg) (st : V → SmallDiamState Msg)
    (hinit : ∀ v, (st v).initVal = initVal v)
    (hsnd : ∀ v m, (st v).best = some m → ∃ u, initVal u = some m)
    (hsync : ∀ u v, (st u).best = (st v).best)
    (key : V → Fin B → Bool) (hinj : Function.Injective key) :
    let active : V → Bool := fun v ↦ optGt (initVal v) (st v).best
    let s1 : V → SmallDiamWorkState B Msg := fun v ↦
      { initVal := (st v).initVal
        best := (st v).best
        key := key v
        inTourney := optGt (st v).initVal (st v).best
        bitIdx := 0
        bitFlag := false
        winMsg := none }
    let elimStage := radioIterate (bitElimStepProtocol L R B Msg) (D * (R * L))
    let floodStage :=
      ((radioIterate (winFloodHopProtocol L B Msg) (R * L)).comapInput
        (fun s : SmallDiamWorkState B Msg ↦
          { s with winMsg := if s.inTourney then s.initVal else none })).mapOutput
        (fun s : SmallDiamWorkState B Msg ↦
          ({ initVal := s.initVal, best := optMax s.best s.winMsg } : SmallDiamState Msg))
    let good (out : V → SmallDiamState Msg) : Prop :=
      (∀ v, (out v).initVal = initVal v) ∧
      (∀ v m, (out v).best = some m → ∃ u, initVal u = some m) ∧
      (∀ u v, (out u).best = (out v).best) ∧
      (∀ u, IsLexMaxPrefix B active key u → ∀ v, (out v).best = initVal u)
    (((elimStage.run G s1 (B * (D * (R * L)))).bind
        fun s2 ↦ floodStage.run G s2 (D * (R * L))).toOuterMeasure
      {out | ¬ good out}).toReal ≤
      ((B : ℝ) + 1) * (D : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
  classical
  intro active s1 elimStage floodStage good
  have hRL : 0 < R * L := Nat.mul_pos hRpos (by omega)
  have hDpos : 0 < D := by
    have hpair : ∃ u v : V, u ≠ v := Fintype.exists_pair_of_one_lt_card (by omega)
    rcases hpair with ⟨u, v, huv⟩
    have hpos : 0 < G.dist u v := by
      by_contra h0
      have hd0 : G.dist u v = 0 := by omega
      exact huv ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
        (not_not.mpr (hconn u v)))
    exact lt_of_lt_of_le hpos (hdiam u v)
  have hDRL : 0 < D * (R * L) := Nat.mul_pos hDpos hRL
  -- Stage A: `B` bit-elimination steps yield `ElimInv B` with failure `≤ B * D * n^(-c)`.
  let ElimInv (m : ℕ) (s : V → SmallDiamWorkState B Msg) : Prop :=
    ∀ v, (s v).initVal = initVal v ∧ (s v).best = (st v).best ∧
      (s v).key = key v ∧ (s v).bitIdx = m ∧
      ((s v).inTourney = true ↔ IsLexMaxPrefix m active key v)
  have helim0 : ElimInv 0 s1 := fun v ↦ by
    refine ⟨hinit v, rfl, rfl, rfl, ?_⟩
    rw [isLexMaxPrefix_zero]
    simp [s1, active, hinit v]
  let ekern : (V → SmallDiamWorkState B Msg) → PMF (V → SmallDiamWorkState B Msg) :=
    fun s ↦ (bitElimStepProtocol L R B Msg).run G s (D * (R * L))
  have helim_ind : ∀ m ≤ B,
      ((iterBind ekern m s1).toOuterMeasure {s | ¬ ElimInv m s}).toReal ≤
        (m : ℝ) * (D : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : (PMF.pure s1).toOuterMeasure {s | ¬ ElimInv 0 s} = 0 := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_eq_zero_iff.mpr fun s ↦ ?_
        by_cases hs : s = s1
        · subst hs; simp [Set.indicator_of_notMem, helim0]
        · by_cases hm' : s ∈ ({s | ¬ ElimInv 0 s} : Set _)
          · simp [Set.indicator_of_mem hm', PMF.pure_apply, hs]
          · simp [Set.indicator_of_notMem hm']
      simp [iterBind_zero, h0]
    | succ m ih =>
      intro hm
      rw [iterBind_succ]
      have hb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        (iterBind ekern m s1) ekern {s | ElimInv m s} {s' | ¬ ElimInv (m + 1) s'}
        (by positivity : (0 : ℝ) ≤ (D : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)))
        (fun s _ hs ↦ by
          have hstep := bitElimStep_correct_whp hconn hn hdiam hL hRpos hcard hR s (by omega)
            active key (fun v ↦ ⟨(hs v).2.2.1, (hs v).2.2.2.1, (hs v).2.2.2.2⟩)
          have hsub : {out | ¬ ElimInv (m + 1) out} ⊆
              {out | ¬ (∀ v, (out v).initVal = (s v).initVal ∧ (out v).best = (s v).best ∧
                (out v).key = key v ∧ (out v).bitIdx = m + 1 ∧
                ((out v).inTourney = true ↔ IsLexMaxPrefix (m + 1) active key v))} := by
            intro out hnot hok
            apply hnot; intro v
            exact ⟨(hok v).1.trans (hs v).1, (hok v).2.1.trans (hs v).2.1, (hok v).2.2⟩
          exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.OuterMeasure.mono _ hsub)).trans hstep)
      have hc : ({s | ElimInv m s} : Set _)ᶜ = {s | ¬ ElimInv m s} := rfl
      rw [hc] at hb
      have hih := ih (by omega)
      have hcast : ((m + 1 : ℕ) : ℝ) * (D : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) =
          (m : ℝ) * (D : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) +
            (D : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
        push_cast; ring
      linarith
  -- Stage B: given `s2` with `ElimInv B s2`, `floodStage` satisfies `good` with failure `≤
  -- D*n^(-c)`.
  have hflood : ∀ s2, ElimInv B s2 →
      ((floodStage.run G s2 (D * (R * L))).toOuterMeasure {out | ¬ good out}).toReal ≤
        (D : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    intro s2 hs2
    let f0 : V → SmallDiamWorkState B Msg := fun v ↦
      { s2 v with winMsg := if (s2 v).inTourney then (s2 v).initVal else none }
    let fkern : (V → SmallDiamWorkState B Msg) → PMF (V → SmallDiamWorkState B Msg) :=
      fun s ↦ (winFloodHopProtocol L B Msg).run G s (R * L)
    by_cases hne : ∃ u, active u = true
    · -- Nonempty active set: unique winner `u*` with `IsLexMaxPrefix B active key u*`!
      rcases isLexMaxPrefix_nonempty hne B le_rfl with ⟨uStar, huStar⟩
      have huStar_uniq : ∀ u, IsLexMaxPrefix B active key u → u = uStar := fun u hu ↦
        isLexMaxPrefix_unique_of_inj hinj hu huStar
      have huStar_gt : optGt (initVal uStar) (st uStar).best = true := huStar.1
      have huStar_some : ∃ mStar, initVal uStar = some mStar := by
        cases hiu : initVal uStar with
        | none => rw [hiu, optGt_none_left] at huStar_gt; cases huStar_gt
        | some mStar => exact ⟨mStar, rfl⟩
      rcases huStar_some with ⟨mStar, hmStar⟩
      let FloodInv (d : ℕ) (s : V → SmallDiamWorkState B Msg) : Prop :=
        (∀ v, (s v).initVal = initVal v ∧ (s v).best = (st v).best) ∧
        (∀ v, (s v).winMsg = none ∨ (s v).winMsg = some mStar) ∧
        (∀ v, G.dist uStar v ≤ d → (s v).winMsg = some mStar)
      have hf0_inv : FloodInv 0 f0 := by
        refine ⟨fun v ↦ ⟨(hs2 v).1, (hs2 v).2.1⟩, fun v ↦ ?_, fun v hd0 ↦ ?_⟩
        · dsimp only [f0]
          by_cases ht : (s2 v).inTourney = true
          · have hv_eq : v = uStar := huStar_uniq v ((hs2 v).2.2.2.2.mp ht)
            subst hv_eq; right; simp [ht, (hs2 v).1, hmStar]
          · left; simp [Bool.eq_false_iff.mpr ht]
        · have hv_eq : uStar = v :=
            (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp
              (Nat.eq_zero_of_le_zero hd0)).resolve_right (not_not.mpr (hconn uStar v))
          subst hv_eq
          have ht : (s2 uStar).inTourney = true := (hs2 uStar).2.2.2.2.mpr huStar
          simp [f0, ht, (hs2 uStar).1, hmStar]
      have hf_step : ∀ d s, FloodInv d s →
          ((fkern s).toOuterMeasure {s' | ¬ FloodInv (d + 1) s'}).toReal ≤
            (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
        intro d s ⟨hm_s, hval_s, hreach_s⟩
        refine decayStepProtocol_failure_le G hn c L R hL hcard hR _ _ s (FloodInv (d + 1))
          fun heard hok ↦ ?_
        refine ⟨hm_s, fun v ↦ ?_, fun v hdv ↦ ?_⟩
        · dsimp only
          rcases optMax_eq_left_or_right (s v).winMsg (heard v) with heq | heq
          · rw [heq]; exact hval_s v
          · rw [heq]
            cases hhv : heard v with
            | none => left; rfl
            | some mv =>
              rcases hok.sound hhv with ⟨z, _, hz⟩
              rcases hval_s z with hzn | hzs
              · rw [hzn] at hz; cases hz
              · right; rw [hzs] at hz; exact hz.symm
        · dsimp only
          by_cases hle : G.dist uStar v ≤ d
          · have hsv := hreach_s v hle
            rw [hsv]
            cases hhv : heard v with
            | none => exact optMax_some_none mStar
            | some mv =>
              rcases hok.sound hhv with ⟨z, _, hz⟩
              rcases hval_s z with hzn | hzs
              · rw [hzn] at hz; cases hz
              · have hmv : mv = mStar := Option.some.inj (hz.symm.trans hzs)
                subst hmv; rw [optMax_some_some, max_self]
          · have hdist : G.dist v uStar = d + 1 := by rw [SimpleGraph.dist_comm]; omega
            rcases exists_adj_dist_pred hconn hdist with ⟨z, hvz, hzu⟩
            have hsz : (s z).winMsg = some mStar :=
              hreach_s z (by rw [SimpleGraph.dist_comm]; omega)
            have hhv_some : (heard v).isSome = true :=
              hok.complete ⟨z, hvz, by simp [hsz]⟩
            rcases Option.isSome_iff_exists.mp hhv_some with ⟨mv, hhv⟩
            rcases hok.sound hhv with ⟨z', _, hz'⟩
            have hmv : mv = mStar := by
              rcases hval_s z' with hzn | hzs
              · rw [hzn] at hz'; cases hz'
              · exact Option.some.inj (hz'.symm.trans hzs)
            subst hmv
            rcases hval_s v with hvn | hvs
            · simp [hvn, hhv, optMax_none_left]
            · simp [hvs, hhv, optMax_some_some]
      have hf_ind : ∀ d, ((iterBind fkern d f0).toOuterMeasure {s | ¬ FloodInv d s}).toReal ≤
          (d : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
        intro d
        induction d with
        | zero =>
          have h0 : (PMF.pure f0).toOuterMeasure {s | ¬ FloodInv 0 s} = 0 := by
            rw [PMF.toOuterMeasure_apply]
            refine tsum_eq_zero_iff.mpr fun s ↦ ?_
            by_cases hs : s = f0
            · subst hs; simp [Set.indicator_of_notMem, hf0_inv]
            · by_cases hm' : s ∈ ({s | ¬ FloodInv 0 s} : Set _)
              · simp [Set.indicator_of_mem hm', PMF.pure_apply, hs]
              · simp [Set.indicator_of_notMem hm']
          simp [iterBind_zero, h0]
        | succ d ih =>
          rw [iterBind_succ]
          have hb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
            (iterBind fkern d f0) fkern {s | FloodInv d s} {s' | ¬ FloodInv (d + 1) s'}
            (by positivity : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ (-(c : ℝ)))
            (fun s _ hs ↦ hf_step d s hs)
          have hc : ({s | FloodInv d s} : Set _)ᶜ = {s | ¬ FloodInv d s} := rfl
          rw [hc] at hb
          have hcast : ((d + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) =
              (d : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) + (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
            push_cast; ring
          linarith
      have hrun : floodStage.run G s2 (D * (R * L)) =
          (iterBind fkern D f0).map (fun s v ↦
            ({ initVal := (s v).initVal, best := optMax (s v).best (s v).winMsg } :
              SmallDiamState Msg)) := by
        rw [RadioProtocol.mapOutput_run, RadioProtocol.comapInput_run,
          radioIterate_run_eq_iterBind _ _ hRL]
        rfl
      rw [hrun, PMF.toOuterMeasure_map_apply]
      let mapOut : (V → SmallDiamWorkState B Msg) → V → SmallDiamState Msg := fun s v ↦
        { initVal := (s v).initVal, best := optMax (s v).best (s v).winMsg }
      have hsub : mapOut ⁻¹' {out | ¬ good out} ⊆ {s | ¬ FloodInv D s} := by
        intro s hnot ⟨hm_s, _, hreach_s⟩
        apply hnot
        have hbest_eq : ∀ v, (mapOut s v).best = some mStar := fun v ↦ by
          dsimp only [mapOut]
          rw [(hm_s v).2, hreach_s v (hdiam uStar v), hsync v uStar]
          cases hbu : (st uStar).best with
          | none => exact optMax_none_left (some mStar)
          | some mb =>
            rw [hmStar, hbu, optGt_some_some, decide_eq_true_eq] at huStar_gt
            rw [optMax_some_some, max_eq_right (le_of_lt huStar_gt)]
        refine ⟨fun v ↦ (hm_s v).1, fun v m hm ↦ ?_, fun u v ↦ (hbest_eq u).trans (hbest_eq v).symm,
          fun u hu v ↦ ?_⟩
        · rw [hbest_eq v] at hm; exact ⟨uStar, hmStar.trans hm⟩
        · rw [huStar_uniq u hu, hmStar]; exact hbest_eq v
      exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.OuterMeasure.mono _ hsub)).trans (hf_ind D)
    · -- Empty active set (`A = ∅`): nobody enters the tournament, so `winMsg = none` always!
      have hno : ∀ v, (s2 v).inTourney = false := fun v ↦
        Bool.eq_false_iff.mpr fun ht ↦ hne ⟨v, ((hs2 v).2.2.2.2.mp ht).1⟩
      have hsupp_zero : ∀ d s,
          (∀ v, (s v).initVal = initVal v ∧ (s v).best = (st v).best ∧ (s v).winMsg = none) →
          ∀ s' ∈ (iterBind fkern d s).support,
            ∀ v, (s' v).initVal = initVal v ∧ (s' v).best = (st v).best ∧ (s' v).winMsg = none := by
        intro d
        induction d with
        | zero =>
          intro s hs s' hs'
          rw [iterBind_zero, PMF.mem_support_pure_iff] at hs'; subst hs'; exact hs
        | succ d ih =>
          intro s hs s' hs'
          rw [iterBind_succ, PMF.mem_support_bind_iff] at hs'
          rcases hs' with ⟨sm, hsm, hs'⟩
          have hsm_ok := ih s hs sm hsm
          dsimp only [fkern] at hs'
          rw [winFloodHopProtocol, decayStepProtocol_run, PMF.mem_support_map_iff] at hs'
          rcases hs' with ⟨heard, hheard, rfl⟩
          intro v
          refine ⟨(hsm_ok v).1, (hsm_ok v).2.1, ?_⟩
          dsimp only
          cases hhv : heard v with
          | none => rw [(hsm_ok v).2.2, optMax_none_left]
          | some m =>
            rcases decayProtocol_run_heard_mem_neighbors G L _ (R * L) hheard hhv with ⟨z, _, hz⟩
            rw [(hsm_ok z).2.2] at hz; cases hz
      let mapOut : (V → SmallDiamWorkState B Msg) → V → SmallDiamState Msg := fun s v ↦
        { initVal := (s v).initVal, best := optMax (s v).best (s v).winMsg }
      have hrun : floodStage.run G s2 (D * (R * L)) = (iterBind fkern D f0).map mapOut := by
        rw [RadioProtocol.mapOutput_run, RadioProtocol.comapInput_run,
          radioIterate_run_eq_iterBind _ _ hRL]
        rfl
      have hzero : ((floodStage.run G s2 (D * (R * L))).toOuterMeasure {out | ¬ good out}) = 0 := by
        rw [hrun, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
        refine tsum_eq_zero_iff.mpr fun s ↦ ?_
        by_cases hsupp : s ∈ (iterBind fkern D f0).support
        · have hs_ok := hsupp_zero D f0 (fun v ↦ ⟨(hs2 v).1, (hs2 v).2.1, by simp [f0, hno v]⟩)
            s hsupp
          have hgood_s : good (mapOut s) := by
            have hb_eq : ∀ v, optMax (s v).best (s v).winMsg = (st v).best := fun v ↦ by
              rw [(hs_ok v).2.1, (hs_ok v).2.2]
              cases (st v).best with
              | none => exact optMax_none_left none
              | some m => exact optMax_some_none m
            refine ⟨fun v ↦ (hs_ok v).1, fun v m hm ↦ ?_,
              fun u v ↦ by dsimp only [mapOut]; rw [hb_eq u, hb_eq v]; exact hsync u v,
              fun u hu _ ↦ absurd ⟨u, hu.1⟩ hne⟩
            dsimp only [mapOut] at hm; rw [hb_eq v] at hm; exact hsnd v m hm
          have hnotmem : s ∉ mapOut ⁻¹' {out | ¬ good out} := fun h ↦ h hgood_s
          rw [Set.indicator_of_notMem hnotmem]
        · have hz : iterBind fkern D f0 s = 0 := by simpa [PMF.mem_support_iff] using hsupp
          simp [Set.indicator, hz]
      rw [hzero, ENNReal.toReal_zero]
      positivity
  -- Combine Stage A + Stage B via `toOuterMeasure_bind_failure_toReal_le`:
  rw [radioIterate_run_eq_iterBind _ _ hDRL]
  have hcomb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (iterBind ekern B s1) (fun s2 ↦ floodStage.run G s2 (D * (R * L)))
    {s2 | ElimInv B s2} {out | ¬ good out}
    (by positivity : (0 : ℝ) ≤ (D : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)))
    (fun s2 _ hs2 ↦ hflood s2 hs2)
  have hc : ({s2 | ElimInv B s2} : Set _)ᶜ = {s2 | ¬ ElimInv B s2} := rfl
  rw [hc] at hcomb
  have hB := helim_ind B le_rfl
  linarith

/-- **Main Correctness Theorem for `smallDiamMaxProtocol`**: on any connected graph of diameter
`≤ D` with `n ≥ 2` nodes and arbitrary `[LinearOrder Msg]`, `smallDiamMaxProtocol K_piv B D R L`
runs in `K_piv * (1 + (B + 1) * D * (R * L)) = O(D log^4 n)` rounds and delivers the global maximum
input message to EVERY node with failure probability at most
`(1 / 2) ^ K_piv * n + ((K_piv : ℝ) + 1) ^ 2 * ((Fintype.card V : ℝ) + 1) *
  ((Fintype.card V : ℝ) ^ 2 * (2 : ℝ) ^ (-(B : ℝ)) +
    ((B : ℝ) + 1) * (D : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)))`. -/
theorem smallDiamMaxProtocol_correct_whp {V Msg : Type*} [Fintype V] [LinearOrder Msg]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {K_piv B D L R c : ℕ} (hdiam : ∀ u v : V, G.dist u v ≤ D)
    (hL : 1 ≤ L) (hRpos : 0 < R) (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R : ℝ))
    (initVal : V → Option Msg) :
    (((smallDiamMaxProtocol B D R L Msg).run G initVal
        (smallDiamMaxRounds K_piv B D R L)).toOuterMeasure
      {out | ¬ ((∀ v m, out v = some m → ∃ u, initVal u = some m) ∧
        (∀ v u, optLe (initVal u) (out v)))}).toReal ≤
      (1 / 2 : ℝ) ^ K_piv * (Fintype.card V : ℝ) +
        ((K_piv : ℝ) + 1) ^ 2 * ((Fintype.card V : ℝ) + 1) *
          ((Fintype.card V : ℝ) ^ 2 * (2 : ℝ) ^ (-(B : ℝ)) +
            ((B : ℝ) + 1) * (D : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ))) := by
  classical
  have hRL : 0 < R * L := Nat.mul_pos hRpos (by omega)
  have hDpos : 0 < D := by
    have hpair : ∃ u v : V, u ≠ v := Fintype.exists_pair_of_one_lt_card (by omega)
    rcases hpair with ⟨u, v, huv⟩
    have hpos : 0 < G.dist u v := by
      by_contra h0
      have hd0 : G.dist u v = 0 := by omega
      exact huv ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
        (not_not.mpr (hconn u v)))
    exact lt_of_lt_of_le hpos (hdiam u v)
  have hiter_pos : 0 < smallDiamIterRounds B D R L := by rw [smallDiamIterRounds_eq]; omega
  let nR : ℝ := (Fintype.card V : ℝ)
  let δ : ℝ := nR ^ 2 * (2 : ℝ) ^ (-(B : ℝ)) + ((B : ℝ) + 1) * (D : ℝ) * nR ^ (-(c : ℝ))
  have hδ0 : 0 ≤ δ := by positivity
  let initSt : V → SmallDiamState Msg := fun v ↦ { initVal := initVal v, best := none }
  let Inv (st : V → SmallDiamState Msg) : Prop :=
    (∀ v, (st v).initVal = initVal v) ∧
    (∀ v m, (st v).best = some m → ∃ u, initVal u = some m) ∧
    (∀ u v, (st u).best = (st v).best)
  let actSet (st : V → SmallDiamState Msg) : Finset V :=
    Finset.univ.filter fun u ↦ optGt (initVal u) (st u).best = true
  let Φ (st : V → SmallDiamState Msg) : ℝ := ((actSet st).card : ℝ)
  let kern : (V → SmallDiamState Msg) → PMF (V → SmallDiamState Msg) :=
    fun st ↦ (smallDiamIterProtocol L R D B Msg).run G st (smallDiamIterRounds B D R L)
  let P : PMF (V → Fin B → Bool) := Cslib.Probability.PMF.pi fun _ : V ↦ uniformBitsPMF B
  let elimStage := radioIterate (bitElimStepProtocol L R B Msg) (D * (R * L))
  let floodStage :=
    ((radioIterate (winFloodHopProtocol L B Msg) (R * L)).comapInput
      (fun s : SmallDiamWorkState B Msg ↦
        { s with winMsg := if s.inTourney then s.initVal else none })).mapOutput
      (fun s : SmallDiamWorkState B Msg ↦
        ({ initVal := s.initVal, best := optMax s.best s.winMsg } : SmallDiamState Msg))
  let afterKey (st : V → SmallDiamState Msg) (key : V → Fin B → Bool) :
      PMF (V → SmallDiamState Msg) :=
    (elimStage.run G (fun v ↦
      { initVal := (st v).initVal
        best := (st v).best
        key := key v
        inTourney := optGt (st v).initVal (st v).best
        bitIdx := 0
        bitFlag := false
        winMsg := none }) (B * (D * (R * L)))).bind
      fun s2 ↦ floodStage.run G s2 (D * (R * L))
  have hkern_eq : ∀ st, kern st = P.bind (afterKey st) := fun st ↦ by
    dsimp only [kern, smallDiamIterProtocol, afterKey, P, elimStage, floodStage]
    rw [smallDiamIterRounds_eq, RadioProtocol.seq_run, RadioProtocol.seq_run,
      localSampleProtocol_run, PMF.bind_map, PMF.bind_bind]
    rfl
  -- Step 1: `Inv` preserved with failure probability `≤ δ`:
  have hinv_step : ∀ st, Inv st →
      ((kern st).toOuterMeasure {out | ¬ Inv out}).toReal ≤ δ := by
    intro st ⟨hinit, hsnd, hsync⟩
    rw [hkern_eq st]
    have hb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      P (afterKey st) {key | Function.Injective key} {out | ¬ Inv out}
      (by positivity : (0 : ℝ) ≤ ((B : ℝ) + 1) * (D : ℝ) * nR ^ (-(c : ℝ)))
      (fun key _ hinj ↦ by
        have hg := smallDiamIter_given_key_whp hconn hn hdiam hL hRpos hcard hR initVal st
          hinit hsnd hsync key hinj
        have hsub : {out | ¬ Inv out} ⊆
            {out | ¬ ((∀ v, (out v).initVal = initVal v) ∧
              (∀ v m, (out v).best = some m → ∃ u, initVal u = some m) ∧
              (∀ u v, (out u).best = (out v).best) ∧
              (∀ u, IsLexMaxPrefix B (fun v ↦ optGt (initVal v) (st v).best) key u →
                ∀ v, (out v).best = initVal u))} := fun out hnot hok ↦
          hnot ⟨hok.1, hok.2.1, hok.2.2.1⟩
        exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.OuterMeasure.mono _ hsub)).trans hg)
    have hc : ({key : V → Fin B → Bool | Function.Injective key} : Set (V → Fin B → Bool))ᶜ =
        {key | ¬ Function.Injective key} := rfl
    rw [hc] at hb
    have hinj_fail := uniformBits_injective_whp (V := V) B
    linarith
  -- Step 2: Expected potential halving `𝔼[Φ(out) · 1_{Inv}] ≤ (1/2) * Φ(st) + n * δ`:
  have hshrink : ∀ st, Inv st →
      ∑' out, kern st out * (if Inv out then ENNReal.ofReal (Φ out) else 0) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * Φ st + nR * δ) := by
    intro st ⟨hinit, hsnd, hsync⟩
    let active : V → Bool := fun v ↦ optGt (initVal v) (st v).best
    let A : Finset V := actSet st
    by_cases hA : A.Nonempty
    · -- Nonempty `A`: by swap symmetry, every `u ∈ A` wins with probability `≤ 1 / |A|`.
      let winEv (u : V) : Set (V → Fin B → Bool) :=
        {key | Function.Injective key ∧ IsLexMaxPrefix B active key u}
      have hwin_eq : ∀ u₁ ∈ A, ∀ u₂ ∈ A,
          (P.toOuterMeasure (winEv u₁)).toReal = (P.toOuterMeasure (winEv u₂)).toReal := by
        intro u₁ hu₁ u₂ hu₂
        let e : V ≃ V := Equiv.swap u₁ u₂
        have he_act : ∀ v, active (e v) = active v := fun v ↦ by
          dsimp only [active, e]
          by_cases h1 : v = u₁
          · subst v
            have ha1 : optGt (initVal u₁) (st u₁).best = true := (Finset.mem_filter.mp hu₁).2
            have ha2 : optGt (initVal u₂) (st u₂).best = true := (Finset.mem_filter.mp hu₂).2
            simp [Equiv.swap_apply_left, ha1, ha2]
          · by_cases h2 : v = u₂
            · subst v
              have ha1 : optGt (initVal u₁) (st u₁).best = true := (Finset.mem_filter.mp hu₁).2
              have ha2 : optGt (initVal u₂) (st u₂).best = true := (Finset.mem_filter.mp hu₂).2
              simp [Equiv.swap_apply_right, ha1, ha2]
            · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hpre : (fun key v ↦ key (e v)) ⁻¹' winEv u₁ = winEv u₂ := by
          ext key
          simp only [Set.mem_preimage, winEv, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hinj', hlex⟩
            refine ⟨fun x y hxy ↦ by
              have h1 := hinj' (a₁ := e.symm x) (a₂ := e.symm y) (by simpa using hxy)
              exact e.symm.injective h1,
              ⟨(Finset.mem_filter.mp hu₂).2, fun u hu b hb hpre_b hku ↦ ?_⟩⟩
            have hlex2 := hlex.2 (e.symm u) (by rw [← he_act, e.apply_symm_apply]; exact hu) b hb
              (fun j hj ↦ by
                have h1 := hpre_b j hj
                simpa [e] using h1)
              (by simpa [e] using hku)
            simpa [e] using hlex2
          · rintro ⟨hinj', hlex⟩
            refine ⟨fun x y hxy ↦ e.injective (hinj' hxy),
              ⟨(Finset.mem_filter.mp hu₁).2, fun u hu b hb hpre_b hku ↦ ?_⟩⟩
            have hlex2 := hlex.2 (e u) (by rw [he_act]; exact hu) b hb
              (fun j hj ↦ by
                have h1 := hpre_b j hj
                simpa [e] using h1)
              (by simpa [e] using hku)
            simpa [e] using hlex2
        rw [← hpre]
        exact (pi_uniformBits_perm_eq B e (winEv u₁)).symm
      rcases hA with ⟨u₀, hu₀⟩
      have hwin_le : ∀ u ∈ A, (P.toOuterMeasure (winEv u)).toReal ≤ 1 / (A.card : ℝ) := by
        intro u hu
        have hsum_le1 : ∑ x ∈ A, (P.toOuterMeasure (winEv x)).toReal ≤ 1 := by
          have h1 : ∀ x ∈ A, (P.toOuterMeasure (winEv x)).toReal =
              ∑ key : V → Fin B → Bool, (P key).toReal * if key ∈ winEv x then (1 : ℝ) else 0 :=
            fun x _ ↦ Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite P (winEv x)
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          have hle_key : ∀ key : V → Fin B → Bool,
              (∑ x ∈ A, (P key).toReal * if key ∈ winEv x then (1 : ℝ) else 0) ≤ (P key).toReal :=
            fun key ↦ by
              rw [← Finset.mul_sum]
              have hle1 : (∑ x ∈ A, if key ∈ winEv x then (1 : ℝ) else 0) ≤ 1 := by
                by_cases hex : ∃ x ∈ A, key ∈ winEv x
                · rcases hex with ⟨x₀, hx₀, hkx₀⟩
                  rw [Finset.sum_eq_single x₀]
                  · simp [hkx₀]
                  · intro x _ hne
                    have hnot : key ∉ winEv x := fun hkx ↦
                      hne (isLexMaxPrefix_unique_of_inj hkx.1 hkx.2 hkx₀.2)
                    simp [hnot]
                  · intro hnot; exact absurd hx₀ hnot
                · push Not at hex
                  rw [Finset.sum_eq_zero fun x hx ↦ by simp [hex x hx]]
                  norm_num
              exact mul_le_of_le_one_right ENNReal.toReal_nonneg hle1
          calc ∑ key, ∑ x ∈ A, (P key).toReal * (if key ∈ winEv x then (1 : ℝ) else 0)
              ≤ ∑ key, (P key).toReal := Finset.sum_le_sum fun key _ ↦ hle_key key
            _ = 1 := by
                have hts := P.tsum_coe; rw [tsum_fintype] at hts
                have htr := congrArg ENNReal.toReal hts
                rw [ENNReal.toReal_sum fun k _ ↦ PMF.apply_ne_top _ k, ENNReal.toReal_one] at htr
                exact htr
        have hconst : ∑ x ∈ A, (P.toOuterMeasure (winEv x)).toReal =
            (A.card : ℝ) * (P.toOuterMeasure (winEv u)).toReal := by
          rw [Finset.sum_congr rfl fun x hx ↦ hwin_eq x hx u hu]
          simp [nsmul_eq_mul]
        have hcard_pos : (0 : ℝ) < (A.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨u, hu⟩
        rw [hconst] at hsum_le1
        rw [le_div_iff₀ hcard_pos, mul_comm]
        exact hsum_le1
      -- Bound `∑' out, afterKey st key out * f out` pointwise in `key`:
      let f : (V → SmallDiamState Msg) → ℝ≥0∞ := fun out ↦
        if Inv out then ENNReal.ofReal (Φ out) else 0
      have hf_le_n : ∀ out, f out ≤ ENNReal.ofReal nR := fun out ↦ by
        dsimp only [f]
        split_ifs
        · refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [Φ, nR]
          exact_mod_cast Finset.card_le_univ (actSet out)
        · exact zero_le
      let rem (u : V) : ℝ := ((A.filter fun w ↦ optGt (initVal w) (initVal u) = true).card : ℝ)
      let ε_dec : ℝ := ((B : ℝ) + 1) * (D : ℝ) * nR ^ (-(c : ℝ))
      have hkey_bound : ∀ key : V → Fin B → Bool,
          (∑' out, afterKey st key out * f out) ≤
            (∑ u ∈ A, if key ∈ winEv u then ENNReal.ofReal (rem u + nR * ε_dec) else 0) +
              (if ¬ Function.Injective key then ENNReal.ofReal nR else 0) := fun key ↦ by
        by_cases hinj : Function.Injective key
        · simp only [hinj, not_true_eq_false, ↓reduceIte, add_zero]
          have hne_act : ∃ v, active v = true := ⟨u₀, (Finset.mem_filter.mp hu₀).2⟩
          rcases isLexMaxPrefix_nonempty (key := key) hne_act B le_rfl with ⟨uStar, huStar⟩
          have huStar_mem : uStar ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huStar.1⟩
          have hsum_single :
              (∑ u ∈ A, if key ∈ winEv u then ENNReal.ofReal (rem u + nR * ε_dec) else 0) =
                ENNReal.ofReal (rem uStar + nR * ε_dec) := by
            rw [Finset.sum_eq_single uStar]
            · simp [winEv, hinj, huStar]
            · intro u _ hne
              have hnot : key ∉ winEv u := fun h ↦
                hne (isLexMaxPrefix_unique_of_inj hinj h.2 huStar)
              simp [hnot]
            · intro hnot; exact absurd huStar_mem hnot
          rw [hsum_single]
          let goodOut (out : V → SmallDiamState Msg) : Prop :=
            (∀ v, (out v).initVal = initVal v) ∧
            (∀ v m, (out v).best = some m → ∃ u, initVal u = some m) ∧
            (∀ u v, (out u).best = (out v).best) ∧
            (∀ u, IsLexMaxPrefix B active key u → ∀ v, (out v).best = initVal u)
          have hbad_le : ((afterKey st key).toOuterMeasure {out | ¬ goodOut out}) ≤
              ENNReal.ofReal ε_dec := by
            have hr := smallDiamIter_given_key_whp hconn hn hdiam hL hRpos hcard hR initVal st
              hinit hsnd hsync key hinj
            have hle := ENNReal.ofReal_le_ofReal hr
            rwa [ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hle
          have hpt : ∀ out, afterKey st key out * f out ≤
              afterKey st key out * ENNReal.ofReal (rem uStar) +
                afterKey st key out *
                  Set.indicator {out | ¬ goodOut out} (fun _ ↦ ENNReal.ofReal nR) out :=
                    fun out ↦ by
            by_cases hg : goodOut out
            · have hnot : out ∉ ({out | ¬ goodOut out} : Set _) := fun h ↦ h hg
              rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
              refine mul_le_mul_of_nonneg_left ?_ zero_le
              dsimp only [f]
              split_ifs
              · refine ENNReal.ofReal_le_ofReal ?_
                have hsub : actSet out ⊆ A.filter fun w ↦ optGt (initVal w) (initVal uStar) =
                  true := by
                  intro w hw
                  have hgt_w : optGt (initVal w) (out w).best = true := (Finset.mem_filter.mp hw).2
                  have hbest_w : (out w).best = initVal uStar := hg.2.2.2 uStar huStar w
                  rw [hbest_w] at hgt_w
                  have hgt_u : optGt (initVal uStar) (st w).best = true := by
                    rw [hsync w uStar]; exact huStar.1
                  have hle_u : optLe (st w).best (initVal uStar) := by
                    rcases optLe_or_optGt (st w).best (initVal uStar) with h | h
                    · exact h
                    · exfalso
                      cases hst : (st w).best with
                      | none => rw [hst, optGt_none_left] at h; cases h
                      | some ms =>
                        cases hiu : initVal uStar with
                        | none => rw [hiu, optGt_none_left] at hgt_u; cases hgt_u
                        | some mu =>
                          rw [hst, hiu, optGt_some_some, decide_eq_true_eq] at h hgt_u
                          exact lt_asymm h hgt_u
                  have hgt_wa : optGt (initVal w) (st w).best = true := by
                    rw [optGt_iff] at hgt_w ⊢
                    rcases hgt_w with ⟨mw, hmw, hltw⟩
                    refine ⟨mw, hmw, fun ms hms ↦ ?_⟩
                    cases hiu : initVal uStar with
                    | none =>
                      rw [hms, hiu] at hle_u
                      have hfalse := optGt_of_optLe (optGt_some_none ms) hle_u
                      rw [optGt_none_left] at hfalse; cases hfalse
                    | some mu =>
                      rw [hms, hiu, optLe_some_iff] at hle_u
                      exact lt_of_le_of_lt hle_u (hltw mu hiu)
                  have hwa : w ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_wa⟩
                  exact Finset.mem_filter.mpr ⟨hwa, hgt_w⟩
                dsimp only [Φ, rem]
                exact_mod_cast Finset.card_le_card hsub
              · exact zero_le
            · have hmem : out ∈ ({out | ¬ goodOut out} : Set _) := hg
              rw [Set.indicator_of_mem hmem]
              exact (mul_le_mul_of_nonneg_left (hf_le_n out) zero_le).trans le_add_self
          calc ∑' out, afterKey st key out * f out
              ≤ ∑' out, (afterKey st key out * ENNReal.ofReal (rem uStar) +
                  afterKey st key out *
                    Set.indicator {out | ¬ goodOut out} (fun _ ↦ ENNReal.ofReal nR) out) :=
                tsum_le_tsum hpt
            _ = (∑' out, afterKey st key out * ENNReal.ofReal (rem uStar)) +
                (∑' out, afterKey st key out *
                  Set.indicator {out | ¬ goodOut out} (fun _ ↦ ENNReal.ofReal nR) out) :=
                tsum_add
            _ = ENNReal.ofReal (rem uStar) +
                ENNReal.ofReal nR * (afterKey st key).toOuterMeasure {out | ¬ goodOut out} := by
                congr 1
                · rw [ENNReal.tsum_mul_right, (afterKey st key).tsum_coe, one_mul]
                · rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
                  refine tsum_congr fun out ↦ ?_
                  by_cases hm : out ∈ ({out | ¬ goodOut out} : Set _) <;> simp [hm, mul_comm]
            _ ≤ ENNReal.ofReal (rem uStar) + ENNReal.ofReal nR * ENNReal.ofReal ε_dec :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hbad_le zero_le)
            _ = ENNReal.ofReal (rem uStar + nR * ε_dec) := by
                rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ nR),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
        · simp only [hinj, not_false_eq_true, ↓reduceIte]
          have hle_n : ∑' out, afterKey st key out * f out ≤ ENNReal.ofReal nR := by
            calc ∑' out, afterKey st key out * f out
                ≤ ∑' out, afterKey st key out * ENNReal.ofReal nR :=
                  tsum_le_tsum fun out ↦ mul_le_mul_of_nonneg_left (hf_le_n out) zero_le
              _ = (∑' out, afterKey st key out) * ENNReal.ofReal nR := ENNReal.tsum_mul_right
              _ = ENNReal.ofReal nR := by rw [(afterKey st key).tsum_coe, one_mul]
          exact hle_n.trans le_add_self
      -- Average `hkey_bound` over `key ~ P`:
      rw [hkern_eq st, tsum_bind_mul]
      calc ∑' key, P key * ∑' out, afterKey st key out * f out
          ≤ ∑' key, P key *
              ((∑ u ∈ A, if key ∈ winEv u then ENNReal.ofReal (rem u + nR * ε_dec) else 0) +
                if ¬ Function.Injective key then ENNReal.ofReal nR else 0) :=
            tsum_le_tsum fun key ↦ mul_le_mul_of_nonneg_left (hkey_bound key) zero_le
        _ = (∑' key, ∑ u ∈ A, P key *
              (if key ∈ winEv u then ENNReal.ofReal (rem u + nR * ε_dec) else 0)) +
            (∑' key, P key * if ¬ Function.Injective key then ENNReal.ofReal nR else 0) := by
            simp_rw [mul_add, Finset.mul_sum]; exact tsum_add
        _ = (∑ u ∈ A, P.toOuterMeasure (winEv u) * ENNReal.ofReal (rem u + nR * ε_dec)) +
            ENNReal.ofReal nR * P.toOuterMeasure {key | ¬ Function.Injective key} := by
            congr 1
            · rw [tsum_fintype, Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.sum_mul]
              refine Finset.sum_congr rfl fun key _ ↦ ?_
              by_cases hmem : key ∈ winEv u <;> simp [hmem]
            · rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
              refine tsum_congr fun key ↦ ?_
              by_cases hmem : ¬ Function.Injective key
              · simp [hmem, mul_comm]
              · simp [hmem]
        _ ≤ ENNReal.ofReal
              ((∑ u ∈ A, (P.toOuterMeasure (winEv u)).toReal * (rem u + nR * ε_dec)) +
                nR * (nR ^ 2 * (2 : ℝ) ^ (-(B : ℝ)))) := by
            have hinj_enn : P.toOuterMeasure {key | ¬ Function.Injective key} ≤
                ENNReal.ofReal (nR ^ 2 * (2 : ℝ) ^ (-(B : ℝ))) := by
              have hle := ENNReal.ofReal_le_ofReal (uniformBits_injective_whp (V := V) B)
              rwa [ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hle
            have hsum_enn :
                (∑ u ∈ A, P.toOuterMeasure (winEv u) * ENNReal.ofReal (rem u + nR * ε_dec)) =
                  ENNReal.ofReal
                    (∑ u ∈ A, (P.toOuterMeasure (winEv u)).toReal * (rem u + nR * ε_dec)) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun u _ ↦ by positivity]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
                ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
            rw [hsum_enn, ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (by positivity), ENNReal.ofReal_mul (by positivity)]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hinj_enn zero_le)
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Φ st + nR * δ) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hsum_bound :
                (∑ u ∈ A, (P.toOuterMeasure (winEv u)).toReal * (rem u + nR * ε_dec)) ≤
                  (1 / 2 : ℝ) * (A.card : ℝ) + nR * ε_dec := by
              have hcard_pos : (0 : ℝ) < (A.card : ℝ) := by
                exact_mod_cast Finset.card_pos.mpr ⟨u₀, hu₀⟩
              calc ∑ u ∈ A, (P.toOuterMeasure (winEv u)).toReal * (rem u + nR * ε_dec)
                  ≤ ∑ u ∈ A, (1 / (A.card : ℝ)) * (rem u + nR * ε_dec) :=
                    Finset.sum_le_sum fun u hu ↦
                      mul_le_mul_of_nonneg_right (hwin_le u hu) (by positivity)
                _ = (1 / (A.card : ℝ)) * (∑ u ∈ A, rem u) +
                    (1 / (A.card : ℝ)) * ((A.card : ℝ) * (nR * ε_dec)) := by
                    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
                      mul_add]
                _ ≤ (1 / (A.card : ℝ)) * ((A.card : ℝ) * (A.card : ℝ) / 2) + nR * ε_dec := by
                    have hcancel : (1 / (A.card : ℝ)) * ((A.card : ℝ) * (nR * ε_dec)) =
                        nR * ε_dec := by field_simp [ne_of_gt hcard_pos]
                    rw [hcancel]
                    exact add_le_add
                      (mul_le_mul_of_nonneg_left (sum_strict_rem_le_half_sq A initVal)
                        (by positivity)) le_rfl
                _ = (1 / 2 : ℝ) * (A.card : ℝ) + nR * ε_dec := by
                    field_simp [ne_of_gt hcard_pos]
            have hδ_expand : nR * δ = nR * (nR ^ 2 * (2 : ℝ) ^ (-(B : ℝ))) + nR * ε_dec := by
              dsimp only [δ, ε_dec]; ring
            dsimp only [Φ, A] at hsum_bound ⊢
            linarith
    · -- Empty `A`: `Φ st = 0`, and on every good output `Φ out = 0` deterministically!
      have hA_empty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      have hno_act : ∀ v, optGt (initVal v) (st v).best = false := fun v ↦
        Bool.eq_false_iff.mpr fun h ↦ by
          have : v ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [hA_empty] at this; exact Finset.notMem_empty v this
      have hzero_out : ∀ out ∈ (kern st).support, Φ out = 0 := fun out hout ↦ by
        have hsupp := smallDiamIter_support_sound G L R D B hRL hDpos initVal st hinit hsnd hout
        have hemp : actSet out = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          have hgt : optGt (initVal v) (out v).best = true := (Finset.mem_filter.mp hv).2
          have hgt' : optGt (initVal v) (st v).best = true := by
            rw [optGt_iff] at hgt ⊢
            rcases hgt with ⟨mv, hmv, hltv⟩
            refine ⟨mv, hmv, fun ms hms ↦ ?_⟩
            have hle := hsupp.2.1 v
            cases ho : (out v).best with
            | none =>
              rw [hms, ho] at hle
              have hfalse := optGt_of_optLe (optGt_some_none ms) hle
              rw [optGt_none_left] at hfalse; cases hfalse
            | some mo =>
              rw [hms, ho, optLe_some_iff] at hle
              exact lt_of_le_of_lt hle (hltv mo ho)
          rw [hno_act v] at hgt'; cases hgt'
        simp [Φ, hemp]
      have htsum0 : ∑' out, kern st out * (if Inv out then ENNReal.ofReal (Φ out) else 0) = 0 := by
        refine tsum_eq_zero_iff.mpr fun out ↦ ?_
        by_cases hsupp : out ∈ (kern st).support
        · simp [hzero_out out hsupp]
        · have hz : kern st out = 0 := by simpa [PMF.mem_support_iff] using hsupp
          simp [hz]
      rw [htsum0]
      exact zero_le
  -- Step 3: Apply `iterBind_potential_shrink_le` + `iterBind_failure_le` + Markov's inequality!
  have hinit_inv : Inv initSt :=
    ⟨fun _ ↦ rfl, (fun _ _ h ↦ by cases h), fun _ _ ↦ rfl⟩
  have hpot := iterBind_potential_shrink_le kern Inv Φ nR (1 / 2) δ (nR * δ)
    (fun _ ↦ by positivity)
    (fun st ↦ by dsimp only [Φ, nR]; exact_mod_cast Finset.card_le_univ (actSet st))
    (by positivity) (by norm_num) (by norm_num) hδ0 (by positivity)
    hinv_step (by convert hshrink) K_piv initSt hinit_inv
  have hfail_inv := iterBind_failure_le kern Inv hδ0 hinv_step K_piv initSt hinit_inv
  -- Markov bound on `{st | Inv st ∧ 1 ≤ Φ st}`:
  have hmarkov_enn :
      (iterBind kern K_piv initSt).toOuterMeasure {st | Inv st ∧ 1 ≤ Φ st} ≤
        ∑' st, iterBind kern K_piv initSt st *
          (@ite ℝ≥0∞ (Inv st) (Classical.propDecidable (Inv st)) (ENNReal.ofReal (Φ st)) 0) := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun st ↦ ?_
    by_cases hm : st ∈ ({st | Inv st ∧ 1 ≤ Φ st} : Set _)
    · rw [Set.indicator_of_mem hm, ite_eq_left hm.1]
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Φ st) := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hm.2
      simpa using mul_le_mul_of_nonneg_left h1 zero_le
    · rw [Set.indicator_of_notMem hm]; exact zero_le
  have hmarkov :
      ((iterBind kern K_piv initSt).toOuterMeasure {st | Inv st ∧ 1 ≤ Φ st}).toReal ≤
        (1 / 2 : ℝ) ^ K_piv * Φ initSt + (K_piv : ℝ) * (nR * δ) + nR * (K_piv : ℝ) ^ 2 * δ := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmarkov_enn.trans hpot)
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1
  -- Connect final output failure to `{st | ¬ Inv st} ∪ {st | Inv st ∧ 1 ≤ Φ st}`:
  rw [smallDiamMaxProtocol, smallDiamMaxRounds_eq, RadioProtocol.mapOutput_run,
    RadioProtocol.comapInput_run, radioIterate_run_eq_iterBind _ _ hiter_pos,
    PMF.toOuterMeasure_map_apply]
  let mapOut : (V → SmallDiamState Msg) → V → Option Msg := fun st v ↦ (st v).best
  let badOut : Set (V → Option Msg) :=
    {out | ¬ ((∀ v m, out v = some m → ∃ u, initVal u = some m) ∧
      (∀ v u, optLe (initVal u) (out v)))}
  have hsub : mapOut ⁻¹' badOut ⊆ {st | ¬ Inv st} ∪ {st | Inv st ∧ 1 ≤ Φ st} := by
    intro st hnot
    by_cases hinv : Inv st
    · right
      refine ⟨hinv, ?_⟩
      by_contra hlt
      push Not at hlt
      have hcard0 : (actSet st).card = 0 := by
        dsimp only [Φ] at hlt
        have hlt_nat : (actSet st).card < 1 := by exact_mod_cast hlt
        omega
      apply hnot
      refine ⟨hinv.2.1, fun v u ↦ ?_⟩
      rcases optLe_or_optGt (initVal u) (st v).best with hle | hgt
      · exact hle
      · exfalso
        have hgt' : optGt (initVal u) (st u).best = true := by rw [hinv.2.2 u v]; exact hgt
        have hmem : u ∈ actSet st := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt'⟩
        have hpos : 0 < (actSet st).card := Finset.card_pos.mpr ⟨u, hmem⟩
        omega
    · exact Or.inl hinv
  let μ := iterBind kern K_piv initSt
  have hunion :
      (μ.toOuterMeasure (mapOut ⁻¹' badOut)).toReal ≤
        (μ.toOuterMeasure {st | ¬ Inv st}).toReal +
          (μ.toOuterMeasure {st | Inv st ∧ 1 ≤ Φ st}).toReal := by
    rw [← ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top μ _,
        Cslib.Probability.PMF.toOuterMeasure_ne_top μ _⟩)
      (le_trans (μ.toOuterMeasure.mono hsub)
        (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) _ _))
  have hΦ0 : Φ initSt ≤ nR := by
    dsimp only [Φ, nR]; exact_mod_cast Finset.card_le_univ (actSet initSt)
  have hpow : (1 / 2 : ℝ) ^ K_piv * Φ initSt ≤ (1 / 2 : ℝ) ^ K_piv * nR :=
    mul_le_mul_of_nonneg_left hΦ0 (by positivity)
  have hcoeff :
      (K_piv : ℝ) * δ + (K_piv : ℝ) * (nR * δ) + nR * (K_piv : ℝ) ^ 2 * δ ≤
        ((K_piv : ℝ) + 1) ^ 2 * (nR + 1) * δ := by
    have hge : 0 ≤ (1 + (K_piv : ℝ) + (K_piv : ℝ) ^ 2 + nR + (K_piv : ℝ) * nR) * δ := by
      positivity
    linarith
  change (μ.toOuterMeasure (mapOut ⁻¹' badOut)).toReal ≤
    (1 / 2 : ℝ) ^ K_piv * nR + ((K_piv : ℝ) + 1) ^ 2 * (nR + 1) * δ
  linarith

end SmallDiamMaxProtocol

end Papers.arxiv_2303_16832
