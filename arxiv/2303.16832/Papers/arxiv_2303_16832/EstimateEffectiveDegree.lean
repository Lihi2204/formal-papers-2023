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

public import Papers.arxiv_2303_16832.RadioModel

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimating Effective Degree in Radio Networks (`EstimateEffectiveDegree`)

This module formalizes Algorithm `alg:EED` (`main.tex:486-494`) and Lemma `lem:EED`
(`main.tex:498-555`) of Peter Davies, *Uniting General-Graph and Geometric-Based Radio Networks
via Independence Number Parametrization* (`arXiv:2303.16832`).

## Main definitions

* `Papers.arxiv_2303_16832.EEDResult`: binary estimate (`low` / `high`) returned by
  `EstimateEffectiveDegree`.
* `Papers.arxiv_2303_16832.effectiveDegree`: effective degree `d_t(v) = ∑_{u ∈ N(v)} p_t(u)`
  for a desire-level assignment `x : V → Option ℝ` (`none` = removed, `some p` = live).
* `Papers.arxiv_2303_16832.eedProtocol`: synchronous ad-hoc radio protocol implementing
  Algorithm `alg:EED` in `L * T = O(log^2 n)` time-steps without collision detection.

## Main results

* `Papers.arxiv_2303_16832.eedProtocol_high_whp`: first part of Lemma `lem:EED`
  (`main.tex:498-500`), showing that if `d_t(v) ≥ 1`, then `EstimateEffectiveDegree` returns
  `high` for `v` with high probability.
* `Papers.arxiv_2303_16832.eedProtocol_low_whp`: second part of Lemma `lem:EED`
  (`main.tex:498-500`), showing that if `d_t(v) ≤ 0.01`, then `EstimateEffectiveDegree` returns
  `low` for `v` with high probability.
* `Papers.arxiv_2303_16832.eedProtocol_all_nodes_whp`: union-bound version across all nodes
  simultaneously, used in the Radio MIS analysis (`main.tex:582`).
-/

public section

namespace Papers.arxiv_2303_16832

open Finset MeasureTheory
open scoped ENNReal

/-- Binary output of `EstimateEffectiveDegree` (Algorithm `alg:EED`, `main.tex:486-494`). -/
inductive EEDResult where
  | low
  | high
  deriving DecidableEq

/-- Effective degree `d_t(v) = ∑_{u ∈ N(v)} p_t(u)` (`main.tex:461`) where removed nodes have
`x u = none` (contributing `0`) and live nodes have `x u = some p` (contributing `p`). -/
noncomputable def effectiveDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x : V → Option ℝ) (v : V) : ℝ := by
  classical
  exact ∑ u ∈ G.neighborFinset v, (x u).getD 0

theorem effectiveDegree_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Option ℝ) (v : V) :
    effectiveDegree G x v = ∑ u ∈ G.neighborFinset v, (x u).getD 0 := by
  classical
  unfold effectiveDegree
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborFinset]

/-- Local state of `EstimateEffectiveDegree` (Algorithm `alg:EED`, `main.tex:486-494`). -/
@[ext]
structure EEDState where
  /-- Node's fixed desire level during the call (`none` if removed from the graph). -/
  desire : Option ℝ
  /-- Number of transmissions heard so far in the current level `i`. -/
  curCount : ℕ
  /-- Whether some completed level `i` reached at least `T / 33` heard transmissions. -/
  isHigh : Bool

/-- Synchronous ad-hoc radio protocol for `EstimateEffectiveDegree` (Algorithm `alg:EED`,
`main.tex:486-494`) with `L` levels `i = 0, ..., L - 1` and `T` time-steps per level
(`L * T` total rounds). -/
noncomputable def eedProtocol (T : ℕ) :
    RadioProtocol (Option ℝ) EEDState Bool Unit EEDResult where
  init p := ⟨p, 0, false⟩
  coin r s :=
    match s.desire with
    | none => PMF.pure false
    | some p => bernoulliReal (p / (2 : ℝ) ^ (r / T))
  send _ s c := if c && s.desire.isSome then some () else none
  recv r s _ heard :=
    let cnt := s.curCount + if heard.isSome then 1 else 0
    if r % T + 1 = T then
      ⟨s.desire, 0, s.isHigh || decide (T ≤ 33 * cnt)⟩
    else
      ⟨s.desire, cnt, s.isHigh⟩
  output s := if s.isHigh then EEDResult.high else EEDResult.low

/-- Independent single-round transmission distribution at level `i` of `EstimateEffectiveDegree`. -/
private noncomputable def eedLevelRoundPMF {V : Type*} [Fintype V]
    (x : V → Option ℝ) (i : ℕ) : PMF (V → Bool) :=
  Cslib.Probability.PMF.pi fun u ↦
    match x u with
    | none => PMF.pure false
    | some p => bernoulliReal (p / (2 : ℝ) ^ i)

/-- Indicator of whether node `v` hears a transmission in a single coin draw `coins` under `x`. -/
private noncomputable def eedHearInd {V : Type*} (G : SimpleGraph V) (x : V → Option ℝ)
    (v : V) (coins : V → Bool) : ℕ :=
  if (radioDeliver G (fun u ↦ if coins u && (x u).isSome then some () else none) v).isSome
  then 1 else 0

/-- Exact product-law characterization of running `eedProtocol T` for `k * T` rounds:
for every node `v`, `isHigh` is `true` iff at least one level `i < k` accumulates at least
`T / 33` heard transmissions across `T` independent draws from `eedLevelRoundPMF x i`. -/
private theorem eedProtocol_runState_mul_eq_pi {V : Type*} [Fintype V]
    (G : SimpleGraph V) (x : V → Option ℝ) (T : ℕ) (hT : 0 < T) (k : ℕ) :
    (eedProtocol T).runState G x (k * T) =
      (Cslib.Probability.PMF.pi fun i : Fin k ↦
        Cslib.Probability.PMF.pi fun _ : Fin T ↦ eedLevelRoundPMF x i.1).map
      fun draws v ↦
        ⟨x v, 0, (Finset.univ : Finset (Fin k)).toList.any fun i ↦
          decide (T ≤ 33 * ∑ s : Fin T, eedHearInd G x v (draws i s))⟩ := by
  classical
  -- First show how running `s` steps inside level `k` (`k * T + s`, `0 ≤ s < T`) evolves from
  -- a clean state `cfg0` with `curCount = 0` and `desire = x`.
  have hlevel : ∀ (level : ℕ) (cfg0 : V → EEDState),
      (∀ v, (cfg0 v).desire = x v) → (∀ v, (cfg0 v).curCount = 0) →
      ∀ s : ℕ, s ≤ T →
        (Nat.rec (PMF.pure cfg0)
          (fun j acc ↦ acc.bind ((eedProtocol T).step G (level * T + j))) s) =
        (Cslib.Probability.PMF.pi fun _ : Fin s ↦ eedLevelRoundPMF x level).map
          fun draws v ↦
            if s = T then
              ⟨x v, 0, (cfg0 v).isHigh ||
                decide (T ≤ 33 * ∑ j : Fin s, eedHearInd G x v (draws j))⟩
            else
              ⟨x v, ∑ j : Fin s, eedHearInd G x v (draws j), (cfg0 v).isHigh⟩ := by
    intro level cfg0 hdes hcnt s
    induction s with
    | zero =>
      intro _
      have h0T : (0 : ℕ) ≠ T := by omega
      simp only [h0T, ↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty]
      have hpi : Cslib.Probability.PMF.pi (fun _ : Fin 0 ↦ eedLevelRoundPMF x level) =
          PMF.pure Fin.elim0 := by
        ext f
        simp [Cslib.Probability.PMF.pi_apply, Subsingleton.elim f Fin.elim0]
      rw [hpi, PMF.pure_map]
      change PMF.pure cfg0 = PMF.pure fun v ↦ ⟨x v, 0, (cfg0 v).isHigh⟩
      congr 1
      funext v
      exact EEDState.ext (hdes v) (hcnt v) rfl
    | succ s ih =>
      intro hsT
      have hs_lt : s < T := Nat.lt_of_succ_le hsT
      have hs_ne : s ≠ T := ne_of_lt hs_lt
      have hdiv : (level * T + s) / T = level := by
        rw [Nat.add_div_of_dvd_right (Nat.dvd_mul_left T level),
          Nat.mul_div_cancel level hT, Nat.div_eq_of_lt hs_lt, add_zero]
      have hmod : (level * T + s) % T = s := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hs_lt]
      simp only [ih (Nat.le_of_lt hs_lt), hs_ne, ↓reduceIte, PMF.bind_map]
      -- Combine the product on `Fin s` with one more independent draw for step `s`.
      have hstep_eq : ∀ draws : Fin s → V → Bool,
          (eedProtocol T).step G (level * T + s)
            (fun v ↦ ⟨x v, ∑ j : Fin s, eedHearInd G x v (draws j), (cfg0 v).isHigh⟩) =
          (eedLevelRoundPMF x level).map fun last v ↦
            if s + 1 = T then
              ⟨x v, 0, (cfg0 v).isHigh ||
                decide (T ≤ 33 * ((∑ j : Fin s, eedHearInd G x v (draws j)) +
                  eedHearInd G x v last))⟩
            else
              ⟨x v, (∑ j : Fin s, eedHearInd G x v (draws j)) + eedHearInd G x v last,
                (cfg0 v).isHigh⟩ := by
        intro draws
        rw [RadioProtocol.step_eq_map_pi]
        have hcoin :
            (Cslib.Probability.PMF.pi fun v ↦
              (eedProtocol T).coin (level * T + s)
                ⟨x v, ∑ j : Fin s, eedHearInd G x v (draws j), (cfg0 v).isHigh⟩) =
            eedLevelRoundPMF x level := by
          unfold eedLevelRoundPMF
          congr 1
          funext v
          simp only [eedProtocol, hdiv]
        rw [hcoin]
        congr 1
        funext last
        funext v
        simp only [eedProtocol, hmod, eedHearInd]
        split_ifs <;> rfl
      simp_rw [Function.comp_def, hstep_eq]
      have hpi_snoc :
          Cslib.Probability.PMF.pi (fun _ : Fin (s + 1) ↦ eedLevelRoundPMF x level) =
          (Cslib.Probability.PMF.pi (fun _ : Fin s ↦ eedLevelRoundPMF x level)).bind
            fun init ↦ (eedLevelRoundPMF x level).map
              fun last ↦ Fin.snoc (α := fun _ ↦ V → Bool) init last := by
        ext f
        simp only [Cslib.Probability.PMF.pi_apply, PMF.bind_apply, PMF.map_apply]
        rw [Fin.prod_univ_castSucc]
        symm
        rw [tsum_eq_single (fun i : Fin s ↦ f i.castSucc)]
        · congr 1
          rw [tsum_eq_single (f (Fin.last s))]
          · have hsn : f = Fin.snoc (α := fun _ ↦ V → Bool)
                (fun i : Fin s ↦ f i.castSucc) (f (Fin.last s)) := by
              funext j
              refine Fin.lastCases ?_ (fun i ↦ ?_) j
              · simp [Fin.snoc_last]
              · simp [Fin.snoc_castSucc]
            exact ite_eq_left hsn
          · intro last hne
            refine ite_eq_right fun h ↦ ?_
            have : f (Fin.last s) = last := by
              have := congrArg (fun g ↦ g (Fin.last s)) h
              simpa [Fin.snoc_last] using this
            exact (hne this.symm).elim
        · intro init hne
          refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun last ↦ ite_eq_right fun h ↦ ?_)
          have : init = fun i : Fin s ↦ f i.castSucc := by
            funext i
            have := congrArg (fun g ↦ g i.castSucc) h
            simpa [Fin.snoc_castSucc] using this.symm
          exact (hne this).elim
      rw [hpi_snoc, PMF.map_bind]
      congr 1
      funext init
      rw [PMF.map_comp]
      congr 1
      funext last
      funext v
      simp only [Function.comp_def, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  -- Now prove the main claim by induction on `k`.
  have hrun_add : ∀ a b : ℕ,
      (eedProtocol T).runState G x (a + b) =
        ((eedProtocol T).runState G x a).bind fun cfg0 ↦
          Nat.rec (PMF.pure cfg0) (fun j acc ↦ acc.bind ((eedProtocol T).step G (a + j))) b := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 by omega, RadioProtocol.runState_succ, ih, PMF.bind_bind]
  induction k with
  | zero =>
    simp only [zero_mul, RadioProtocol.runState_zero, Finset.univ_eq_empty, Finset.toList_empty,
      List.any_nil]
    have hpi :
        Cslib.Probability.PMF.pi (fun i : Fin 0 ↦
          Cslib.Probability.PMF.pi fun _ : Fin T ↦ eedLevelRoundPMF x i.1) =
        PMF.pure Fin.elim0 := by
      ext f
      simp [Cslib.Probability.PMF.pi_apply, Subsingleton.elim f Fin.elim0]
    rw [hpi, PMF.pure_map]
    rfl
  | succ k ih =>
    rw [show (k + 1) * T = k * T + T by ring, hrun_add (k * T) T, ih, PMF.bind_map]
    have hstep_k : ∀ draws : (i : Fin k) → Fin T → V → Bool,
        Nat.rec
          (PMF.pure fun v ↦
            ⟨x v, 0, (Finset.univ : Finset (Fin k)).toList.any fun i ↦
              decide (T ≤ 33 * ∑ s : Fin T, eedHearInd G x v (draws i s))⟩)
          (fun j acc ↦ acc.bind ((eedProtocol T).step G (k * T + j))) T =
        (Cslib.Probability.PMF.pi fun _ : Fin T ↦ eedLevelRoundPMF x k).map
          fun last v ↦
            ⟨x v, 0,
              ((Finset.univ : Finset (Fin k)).toList.any fun i ↦
                decide (T ≤ 33 * ∑ s : Fin T, eedHearInd G x v (draws i s))) ||
              decide (T ≤ 33 * ∑ s : Fin T, eedHearInd G x v (last s))⟩ := by
      intro draws
      simpa using hlevel k _ (fun _ ↦ rfl) (fun _ ↦ rfl) T le_rfl
    simp_rw [Function.comp_def, hstep_k]
    -- Split `pi` on `Fin (k + 1)` into `Fin k` and `Fin.last k`.
    have hpi_k :
        Cslib.Probability.PMF.pi (fun i : Fin (k + 1) ↦
          Cslib.Probability.PMF.pi fun _ : Fin T ↦ eedLevelRoundPMF x i.1) =
        (Cslib.Probability.PMF.pi (fun i : Fin k ↦
          Cslib.Probability.PMF.pi fun _ : Fin T ↦ eedLevelRoundPMF x i.1)).bind
          fun init ↦
            (Cslib.Probability.PMF.pi fun _ : Fin T ↦ eedLevelRoundPMF x k).map
              fun last ↦ Fin.snoc (α := fun _ ↦ Fin T → V → Bool) init last := by
      ext f
      simp only [Cslib.Probability.PMF.pi_apply, PMF.bind_apply, PMF.map_apply]
      rw [Fin.prod_univ_castSucc]
      symm
      rw [tsum_eq_single (fun i : Fin k ↦ f i.castSucc)]
      · congr 1
        rw [tsum_eq_single (f (Fin.last k))]
        · have hsn : f = Fin.snoc (α := fun _ ↦ Fin T → V → Bool)
              (fun i : Fin k ↦ f i.castSucc) (f (Fin.last k)) := by
            funext j
            refine Fin.lastCases ?_ (fun i ↦ ?_) j
            · simp [Fin.snoc_last]
            · simp [Fin.snoc_castSucc]
          rw [ite_eq_left hsn]
          rfl
        · intro last hne
          refine ite_eq_right fun h ↦ ?_
          have : f (Fin.last k) = last := by
            have := congrArg (fun g ↦ g (Fin.last k)) h
            simpa [Fin.snoc_last] using this
          exact (hne this.symm).elim
      · intro init hne
        refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun last ↦ ite_eq_right fun h ↦ ?_)
        have : init = fun i : Fin k ↦ f i.castSucc := by
          funext i
          have := congrArg (fun g ↦ g i.castSucc) h
          simpa [Fin.snoc_castSucc] using this.symm
        exact (hne this).elim
    rw [hpi_k, PMF.map_bind]
    congr 1
    funext init
    rw [PMF.map_comp]
    congr 1
    funext last
    funext v
    simp only [Function.comp_def]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, List.any_eq_true, Finset.mem_toList, Finset.mem_univ, true_and,
      decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · exact ⟨i.castSucc, by simpa [Fin.snoc_castSucc] using hi⟩
      · exact ⟨Fin.last k, by simpa [Fin.snoc_last] using hlast⟩
    · rintro ⟨j, hj⟩
      refine Fin.lastCases ?_ (fun i ↦ ?_) j hj
      · intro hlast; exact Or.inr (by simpa [Fin.snoc_last] using hlast)
      · intro hi; exact Or.inl ⟨i, by simpa [Fin.snoc_castSucc] using hi⟩

/-- Exact single-step expectation of `eedHearInd` under `eedLevelRoundPMF x i` equals the
Bernoulli hearing probability for `p_i u = (x u).getD 0 / 2^i`. -/
private theorem eedLevelRoundPMF_hear_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V → Option ℝ) (i : ℕ) (v : V) :
    (∑ coins : V → Bool, (eedLevelRoundPMF x i coins).toReal * (eedHearInd G x v coins : ℝ)) =
      ((Cslib.Probability.PMF.pi fun u ↦ bernoulliReal ((x u).getD 0 / (2 : ℝ) ^ i)).toOuterMeasure
        {coins | (radioDeliver G (fun u ↦ if coins u then some () else none) v).isSome}).toReal
      := by
  classical
  let p : V → ℝ := fun u ↦ (x u).getD 0 / (2 : ℝ) ^ i
  have hpmf_eq : eedLevelRoundPMF x i =
      Cslib.Probability.PMF.pi fun u ↦ bernoulliReal (p u) := by
    unfold eedLevelRoundPMF
    congr 1
    funext u
    cases hxu : x u with
    | none =>
      simp only [p, hxu, Option.getD_none, zero_div]
      ext b
      cases b
      · simp [bernoulliReal_false le_rfl zero_le_one]
      · simp [bernoulliReal_true le_rfl zero_le_one]
    | some pv =>
      simp [p, hxu]
  change (∑ coins : V → Bool,
      (eedLevelRoundPMF x i coins).toReal * (eedHearInd G x v coins : ℝ)) =
    ((Cslib.Probability.PMF.pi fun u ↦ bernoulliReal (p u)).toOuterMeasure
      {coins | (radioDeliver G (fun u ↦ if coins u then some () else none) v).isSome}).toReal
  rw [hpmf_eq, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  refine Finset.sum_congr rfl fun coins _ ↦ ?_
  by_cases hmem : coins ∈ (Cslib.Probability.PMF.pi fun u ↦ bernoulliReal (p u)).support
  · have hsupp : ∀ u, coins u = true → (x u).isSome := by
      intro u hcu
      have hmu := (Cslib.Probability.PMF.mem_support_pi_iff _ coins).mp hmem u
      by_contra hnone
      have hxnone : x u = none := Option.not_isSome_iff_eq_none.mp hnone
      have hpu : p u = 0 := by simp [p, hxnone]
      rw [PMF.mem_support_iff, hcu, hpu, bernoulliReal_true le_rfl zero_le_one] at hmu
      simp at hmu
    have htx : (fun u ↦ if (coins u && (x u).isSome) = true then some () else none) =
        (fun u ↦ if coins u = true then some () else none) := by
      funext u
      cases hcu : coins u with
      | false => simp
      | true => simp [hsupp u hcu]
    simp only [eedHearInd, htx, Set.mem_ofPred_eq]
    by_cases hdel : (radioDeliver G (fun u ↦ if coins u = true then some () else none) v).isSome
    · simp [hdel]
    · simp [hdel]
  · have hz : (Cslib.Probability.PMF.pi fun u ↦ bernoulliReal (p u)) coins = 0 := by
      simpa [PMF.mem_support_iff] using hmem
    simp [hz]

/-- **Lemma `lem:EED` (Part 1, `main.tex:498-500`)**: if `d_t(v) ≥ 1`, then
`EstimateEffectiveDegree` returns `EEDResult.high` for `v` with high probability
(failure probability `≤ exp (-T / 69696)`, which is `≤ n ^ (-c)` when `T ≥ 69696 * c * log n`). -/
theorem eedProtocol_high_whp {V : Type*} [Fintype V]
    (G : SimpleGraph V) (x : V → Option ℝ)
    (hx0 : ∀ u p, x u = some p → 0 ≤ p)
    (hx1 : ∀ u p, x u = some p → p ≤ 1 / 2)
    (L T : ℕ) (hT : 0 < T) (hL : Fintype.card V ≤ 2 ^ L)
    (v : V) (hd : 1 ≤ effectiveDegree G x v) :
    (((eedProtocol T).run G x (L * T)).toOuterMeasure {out | out v ≠ EEDResult.high}).toReal ≤
      Real.exp (-(T : ℝ) / 69696) := by
  classical
  -- Choose `j = Nat.log 2 ⌊d_t(v)⌋₊` so `2^j ≤ d_t(v) < 2^(j+1)` and `j < L`.
  have hd_le_card : effectiveDegree G x v ≤ (Fintype.card V : ℝ) / 2 := by
    rw [effectiveDegree_eq_sum]
    calc ∑ u ∈ G.neighborFinset v, (x u).getD 0
        ≤ ∑ _u ∈ G.neighborFinset v, (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          cases hxu : x u with
          | none => simp
          | some pv => simpa using hx1 u pv hxu
      _ = ((G.neighborFinset v).card : ℝ) * (1 / 2) := by simp [nsmul_eq_mul]
      _ ≤ (Fintype.card V : ℝ) * (1 / 2) := by
          gcongr; exact_mod_cast Finset.card_le_univ _
      _ = (Fintype.card V : ℝ) / 2 := by ring
  let dNat : ℕ := Nat.floor (effectiveDegree G x v)
  have hdNat_ge1 : 1 ≤ dNat := Nat.le_floor (by exact_mod_cast hd)
  let j : ℕ := Nat.log 2 dNat
  have hj_lt : j < L := by
    have hpow_le : 2 ^ j ≤ dNat := Nat.pow_log_le_self 2 (by omega)
    have hdNat_le : (dNat : ℝ) ≤ effectiveDegree G x v := Nat.floor_le (by linarith)
    have h2j_lt : (2 : ℝ) ^ j < (Fintype.card V : ℝ) := by
      have : (2 : ℝ) ^ j ≤ (Fintype.card V : ℝ) / 2 := by
        calc (2 : ℝ) ^ j ≤ (dNat : ℝ) := by exact_mod_cast hpow_le
          _ ≤ effectiveDegree G x v := hdNat_le
          _ ≤ (Fintype.card V : ℝ) / 2 := hd_le_card
      have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
      linarith
    have h2j_lt_nat : 2 ^ j < Fintype.card V := by exact_mod_cast h2j_lt
    have h2j_lt_2L : 2 ^ j < 2 ^ L := lt_of_lt_of_le h2j_lt_nat hL
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2j_lt_2L
  -- Lower bound the single-step hearing probability `q_j(v) ≥ 1 / 32`.
  have hq_ge : (1 / 32 : ℝ) ≤
      ∑ coins : V → Bool, (eedLevelRoundPMF x j coins).toReal * (eedHearInd G x v coins : ℝ) := by
    rw [eedLevelRoundPMF_hear_eq G x j v]
    let p : V → ℝ := fun u ↦ (x u).getD 0 / (2 : ℝ) ^ j
    have hp0 : ∀ u, 0 ≤ p u := fun u ↦ by
      dsimp [p]
      cases hxu : x u with
      | none => simp
      | some pv => exact div_nonneg (hx0 u pv hxu) (by positivity)
    have hp1 : ∀ u, p u ≤ 1 / 2 := fun u ↦ by
      dsimp [p]
      cases hxu : x u with
      | none => simp
      | some pv =>
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        calc pv / (2 : ℝ) ^ j ≤ pv / 1 := div_le_div_of_nonneg_left (hx0 u pv hxu) zero_lt_one h1
          _ = pv := div_one _
          _ ≤ 1 / 2 := hx1 u pv hxu
    have hsum_eq : ∑ u ∈ G.neighborFinset v, p u = effectiveDegree G x v / (2 : ℝ) ^ j := by
      rw [effectiveDegree_eq_sum, Finset.sum_div]
    have hge := prob_radioDeliver_isSome_bernoulli_ge G p hp0 hp1 (fun _ ↦ ()) v
    rw [hsum_eq] at hge
    have hlo : (1 : ℝ) ≤ effectiveDegree G x v / (2 : ℝ) ^ j := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (2 : ℝ) ^ j ≤ (dNat : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h2 : (dNat : ℝ) ≤ effectiveDegree G x v := Nat.floor_le (by linarith)
      linarith
    have hhi : effectiveDegree G x v / (2 : ℝ) ^ j ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : dNat < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) dNat
      have h2 : dNat + 1 ≤ 2 ^ (j + 1) := h1
      have h3 : effectiveDegree G x v < (dNat : ℝ) + 1 := Nat.lt_floor_add_one _
      have h4 : (dNat : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast h2
      have h5 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ']
      linarith
    have h4pow : (1 / 16 : ℝ) ≤ (4 : ℝ) ^ (-(effectiveDegree G x v / (2 : ℝ) ^ j)) := by
      have h1 : (4 : ℝ) ^ (-(2 : ℝ)) ≤ (4 : ℝ) ^ (-(effectiveDegree G x v / (2 : ℝ) ^ j)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (4 : ℝ) ^ (-(2 : ℝ)) = 1 / 16 := by norm_num
      exact h2 ▸ h1
    have h32 : (1 / 32 : ℝ) ≤ (1 / 2 : ℝ) * (effectiveDegree G x v / (2 : ℝ) ^ j) *
        (4 : ℝ) ^ (-(effectiveDegree G x v / (2 : ℝ) ^ j)) := by
      calc (1 / 32 : ℝ) = (1 / 2) * 1 * (1 / 16) := by norm_num
        _ ≤ (1 / 2) * (effectiveDegree G x v / (2 : ℝ) ^ j) *
              (4 : ℝ) ^ (-(effectiveDegree G x v / (2 : ℝ) ^ j)) := by
            have hmul : (1 / 2 : ℝ) * 1 ≤ (1 / 2) * (effectiveDegree G x v / (2 : ℝ) ^ j) := by
              linarith
            exact mul_le_mul hmul h4pow (by norm_num) (by positivity)
    exact h32.trans hge
  -- Reduce the protocol failure event to level `j` getting `< T / 33` heard transmissions.
  rw [RadioProtocol.run_eq_map_runState, eedProtocol_runState_mul_eq_pi G x T hT L, PMF.map_comp,
    PMF.toOuterMeasure_map_apply]
  let P_all := Cslib.Probability.PMF.pi fun i : Fin L ↦
    Cslib.Probability.PMF.pi fun _ : Fin T ↦ eedLevelRoundPMF x i.1
  let P_j := Cslib.Probability.PMF.pi fun _ : Fin T ↦ eedLevelRoundPMF x j
  have hsub_j :
      (P_all.toOuterMeasure
        (((fun (cfg : V → EEDState) v ↦ (eedProtocol T).output (cfg v)) ∘
          fun (draws : (i : Fin L) → Fin T → V → Bool) v ↦
            EEDState.mk (x v) 0 ((Finset.univ : Finset (Fin L)).toList.any fun i ↦
              decide (T ≤ 33 * ∑ s : Fin T, eedHearInd G x v (draws i s)))) ⁻¹'
          {out | out v ≠ EEDResult.high})).toReal ≤
      (P_j.toOuterMeasure
        {draws | ∑ s : Fin T, (eedHearInd G x v (draws s) : ℝ) ≤
          (1 - 1 / 33 : ℝ) * ((T : ℝ) / 32)}).toReal := by
    have hmarg : P_all.map (fun draws ↦ draws (⟨j, hj_lt⟩ : Fin L)) = P_j :=
      Cslib.Probability.PMF.pi_map_eval _ (⟨j, hj_lt⟩ : Fin L)
    rw [← hmarg, PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
    apply OuterMeasure.mono
    intro draws hbad
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_def, eedProtocol] at hbad ⊢
    have hnot : ¬ (T ≤ 33 * ∑ s : Fin T, eedHearInd G x v (draws ⟨j, hj_lt⟩ s)) := by
      intro hge
      have hany : ((Finset.univ : Finset (Fin L)).toList.any fun i ↦
          decide (T ≤ 33 * ∑ s : Fin T, eedHearInd G x v (draws i s))) = true := by
        rw [List.any_eq_true]
        exact ⟨⟨j, hj_lt⟩, Finset.mem_toList.mpr (Finset.mem_univ _), decide_eq_true hge⟩
      simp [hany] at hbad
    have hlt_nat : 33 * ∑ s : Fin T, eedHearInd G x v (draws ⟨j, hj_lt⟩ s) < T := by omega
    have hlt_real : (33 : ℝ) * ∑ s : Fin T, (eedHearInd G x v (draws ⟨j, hj_lt⟩ s) : ℝ) ≤ (T : ℝ)
        := by
      have : ((33 * ∑ s : Fin T, eedHearInd G x v (draws ⟨j, hj_lt⟩ s) : ℕ) : ℝ) ≤ (T : ℝ) := by
        exact_mod_cast le_of_lt hlt_nat
      simpa [Nat.cast_mul, Nat.cast_sum] using this
    linarith
  -- Apply the multiplicative Chernoff lower-tail bound from `CslibFrontier.Probability.Chernoff`.
  have hchernoff :
      (P_j.toOuterMeasure
        {draws | ∑ s : Fin T, (eedHearInd G x v (draws s) : ℝ) ≤
          (1 - 1 / 33 : ℝ) * ((T : ℝ) / 32)}).toReal ≤
      Real.exp (-((1 / 33 : ℝ) ^ 2 * ((T : ℝ) / 32) / 2)) := by
    apply Cslib.Probability.PMF.pi_sum_le_one_sub_mul
      (fun _ : Fin T ↦ eedLevelRoundPMF x j)
      (fun _ coins ↦ (eedHearInd G x v coins : ℝ))
    · intro _ coins _
      simp only [eedHearInd, Set.mem_Icc]
      split_ifs <;> norm_num
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left hq_ge (Nat.cast_nonneg (α := ℝ) T)]
    · norm_num
  have hconst : -((1 / 33 : ℝ) ^ 2 * ((T : ℝ) / 32) / 2) = -(T : ℝ) / 69696 := by ring
  rw [hconst] at hchernoff
  exact hsub_j.trans hchernoff

/-- **Lemma `lem:EED` (Part 2, `main.tex:498-500`)**: if `d_t(v) ≤ 0.01`, then
`EstimateEffectiveDegree` returns `EEDResult.low` for `v` with high probability
(failure probability at most `L * exp (-289 * T / 163350)`). -/
theorem eedProtocol_low_whp {V : Type*} [Fintype V]
    (G : SimpleGraph V) (x : V → Option ℝ)
    (hx0 : ∀ u p, x u = some p → 0 ≤ p)
    (hx1 : ∀ u p, x u = some p → p ≤ 1 / 2)
    (L T : ℕ) (hT : 0 < T)
    (v : V) (hd : effectiveDegree G x v ≤ 1 / 100) :
    (((eedProtocol T).run G x (L * T)).toOuterMeasure {out | out v ≠ EEDResult.low}).toReal ≤
      (L : ℝ) * Real.exp (-(289 * (T : ℝ) / 163350)) := by
  classical
  rw [RadioProtocol.run_eq_map_runState, eedProtocol_runState_mul_eq_pi G x T hT L, PMF.map_comp,
    PMF.toOuterMeasure_map_apply]
  let P_all := Cslib.Probability.PMF.pi fun i : Fin L ↦
    Cslib.Probability.PMF.pi fun _ : Fin T ↦ eedLevelRoundPMF x i.1
  let B (i : Fin L) : Set ((i : Fin L) → Fin T → V → Bool) :=
    {draws | (1 + 17 / 33 : ℝ) * ((T : ℝ) / 50) ≤
      ∑ s : Fin T, (eedHearInd G x v (draws i s) : ℝ)}
  have hsub :
      (((fun (cfg : V → EEDState) v ↦ (eedProtocol T).output (cfg v)) ∘
        fun (draws : (i : Fin L) → Fin T → V → Bool) v ↦
          EEDState.mk (x v) 0 ((Finset.univ : Finset (Fin L)).toList.any fun i ↦
            decide (T ≤ 33 * ∑ s : Fin T, eedHearInd G x v (draws i s)))) ⁻¹'
        {out | out v ≠ EEDResult.low}) ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin L)), B i := by
    intro draws hbad
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_def, eedProtocol] at hbad
    have hany : ((Finset.univ : Finset (Fin L)).toList.any fun i ↦
        decide (T ≤ 33 * ∑ s : Fin T, eedHearInd G x v (draws i s))) = true := by
      cases h : ((Finset.univ : Finset (Fin L)).toList.any fun i ↦
          decide (T ≤ 33 * ∑ s : Fin T, eedHearInd G x v (draws i s))) with
      | true => rfl
      | false => simp [h] at hbad
    rw [List.any_eq_true] at hany
    rcases hany with ⟨i, _, hi⟩
    rw [decide_eq_true_eq] at hi
    simp only [Set.mem_iUnion₂, Finset.mem_univ, B, Set.mem_ofPred_eq]
    refine ⟨i, trivial, ?_⟩
    have hreal : (T : ℝ) ≤ 33 * ∑ s : Fin T, (eedHearInd G x v (draws i s) : ℝ) := by
      have : (T : ℝ) ≤ ((33 * ∑ s : Fin T, eedHearInd G x v (draws i s) : ℕ) : ℝ) := by
        exact_mod_cast hi
      simpa [Nat.cast_mul, Nat.cast_sum] using this
    linarith
  have hmono :
      (P_all.toOuterMeasure _).toReal ≤
        (P_all.toOuterMeasure (⋃ i ∈ (Finset.univ : Finset (Fin L)), B i)).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (OuterMeasure.mono _ hsub)
  have hunion := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le P_all Finset.univ B
  have hlevel_le : ∀ i : Fin L,
      (P_all.toOuterMeasure (B i)).toReal ≤ Real.exp (-(289 * (T : ℝ) / 163350)) := by
    intro i
    let P_i := Cslib.Probability.PMF.pi fun _ : Fin T ↦ eedLevelRoundPMF x i.1
    have hmarg : P_all.map (fun draws ↦ draws i) = P_i :=
      Cslib.Probability.PMF.pi_map_eval _ i
    have hEq : P_all.toOuterMeasure (B i) =
        P_i.toOuterMeasure {d | (1 + 17 / 33 : ℝ) * ((T : ℝ) / 50) ≤
          ∑ s : Fin T, (eedHearInd G x v (d s) : ℝ)} := by
      rw [← hmarg, PMF.toOuterMeasure_map_apply]
      rfl
    rw [hEq]
    have hq_le :
        (∑ coins : V → Bool, (eedLevelRoundPMF x i.1 coins).toReal *
          (eedHearInd G x v coins : ℝ)) ≤ 1 / 50 := by
      rw [eedLevelRoundPMF_hear_eq G x i.1 v]
      let p : V → ℝ := fun u ↦ (x u).getD 0 / (2 : ℝ) ^ i.1
      have hp0 : ∀ u, 0 ≤ p u := fun u ↦ by
        dsimp [p]
        cases hxu : x u with
        | none => simp
        | some pv => exact div_nonneg (hx0 u pv hxu) (by positivity)
      have hp1 : ∀ u, p u ≤ 1 := fun u ↦ by
        dsimp [p]
        cases hxu : x u with
        | none => simp
        | some pv =>
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ i.1 := one_le_pow₀ (by norm_num)
          calc pv / (2 : ℝ) ^ i.1 ≤ pv / 1 :=
                div_le_div_of_nonneg_left (hx0 u pv hxu) zero_lt_one h1
            _ = pv := div_one _
            _ ≤ 1 := by linarith [hx1 u pv hxu]
      have hle := prob_radioDeliver_isSome_bernoulli_le G p hp0 hp1 (fun _ ↦ ()) v
      have hsum_eq : ∑ u ∈ G.neighborFinset v, p u = effectiveDegree G x v / (2 : ℝ) ^ i.1 := by
        rw [effectiveDegree_eq_sum, Finset.sum_div]
      rw [hsum_eq] at hle
      have hdiv_le : effectiveDegree G x v / (2 : ℝ) ^ i.1 ≤ effectiveDegree G x v := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ i.1 := one_le_pow₀ (by norm_num)
        have hnn : 0 ≤ effectiveDegree G x v := by
          rw [effectiveDegree_eq_sum]
          refine Finset.sum_nonneg fun u _ ↦ ?_
          cases hxu : x u with
          | none => simp
          | some pv => simpa using hx0 u pv hxu
        exact div_le_self hnn h1
      linarith
    have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
      (fun _ : Fin T ↦ eedLevelRoundPMF x i.1)
      (fun _ coins ↦ (eedHearInd G x v coins : ℝ))
      (fun _ coins _ ↦ by simp only [eedHearInd, Set.mem_Icc]; split_ifs <;> norm_num)
      (μ := (T : ℝ) / 50) (δ := 17 / 33)
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left hq_le (Nat.cast_nonneg (α := ℝ) T)])
      (by norm_num) (by norm_num)
    have hconst : -((17 / 33 : ℝ) ^ 2 * ((T : ℝ) / 50) / 3) = -(289 * (T : ℝ) / 163350) := by ring
    rw [hconst] at hch
    exact hch
  calc (P_all.toOuterMeasure _).toReal
      ≤ (P_all.toOuterMeasure (⋃ i ∈ (Finset.univ : Finset (Fin L)), B i)).toReal := hmono
    _ ≤ ∑ i : Fin L, (P_all.toOuterMeasure (B i)).toReal := hunion
    _ ≤ ∑ _i : Fin L, Real.exp (-(289 * (T : ℝ) / 163350)) :=
        Finset.sum_le_sum fun i _ ↦ hlevel_le i
    _ = (L : ℝ) * Real.exp (-(289 * (T : ℝ) / 163350)) := by simp [nsmul_eq_mul]

/-- Predicate asserting that an `EstimateEffectiveDegree` output vector `out : V → EEDResult`
satisfies the specification of Lemma `lem:EED` (`main.tex:498-500`) at every vertex `v`:
`d_t(v) ≥ 1 → out v = high` and `d_t(v) ≤ 0.01 → out v = low`. -/
def EEDSpec {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V → Option ℝ)
    (out : V → EEDResult) : Prop :=
  ∀ v : V,
    (1 ≤ effectiveDegree G x v → out v = EEDResult.high) ∧
    (effectiveDegree G x v ≤ 1 / 100 → out v = EEDResult.low)

theorem EEDSpec.high {V : Type*} [Fintype V] {G : SimpleGraph V} {x : V → Option ℝ}
    {out : V → EEDResult} (h : EEDSpec G x out) {v : V} (hd : 1 ≤ effectiveDegree G x v) :
    out v = EEDResult.high :=
  (h v).1 hd

theorem EEDSpec.low {V : Type*} [Fintype V] {G : SimpleGraph V} {x : V → Option ℝ}
    {out : V → EEDResult} (h : EEDSpec G x out) {v : V} (hd : effectiveDegree G x v ≤ 1 / 100) :
    out v = EEDResult.low :=
  (h v).2 hd

/-- Simultaneous high-probability correctness of `EstimateEffectiveDegree` across all `n` nodes
(`main.tex:582`): for `n ≥ 2`, `2^L ≥ n`, `L ≤ n`, and `T ≥ 69696 * (c + 2) * log n`,
`eedProtocol T` satisfies `EEDSpec G x` at every node simultaneously with probability at least
`1 - n ^ (-c)`. -/
theorem eedProtocol_all_nodes_whp {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) (c : ℕ)
    (x : V → Option ℝ)
    (hx0 : ∀ u p, x u = some p → 0 ≤ p)
    (hx1 : ∀ u p, x u = some p → p ≤ 1 / 2)
    (L T : ℕ) (hT : 0 < T) (hL : Fintype.card V ≤ 2 ^ L) (hL_le : L ≤ Fintype.card V)
    (hT_ge : 69696 * ((c : ℝ) + 2) * Real.log (Fintype.card V) ≤ (T : ℝ)) :
    (((eedProtocol T).run G x (L * T)).toOuterMeasure {out | ¬ EEDSpec G x out}).toReal ≤
      (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
  classical
  let μ := (eedProtocol T).run G x (L * T)
  let badV (v : V) : Set (V → EEDResult) :=
    {out | (1 ≤ effectiveDegree G x v ∧ out v ≠ EEDResult.high) ∨
           (effectiveDegree G x v ≤ 1 / 100 ∧ out v ≠ EEDResult.low)}
  have hsub : {out | ¬ EEDSpec G x out} ⊆ ⋃ v ∈ (Finset.univ : Finset V), badV v := by
    intro out hout
    simp only [Set.mem_ofPred_eq, EEDSpec, not_forall, not_and_or] at hout
    rcases hout with ⟨v, hv⟩
    simp only [Set.mem_iUnion, Finset.mem_univ, badV, Set.mem_ofPred_eq]
    refine ⟨v, trivial, ?_⟩
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hlog_pos : 0 < Real.log (Fintype.card V) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card V))
  have hv_le : ∀ v : V,
      (μ.toOuterMeasure (badV v)).toReal ≤ (Fintype.card V : ℝ) ^ (-((c : ℝ) + 1)) := by
    intro v
    by_cases h1 : 1 ≤ effectiveDegree G x v
    · have hbad_eq : badV v = {out | out v ≠ EEDResult.high} := by
        ext out
        simp only [badV, Set.mem_ofPred_eq, h1, true_and, or_iff_left_iff_imp]
        intro h2; linarith
      rw [hbad_eq]
      have hhi := eedProtocol_high_whp G x hx0 hx1 L T hT hL v h1
      have hexp : Real.exp (-(T : ℝ) / 69696) ≤ (Fintype.card V : ℝ) ^ (-((c : ℝ) + 1)) := by
        rw [Real.rpow_def_of_pos hn_pos]
        apply Real.exp_le_exp.mpr
        nlinarith
      exact hhi.trans hexp
    · by_cases h2 : effectiveDegree G x v ≤ 1 / 100
      · have hbad_eq : badV v = {out | out v ≠ EEDResult.low} := by
          ext out
          simp only [badV, Set.mem_ofPred_eq, h1, false_and, false_or, h2, true_and]
        rw [hbad_eq]
        have hlo := eedProtocol_low_whp G x hx0 hx1 L T hT v h2
        have hexp : (L : ℝ) * Real.exp (-(289 * (T : ℝ) / 163350)) ≤
            (Fintype.card V : ℝ) ^ (-((c : ℝ) + 1)) := by
          have hT2 : Real.exp (-(289 * (T : ℝ) / 163350)) ≤
              (Fintype.card V : ℝ) ^ (-((c : ℝ) + 2)) := by
            rw [Real.rpow_def_of_pos hn_pos]
            apply Real.exp_le_exp.mpr
            nlinarith
          have hL_real : (L : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hL_le
          calc (L : ℝ) * Real.exp (-(289 * (T : ℝ) / 163350))
              ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ (-((c : ℝ) + 2)) :=
                mul_le_mul hL_real hT2 (by positivity) (by positivity)
            _ = (Fintype.card V : ℝ) ^ (1 : ℝ) * (Fintype.card V : ℝ) ^ (-((c : ℝ) + 2)) := by
                rw [Real.rpow_one]
            _ = (Fintype.card V : ℝ) ^ ((1 : ℝ) + (-((c : ℝ) + 2))) :=
                (Real.rpow_add hn_pos _ _).symm
            _ = (Fintype.card V : ℝ) ^ (-((c : ℝ) + 1)) := by congr 1; ring
        exact hlo.trans hexp
      · have hbad_eq : badV v = ∅ := by
          ext out
          simp only [badV, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_or, not_and]
          exact ⟨fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim⟩
        rw [hbad_eq, show μ.toOuterMeasure ∅ = 0 from μ.toOuterMeasure.empty, ENNReal.toReal_zero]
        positivity
  have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.OuterMeasure.mono μ.toOuterMeasure hsub)
  have hunion := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μ Finset.univ badV
  calc (μ.toOuterMeasure {out | ¬ EEDSpec G x out}).toReal
      ≤ (μ.toOuterMeasure (⋃ v ∈ (Finset.univ : Finset V), badV v)).toReal := hmono
    _ ≤ ∑ v : V, (μ.toOuterMeasure (badV v)).toReal := hunion
    _ ≤ ∑ _v : V, (Fintype.card V : ℝ) ^ (-((c : ℝ) + 1)) := Finset.sum_le_sum fun v _ ↦ hv_le v
    _ = (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ (-((c : ℝ) + 1)) := by
        simp [nsmul_eq_mul]
    _ = (Fintype.card V : ℝ) ^ (1 : ℝ) * (Fintype.card V : ℝ) ^ (-((c : ℝ) + 1)) := by
        rw [Real.rpow_one]
    _ = (Fintype.card V : ℝ) ^ ((1 : ℝ) + (-((c : ℝ) + 1))) := (Real.rpow_add hn_pos _ _).symm
    _ = (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by congr 1; ring

end Papers.arxiv_2303_16832
