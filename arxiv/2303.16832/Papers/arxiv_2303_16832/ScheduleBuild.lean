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

public import Papers.arxiv_2303_16832.SchedulePeel

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Bottom-Up `GPX05` / `GHK13` Gathering-Tree and Induced-Matching Schedule Builder

This module assembles the complete distributed schedule builder `buildScheduleProtocol` on top of
the single-epoch heavy-parent peeling primitive in `SchedulePeel.lean`:

* `peelAllPhases_correct_whp`: running `(L + 1) * K_peel` peeling epochs drives `heavyFinset` to
  `∅` (`∀ u ∈ A_free, |N(u) ∩ B_rem| ≤ 1`) w.h.p.
* `absorbHigherRankProtocol`, `fastMatchDecayProtocol`, `fastHandshakeProtocol`,
  `schedLayerRankProtocol`: one complete `(layer i, rank r)` pass combining higher-rank slow
  absorption, heavy-parent peeling, fast-matching `Decay`, and 1-round collision-free handshake.
* `buildScheduleProtocol` & `buildScheduleProtocol_correct_whp`: full bottom-up builder across
  all `(T + 1) * (L + 1)` `(layer, rank)` pairs, producing `ScheduleGood` w.h.p. in
  `O(T * L^2 * B * K_peel * R * L) = O(T * log^6 n)` synchronous radio rounds.
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Set
open scoped ENNReal

section FullScheduleBuilder

/-- Subphase 1 (`R * L` rounds): already-ranked nodes `u` at layer `i` with `rk u > r` absorb
adjacent unassigned children `v` at `(layer i + 1, rank r)` as slow children. -/
noncomputable def absorbHigherRankProtocol (T B L : ℕ) :=
  decayStepProtocol L
    (fun st : SchedBuildState T B ↦
      let i := schedLayer T L st.pairIdx
      let r := schedRank L st.pairIdx
      if (st.node.cluster.interiorLvl == some i) && decide (r < st.node.rk) then
        some st.node.cluster.selfId
      else none)
    (fun st heard ↦
      let i := schedLayer T L st.pairIdx
      let r := schedRank L st.pairIdx
      let nd :=
        if isBRemNode i r st.node then
          match heard with
          | some pid => { st.node with parentId := some pid, isFastChild := false }
          | none => st.node
        else st.node
      { st with node := nd })

/-- Subphase 3a (`R * L` rounds): unlocked nodes `u ∈ A_free` broadcast `selfId` via `Decay`;
remaining `v ∈ B_rem` adopt fast parent `p(v)` and set `justMatched := true`. -/
noncomputable def fastMatchDecayProtocol (T B L : ℕ) :=
  decayStepProtocol L
    (fun st : SchedBuildState T B ↦
      let i := schedLayer T L st.pairIdx
      if isAFreeNode i st.node then some st.node.cluster.selfId else none)
    (fun st heard ↦
      let i := schedLayer T L st.pairIdx
      let r := schedRank L st.pairIdx
      if isBRemNode i r st.node then
        match heard with
        | some pid =>
          { st with
            node := { st.node with parentId := some pid, isFastChild := true }
            justMatched := true }
        | none => { st with justMatched := false }
      else { st with justMatched := false })

/-- Subphase 3b (`1` deterministic round): every newly matched fast child `v` sends `parentId v`;
because `∀ u ∈ A_free, |N(u) ∩ B_rem| ≤ 1`, every `u ∈ A_free` receives without collision and sets
`isFastParent := true`, `rk := r`, `locked := true` iff its unique `B_rem`-neighbor picked it. -/
noncomputable def fastHandshakeProtocol (T B L : ℕ) :=
  detOneRoundProtocol
    (fun st : SchedBuildState T B ↦ if st.justMatched then st.node.parentId else none)
    (fun st heard ↦
      let i := schedLayer T L st.pairIdx
      let r := schedRank L st.pairIdx
      let nd :=
        if isAFreeNode i st.node && (heard == some st.node.cluster.selfId) then
          { st.node with rk := r, locked := true, isFastParent := true }
        else st.node
      { node := nd, pairIdx := st.pairIdx + 1, justMatched := false })
    (fun st ↦ { st with pairIdx := st.pairIdx + 1, justMatched := false })

/-- Rounds per `(layer i, rank r)` iteration of `buildScheduleProtocol`. -/
def schedLayerRankRounds (B L R K_peel : ℕ) : ℕ :=
  ((R * L + ((L + 1) * K_peel) * peelEpochRounds B L R) + R * L) + 1

theorem schedLayerRankRounds_eq (B L R K_peel : ℕ) :
    schedLayerRankRounds B L R K_peel =
      ((R * L + ((L + 1) * K_peel) * peelEpochRounds B L R) + R * L) + 1 := by
  rfl

/-- One complete `(layer i, rank r)` iteration: absorb higher-rank parents → peel heavy parents →
fast-matching `Decay` → 1-round collision-free handshake. -/
noncomputable def schedLayerRankProtocol (T B L R K_peel : ℕ) (hB : 0 < B) :=
  (((absorbHigherRankProtocol T B L).seq (R * L)
      (peelAllPhasesProtocol T B L R K_peel hB)).seq
    (R * L + ((L + 1) * K_peel) * peelEpochRounds B L R)
    (fastMatchDecayProtocol T B L)).seq
    ((R * L + ((L + 1) * K_peel) * peelEpochRounds B L R) + R * L)
    (fastHandshakeProtocol T B L)

/-- Total rounds of `buildScheduleProtocol`:
`((T + 1) * (L + 1)) * schedLayerRankRounds B L R K_peel = O(T * log^6 n)`. -/
def buildScheduleRounds (T B L R K_peel : ℕ) : ℕ :=
  ((T + 1) * (L + 1)) * schedLayerRankRounds B L R K_peel

theorem buildScheduleRounds_eq (T B L R K_peel : ℕ) :
    buildScheduleRounds T B L R K_peel =
      ((T + 1) * (L + 1)) * schedLayerRankRounds B L R K_peel := by
  rfl

/-- Full distributed `GPX05` / `GHK13` schedule builder on `ClusterNodeInfo T B`. -/
noncomputable def buildScheduleProtocol (T B L R K_peel : ℕ) (hB : 0 < B) :=
  ((radioIterate (schedLayerRankProtocol T B L R K_peel hB)
      (schedLayerRankRounds B L R K_peel)).comapInput
    fun c : ClusterNodeInfo T B ↦
      ({ node := { cluster := c, rk := 0, locked := false, parentId := none,
                   isFastChild := false, isFastParent := false },
         pairIdx := 0, justMatched := false } :
        SchedBuildState T B)).mapOutput
    fun st ↦ st.node

/-- Single-phase peeling bound: `K_peel` epochs starting at `phase * K_peel` halve the max heavy
degree cap from `< 2^(k + 1)` down to `< 2^k` (`k = L - phase`). -/
theorem peelOnePhase_correct_whp {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : 2 ≤ Fintype.card V)
    {M : Finset V} {T B L R K_peel c : ℕ}
    (hB : 0 < B) (hL : 1 ≤ L) (hRpos : 0 < R) (hKpos : 0 < K_peel)
    (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R : ℝ))
    {info : V → ClusterNodeInfo T B} (hpart : PartitionGood G M T B info)
    {pairIdx phase : ℕ} (hpair : pairIdx < (T + 1) * (L + 1))
    (pst : V → PeelState T B)
    (hpinv : PeelInv G M T B L info pairIdx (phase * K_peel) pst)
    (hcap : ∀ v ∈ bRemFinset (schedLayer T L pairIdx) (schedRank L pairIdx) (fun v ↦ (pst v).node),
      heavyDeg G (schedLayer T L pairIdx) (schedRank L pairIdx) (fun v ↦ (pst v).node) v <
        2 ^ (L - phase + 1)) :
    let i := schedLayer T L pairIdx
    let r := schedRank L pairIdx
    let k := L - phase
    let kernel := fun y ↦ (peelEpochProtocol T B L R K_peel hB).run G y (peelEpochRounds B L R)
    let δ : ℝ := ((6 * B + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ))
    ((iterBind kernel K_peel pst).toOuterMeasure
      {pst' | ¬ (PeelInv G M T B L info pairIdx ((phase + 1) * K_peel) pst' ∧
        ∀ v ∈ bRemFinset i r (fun v ↦ (pst' v).node),
          heavyDeg G i r (fun v ↦ (pst' v).node) v < 2 ^ k)}).toReal ≤
      (31 / 32 : ℝ) ^ K_peel * (Fintype.card V : ℝ) +
        ((K_peel : ℝ) + (Fintype.card V : ℝ) * (K_peel : ℝ) +
          (Fintype.card V : ℝ) * ((K_peel : ℝ) ^ 2)) * δ := by
  classical
  intro i r k kernel δ
  have hδ0 : 0 ≤ δ := by positivity
  let nR : ℝ := Fintype.card V
  have hn0 : 0 ≤ nR := Nat.cast_nonneg _
  let GoodAt (t : ℕ) (y : V → PeelState T B) : Prop :=
    PeelInv G M T B L info pairIdx (phase * K_peel + t) y ∧
    ∀ v ∈ bRemFinset i r (fun v ↦ (y v).node), heavyDeg G i r (fun v ↦ (y v).node) v < 2 ^ (k + 1)
  have hGood0 : GoodAt 0 pst := ⟨by simpa using hpinv, hcap⟩
  -- Simultaneous induction on `t ≤ K_peel` for failure probability and expected `|B_k|`.
  have hrec : ∀ t ≤ K_peel,
      ((iterBind kernel t pst).toOuterMeasure {y | ¬ GoodAt t y}).toReal ≤ (t : ℝ) * δ ∧
      (∑' y, iterBind kernel t pst y *
        (if GoodAt t y then ENNReal.ofReal ((bucketFinset G i r k (fun v ↦ (y v).node)).card : ℝ)
         else 0)) ≤
      ENNReal.ofReal ((31 / 32 : ℝ) ^ t * nR +
        (t : ℝ) * (nR * δ) + nR * ((t : ℝ) ^ 2) * δ) := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0 : (PMF.pure pst).toOuterMeasure {y | ¬ GoodAt 0 y} = 0 := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_eq_zero_iff.mpr fun y ↦ ?_
        by_cases hy : y = pst
        · subst hy; simp [Set.indicator_of_notMem, hGood0]
        · by_cases hm : y ∈ ({y | ¬ GoodAt 0 y} : Set _)
          · simp [Set.indicator_of_mem hm, PMF.pure_apply, hy]
          · simp [Set.indicator_of_notMem hm]
      refine ⟨by simp [iterBind_zero, h0], ?_⟩
      simp only [iterBind_zero, pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
      rw [tsum_eq_single pst]
      · simp only [PMF.pure_apply_self, one_mul, ite_eq_left hGood0]
        refine ENNReal.ofReal_le_ofReal ?_
        have hzero : (0 : ℝ) ^ 2 = 0 := by norm_num
        dsimp only [nR]
        rw [hzero, mul_zero, zero_mul, add_zero]
        exact_mod_cast Finset.card_le_univ _
      · intro y hy; simp [PMF.pure_apply, hy]
    | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨hfail_t, hE_t⟩
      have hdiv : (phase * K_peel + t) / K_peel = phase := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hKpos, Nat.div_eq_of_lt (by omega), zero_add]
      have hstep : ∀ y, GoodAt t y →
          ((kernel y).toOuterMeasure {z | ¬ GoodAt (t + 1) z}).toReal ≤ δ ∧
          (∑' z, kernel y z *
            (if GoodAt (t + 1) z then
              ENNReal.ofReal ((bucketFinset G i r k (fun v ↦ (z v).node)).card : ℝ)
            else 0)) ≤
          ENNReal.ofReal ((31 / 32 : ℝ) * ((bucketFinset G i r k (fun v ↦ (y v).node)).card : ℝ) +
            nR * δ) := by
        intro y ⟨hy_inv, hy_cap⟩
        have hspec := peelEpoch_step_spec hn hB hL hRpos hcard hR hpart hpair
          y hy_inv (by rw [hdiv]; exact hy_cap)
        have hstep_eq : phase * K_peel + t + 1 = phase * K_peel + (t + 1) := by omega
        have h1 : ((kernel y).toOuterMeasure {z | ¬ GoodAt (t + 1) z}).toReal ≤ δ := by
          simpa [GoodAt, hdiv, hstep_eq, kernel, δ, i, r, k] using hspec.1
        have h2 :
            (∑' z, kernel y z *
              (if GoodAt (t + 1) z then
                ENNReal.ofReal ((bucketFinset G i r k (fun v ↦ (z v).node)).card : ℝ)
              else 0)) ≤
            ENNReal.ofReal ((31 / 32 : ℝ) *
              ((bucketFinset G i r k (fun v ↦ (y v).node)).card : ℝ) + nR * δ) := by
          have hspec2 := hspec.2
          simp only [hdiv, hstep_eq] at hspec2
          have hmul : (Fintype.card V : ℝ) * ((6 * B + 1 : ℕ) : ℝ) *
              (Fintype.card V : ℝ) ^ (-(c : ℝ)) = nR * δ := by dsimp [nR, δ]; ring
          rw [hmul] at hspec2
          exact hspec2
        exact ⟨h1, h2⟩
      have hfail_s :
          ((iterBind kernel (t + 1) pst).toOuterMeasure {z | ¬ GoodAt (t + 1) z}).toReal ≤
          ((t + 1 : ℕ) : ℝ) * δ := by
        rw [iterBind_succ]
        have hb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
          (iterBind kernel t pst) kernel {y | GoodAt t y} {z | ¬ GoodAt (t + 1) z} hδ0
          (fun y _ hy ↦ (hstep y hy).1)
        have hc : ({y | GoodAt t y} : Set _)ᶜ = {y | ¬ GoodAt t y} := rfl
        rw [hc] at hb
        have hcast : ((t + 1 : ℕ) : ℝ) * δ = (t : ℝ) * δ + δ := by push_cast; ring
        linarith
      refine ⟨hfail_s, ?_⟩
      rw [iterBind_succ, tsum_bind_mul]
      let fS : (V → PeelState T B) → ℝ≥0∞ := fun z ↦
        if GoodAt (t + 1) z then
          ENNReal.ofReal ((bucketFinset G i r k (fun v ↦ (z v).node)).card : ℝ)
        else 0
      let fT : (V → PeelState T B) → ℝ≥0∞ := fun y ↦
        if GoodAt t y then
          ENNReal.ofReal ((bucketFinset G i r k (fun v ↦ (y v).node)).card : ℝ)
        else 0
      have hfS_le : ∀ z, fS z ≤ ENNReal.ofReal nR := fun z ↦ by
        dsimp only [fS]; split_ifs
        · refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [nR]
          exact_mod_cast Finset.card_le_univ _
        · exact zero_le
      have hfail_t_enn : (iterBind kernel t pst).toOuterMeasure {y | ¬ GoodAt t y} ≤
          ENNReal.ofReal ((t : ℝ) * δ) := by
        have hle := ENNReal.ofReal_le_ofReal hfail_t
        rwa [ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hle
      have hpt : ∀ y,
          iterBind kernel t pst y * (∑' z, kernel y z * fS z) ≤
          iterBind kernel t pst y *
            (ENNReal.ofReal (31 / 32 : ℝ) * fT y + ENNReal.ofReal (nR * δ) +
              Set.indicator {y | ¬ GoodAt t y} (fun _ ↦ ENNReal.ofReal nR) y) := fun y ↦ by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        by_cases hy : GoodAt t y
        · have hnot : y ∉ ({y | ¬ GoodAt t y} : Set _) := by simp [hy]
          rw [Set.indicator_of_notMem hnot, add_zero]
          have h2 := (hstep y hy).2
          have hrew : ENNReal.ofReal ((31 / 32 : ℝ) *
              ((bucketFinset G i r k (fun v ↦ (y v).node)).card : ℝ) + nR * δ) =
              ENNReal.ofReal (31 / 32 : ℝ) * fT y + ENNReal.ofReal (nR * δ) := by
            dsimp only [fT]
            rw [ite_eq_left hy, ENNReal.ofReal_add (by positivity) (mul_nonneg hn0 hδ0),
              ENNReal.ofReal_mul (by norm_num)]
          rwa [hrew] at h2
        · have hmem : y ∈ ({y | ¬ GoodAt t y} : Set _) := hy
          rw [Set.indicator_of_mem hmem]
          have h1 : ∑' z, kernel y z * fS z ≤ ENNReal.ofReal nR := by
            calc _ ≤ ∑' z, kernel y z * ENNReal.ofReal nR :=
                  tsum_le_tsum fun z ↦ mul_le_mul_of_nonneg_left (hfS_le z) zero_le
              _ = ENNReal.ofReal nR := by rw [ENNReal.tsum_mul_right, (kernel y).tsum_coe, one_mul]
          exact h1.trans le_add_self
      calc ∑' y, iterBind kernel t pst y * ∑' z, kernel y z * fS z
          ≤ ∑' y, iterBind kernel t pst y *
              (ENNReal.ofReal (31 / 32 : ℝ) * fT y + ENNReal.ofReal (nR * δ) +
                Set.indicator {y | ¬ GoodAt t y} (fun _ ↦ ENNReal.ofReal nR) y) := tsum_le_tsum hpt
        _ = ENNReal.ofReal (31 / 32 : ℝ) * (∑' y, iterBind kernel t pst y * fT y) +
            ENNReal.ofReal (nR * δ) +
            ENNReal.ofReal nR * (iterBind kernel t pst).toOuterMeasure {y | ¬ GoodAt t y} := by
            simp_rw [mul_add]
            rw [tsum_add, tsum_add]
            congr 1
            · congr 1
              · rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun y ↦ by ring
              · rw [ENNReal.tsum_mul_right, (iterBind kernel t pst).tsum_coe, one_mul]
            · rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
              refine tsum_congr fun y ↦ ?_
              by_cases hy : y ∈ ({y | ¬ GoodAt t y} : Set _)
              · simp [Set.indicator_of_mem hy, mul_comm]
              · simp [Set.indicator_of_notMem hy]
        _ ≤ ENNReal.ofReal (31 / 32 : ℝ) *
              ENNReal.ofReal ((31 / 32 : ℝ) ^ t * nR + (t : ℝ) * (nR * δ) +
                nR * ((t : ℝ) ^ 2) * δ) +
            ENNReal.ofReal (nR * δ) +
            ENNReal.ofReal nR * ENNReal.ofReal ((t : ℝ) * δ) :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hE_t zero_le) le_rfl)
              (mul_le_mul_of_nonneg_left hfail_t_enn zero_le)
        _ ≤ ENNReal.ofReal ((31 / 32 : ℝ) ^ (t + 1) * nR +
              ((t + 1 : ℕ) : ℝ) * (nR * δ) + nR * (((t + 1 : ℕ) : ℝ) ^ 2) * δ) := by
            have hnn1 : 0 ≤ (31 / 32 : ℝ) * ((31 / 32 : ℝ) ^ t * nR + (t : ℝ) * (nR * δ) +
                nR * ((t : ℝ) ^ 2) * δ) := by positivity
            have hnn2 : 0 ≤ nR * ((t : ℝ) * δ) := by positivity
            rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hn0,
              ← ENNReal.ofReal_add hnn1 (mul_nonneg hn0 hδ0),
              ← ENNReal.ofReal_add (add_nonneg hnn1 (mul_nonneg hn0 hδ0)) hnn2]
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow : (31 / 32 : ℝ) ^ (t + 1) = (31 / 32 : ℝ) * (31 / 32 : ℝ) ^ t :=
              pow_succ' _ t
            have hsq : ((t + 1 : ℕ) : ℝ) ^ 2 = (t : ℝ) ^ 2 + 2 * (t : ℝ) + 1 := by push_cast; ring
            have hlin : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
            rw [hpow, hsq, hlin]
            have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
            have h1 : 0 ≤ (t : ℝ) * (nR * δ) := by positivity
            have h2 : 0 ≤ nR * ((t : ℝ) ^ 2) * δ := by positivity
            have h3 : 0 ≤ nR * δ := mul_nonneg hn0 hδ0
            nlinarith
  rcases hrec K_peel le_rfl with ⟨hfail_end, hE_end⟩
  -- Combine `¬ GoodAt K_peel` with `GoodAt K_peel ∧ |B_k| ≥ 1` via Markov's inequality!
  let μ := iterBind kernel K_peel pst
  let E_nonempty : Set (V → PeelState T B) :=
    {y | GoodAt K_peel y ∧ 1 ≤ (bucketFinset G i r k (fun v ↦ (y v).node)).card}
  have hmarkov_enn :
      μ.toOuterMeasure E_nonempty ≤
        ENNReal.ofReal ((31 / 32 : ℝ) ^ K_peel * nR +
          (K_peel : ℝ) * (nR * δ) + nR * ((K_peel : ℝ) ^ 2) * δ) := by
    have h1 := toOuterMeasure_le_of_tsum_le μ
      (fun y ↦ if GoodAt K_peel y then
        ENNReal.ofReal ((bucketFinset G i r k (fun v ↦ (y v).node)).card : ℝ) else 0)
      E_nonempty 1 (fun y hy ↦ by
        rw [ite_eq_left hy.1]
        have h1R : (1 : ℝ) ≤ ((bucketFinset G i r k (fun v ↦ (y v).node)).card : ℝ) := by
          exact_mod_cast hy.2
        simpa using ENNReal.ofReal_le_ofReal h1R)
    rw [one_mul] at h1
    exact h1.trans hE_end
  have hmarkov : (μ.toOuterMeasure E_nonempty).toReal ≤
      (31 / 32 : ℝ) ^ K_peel * nR + (K_peel : ℝ) * (nR * δ) + nR * ((K_peel : ℝ) ^ 2) * δ := by
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmarkov_enn
  have hcov :
      {pst' | ¬ (PeelInv G M T B L info pairIdx ((phase + 1) * K_peel) pst' ∧
        ∀ v ∈ bRemFinset i r (fun v ↦ (pst' v).node),
          heavyDeg G i r (fun v ↦ (pst' v).node) v < 2 ^ k)} ⊆
      {y | ¬ GoodAt K_peel y} ∪ E_nonempty := by
    intro y hy
    by_cases hg : GoodAt K_peel y
    · right
      refine ⟨hg, ?_⟩
      by_contra hlt1
      apply hy
      have hstep_eq : phase * K_peel + K_peel = (phase + 1) * K_peel := by ring
      refine ⟨hstep_eq ▸ hg.1, fun v hv ↦ ?_⟩
      by_contra hge
      have hv_mem : v ∈ bucketFinset G i r k (fun x ↦ (y x).node) :=
        (mem_bucketFinset_iff G i r k _ v).mpr ⟨hv, by omega⟩
      have hpos : 1 ≤ (bucketFinset G i r k (fun x ↦ (y x).node)).card :=
        Finset.card_pos.mpr ⟨v, hv_mem⟩
      exact hlt1 hpos
    · exact Or.inl hg
  have hmono : (μ.toOuterMeasure
      {pst' | ¬ (PeelInv G M T B L info pairIdx ((phase + 1) * K_peel) pst' ∧
        ∀ v ∈ bRemFinset i r (fun v ↦ (pst' v).node),
          heavyDeg G i r (fun v ↦ (pst' v).node) v < 2 ^ k)}).toReal ≤
      (μ.toOuterMeasure ({y | ¬ GoodAt K_peel y} ∪ E_nonempty)).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (MeasureTheory.OuterMeasure.mono μ.toOuterMeasure hcov)
  have hunion : (μ.toOuterMeasure ({y | ¬ GoodAt K_peel y} ∪ E_nonempty)).toReal ≤
      (μ.toOuterMeasure {y | ¬ GoodAt K_peel y}).toReal + (μ.toOuterMeasure E_nonempty).toReal := by
    rw [← ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top μ _,
         Cslib.Probability.PMF.toOuterMeasure_ne_top μ _⟩)
      (MeasureTheory.measure_union_le _ _)
  have hrew : (K_peel : ℝ) * δ + ((31 / 32 : ℝ) ^ K_peel * nR + (K_peel : ℝ) * (nR * δ) +
      nR * ((K_peel : ℝ) ^ 2) * δ) =
      (31 / 32 : ℝ) ^ K_peel * nR + ((K_peel : ℝ) + nR * (K_peel : ℝ) +
        nR * ((K_peel : ℝ) ^ 2)) * δ := by ring
  have hchain : (μ.toOuterMeasure
      {pst' | ¬ (PeelInv G M T B L info pairIdx ((phase + 1) * K_peel) pst' ∧
        ∀ v ∈ bRemFinset i r (fun v ↦ (pst' v).node),
          heavyDeg G i r (fun v ↦ (pst' v).node) v < 2 ^ k)}).toReal ≤
      (31 / 32 : ℝ) ^ K_peel * nR +
        ((K_peel : ℝ) + nR * (K_peel : ℝ) + nR * ((K_peel : ℝ) ^ 2)) * δ := by
    dsimp only [μ] at hmono hunion hmarkov
    linarith [hmono.trans hunion]
  exact hchain

/-- Full `(L + 1)`-phase heavy-peeling theorem: after `peelAllPhasesProtocol`, `heavyFinset = ∅`
(so every `u ∈ A_free` has `|N(u) ∩ B_rem| ≤ 1`) while preserving `BuildInv` and no-locked-neighbor
on `B_rem`. -/
theorem peelAllPhases_correct_whp {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : 2 ≤ Fintype.card V)
    {M : Finset V} {T B L R K_peel c : ℕ}
    (hB : 0 < B) (hL : 1 ≤ L) (hRpos : 0 < R) (hKpos : 0 < K_peel)
    (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R : ℝ))
    {info : V → ClusterNodeInfo T B} (hpart : PartitionGood G M T B info)
    {pairIdx : ℕ} (hpair : pairIdx < (T + 1) * (L + 1))
    (st : V → SchedBuildState T B)
    (hst_idx : ∀ v, (st v).pairIdx = pairIdx)
    (hinv : BuildInv G M T B L info pairIdx (fun v ↦ (st v).node))
    (hnolock : ∀ v ∈ bRemFinset (schedLayer T L pairIdx) (schedRank L pairIdx)
      (fun v ↦ (st v).node),
      ∀ u, G.Adj v u → (info u).interiorLvl = some (schedLayer T L pairIdx) →
        (st u).node.locked = false) :
    let i := schedLayer T L pairIdx
    let r := schedRank L pairIdx
    let δ : ℝ := ((6 * B + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ))
    let errPhase : ℝ := (31 / 32 : ℝ) ^ K_peel * (Fintype.card V : ℝ) +
      ((K_peel : ℝ) + (Fintype.card V : ℝ) * (K_peel : ℝ) +
        (Fintype.card V : ℝ) * ((K_peel : ℝ) ^ 2)) * δ
    (((peelAllPhasesProtocol T B L R K_peel hB).run G st
      (((L + 1) * K_peel) * peelEpochRounds B L R)).toOuterMeasure
      {st' | ¬ ((∀ v, (st' v).pairIdx = pairIdx) ∧
        BuildInv G M T B L info pairIdx (fun v ↦ (st' v).node) ∧
        (∀ v ∈ bRemFinset i r (fun v ↦ (st' v).node),
          ∀ u, G.Adj v u → (info u).interiorLvl = some i → (st' u).node.locked = false) ∧
        ∀ u ∈ aFreeFinset i (fun v ↦ (st' v).node),
          (by classical
            exact (G.neighborFinset u).filter fun v ↦
              v ∈ bRemFinset i r (fun v ↦ (st' v).node) : Finset V).card ≤
            1)}).toReal ≤
      ((L + 1 : ℕ) : ℝ) * errPhase := by
  classical
  intro i r δ errPhase
  have hRL : 0 < R * L := Nat.mul_pos hRpos (by omega)
  have hEpos : 0 < peelEpochRounds B L R := peelEpochRounds_pos hRL
  rw [peelAllPhasesProtocol_run_eq_map_iterBind hEpos]
  rw [PMF.toOuterMeasure_map_apply]
  let kernel := fun y ↦ (peelEpochProtocol T B L R K_peel hB).run G y (peelEpochRounds B L R)
  let initPst : V → PeelState T B := fun v ↦
    { node := (st v).node, pairIdx := (st v).pairIdx, peelStep := 0,
      isHeavy := false, marked := false, isExcl := false, won := false }
  -- Helper: `iterBind kernel (a + b) x = (iterBind kernel a x).bind (iterBind kernel b)`.
  have hiter_add : ∀ a b (x : V → PeelState T B),
      iterBind kernel (a + b) x = (iterBind kernel a x).bind (iterBind kernel b) := by
    intro a b x
    induction b with
    | zero =>
      simp only [add_zero]
      rw [show iterBind kernel 0 = PMF.pure from funext fun y ↦ iterBind_zero kernel y,
        PMF.bind_pure]
    | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 by omega, iterBind_succ, ih, PMF.bind_bind]
      congr 1; funext y; exact (iterBind_succ kernel b y).symm
  let PhaseGood (p : ℕ) (y : V → PeelState T B) : Prop :=
    PeelInv G M T B L info pairIdx (p * K_peel) y ∧
    ∀ v ∈ bRemFinset i r (fun v ↦ (y v).node),
      heavyDeg G i r (fun v ↦ (y v).node) v < 2 ^ (L + 1 - p)
  have hphase_ind : ∀ p ≤ L + 1,
      ((iterBind kernel (p * K_peel) initPst).toOuterMeasure {y | ¬ PhaseGood p y}).toReal ≤
        (p : ℝ) * errPhase := by
    intro p
    induction p with
    | zero =>
      intro _
      have hP0 : PhaseGood 0 initPst := by
        refine ⟨(peelInv_iff ..).mpr
            ⟨fun v ↦ ⟨hst_idx v, by simp [initPst], rfl, rfl, rfl, rfl⟩, hinv, hnolock⟩,
          fun v _ ↦ ?_⟩
        rw [heavyDeg_eq]
        have h1 : ((G.neighborFinset v).filter fun u ↦
            u ∈ heavyFinset G i r (fun x ↦ (initPst x).node)).card ≤ Fintype.card V :=
          Finset.card_le_univ _
        have h2 : 2 ^ L < 2 ^ (L + 1) :=
          Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.lt_succ_self L)
        rw [Nat.sub_zero]; omega
      have h0 : (PMF.pure initPst).toOuterMeasure {y | ¬ PhaseGood 0 y} = 0 := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_eq_zero_iff.mpr fun y ↦ ?_
        by_cases hy : y = initPst
        · subst hy; simp [Set.indicator_of_notMem, hP0]
        · by_cases hm : y ∈ ({y | ¬ PhaseGood 0 y} : Set _)
          · simp [Set.indicator_of_mem hm, PMF.pure_apply, hy]
          · simp [Set.indicator_of_notMem hm]
      simp [iterBind_zero, h0]
    | succ p ih =>
      intro hp
      rw [show (p + 1) * K_peel = p * K_peel + K_peel by ring, hiter_add]
      have herr_nn : 0 ≤ errPhase := by positivity
      have hb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        (iterBind kernel (p * K_peel) initPst) (iterBind kernel K_peel)
        {y | PhaseGood p y} {z | ¬ PhaseGood (p + 1) z} herr_nn
        (fun y _ hy ↦ by
          have hexp1 : L + 1 - p = L - p + 1 := by omega
          have hexp2 : L + 1 - (p + 1) = L - p := by omega
          have h1 := peelOnePhase_correct_whp hn hB hL hRpos hKpos hcard hR hpart hpair
            y hy.1 (hexp1 ▸ hy.2)
          simpa only [PhaseGood, hexp2] using h1)
      have hc : ({y | PhaseGood p y} : Set _)ᶜ = {y | ¬ PhaseGood p y} := rfl
      rw [hc] at hb
      have hcast : ((p + 1 : ℕ) : ℝ) * errPhase = (p : ℝ) * errPhase + errPhase := by
        push_cast; ring
      linarith [ih (by omega)]
  let mapOut : (V → PeelState T B) → V → SchedBuildState T B := fun pst' v ↦
    ({ node := (pst' v).node, pairIdx := (pst' v).pairIdx, justMatched := false } :
      SchedBuildState T B)
  let badOut : Set (V → SchedBuildState T B) :=
    {st' | ¬ ((∀ v, (st' v).pairIdx = pairIdx) ∧
      BuildInv G M T B L info pairIdx (fun v ↦ (st' v).node) ∧
      (∀ v ∈ bRemFinset i r (fun v ↦ (st' v).node),
        ∀ u, G.Adj v u → (info u).interiorLvl = some i → (st' u).node.locked = false) ∧
      ∀ u ∈ aFreeFinset i (fun v ↦ (st' v).node),
        ((G.neighborFinset u).filter fun v ↦
          v ∈ bRemFinset i r (fun v ↦ (st' v).node)).card ≤ 1)}
  have hsub : mapOut ⁻¹' badOut ⊆ {y | ¬ PhaseGood (L + 1) y} := by
    intro y hnot ⟨hy_inv, hy_cap⟩
    apply hnot
    rcases (peelInv_iff ..).mp hy_inv with ⟨hf, hb, hnl⟩
    refine ⟨fun v ↦ (hf v).1, hb, hnl, fun u hu ↦ ?_⟩
    change ((G.neighborFinset u).filter fun v ↦ v ∈ bRemFinset i r (fun x ↦ (y x).node)).card ≤ 1
    by_contra hgt
    have huH : u ∈ heavyFinset G i r (fun v ↦ (y v).node) :=
      (mem_heavyFinset_iff G i r _ u).mpr ⟨hu, by omega⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega :
      0 < ((G.neighborFinset u).filter fun v ↦ v ∈ bRemFinset i r (fun x ↦ (y x).node)).card)
    have hvu : G.Adj v u := ((G.mem_neighborFinset u v).mp (Finset.mem_filter.mp hv).1).symm
    have hvb : v ∈ bRemFinset i r (fun x ↦ (y x).node) := (Finset.mem_filter.mp hv).2
    have hdeg_pos : 1 ≤ heavyDeg G i r (fun x ↦ (y x).node) v := by
      rw [heavyDeg_eq]
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr hvu, huH⟩⟩
    have hlt1 := hy_cap v hvb
    rw [Nat.sub_self, pow_zero] at hlt1
    omega
  let μ := iterBind kernel ((L + 1) * K_peel) initPst
  have hmono : (μ.toOuterMeasure (mapOut ⁻¹' badOut)).toReal ≤
    (μ.toOuterMeasure {y | ¬ PhaseGood (L + 1) y}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (MeasureTheory.OuterMeasure.mono μ.toOuterMeasure hsub)
  exact hmono.trans (hphase_ind (L + 1) le_rfl)

/-- One complete `(layer i, rank r)` iteration of `schedLayerRankProtocol` advances `BuildInv`
from `pairIdx` to `pairIdx + 1` w.h.p.! -/
theorem schedLayerRank_step_whp {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : 2 ≤ Fintype.card V)
    {M : Finset V} {T B L R K_peel c : ℕ}
    (hB : 0 < B) (hL : 1 ≤ L) (hRpos : 0 < R) (hKpos : 0 < K_peel)
    (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R : ℝ))
    {info : V → ClusterNodeInfo T B} (hpart : PartitionGood G M T B info)
    {pairIdx : ℕ} (hpair : pairIdx < (T + 1) * (L + 1))
    (st : V → SchedBuildState T B)
    (hst_idx : ∀ v, (st v).pairIdx = pairIdx ∧ (st v).justMatched = false)
    (hinv : BuildInv G M T B L info pairIdx (fun v ↦ (st v).node)) :
    let δ : ℝ := ((6 * B + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ))
    let errPhase : ℝ := (31 / 32 : ℝ) ^ K_peel * (Fintype.card V : ℝ) +
      ((K_peel : ℝ) + (Fintype.card V : ℝ) * (K_peel : ℝ) +
        (Fintype.card V : ℝ) * ((K_peel : ℝ) ^ 2)) * δ
    (((schedLayerRankProtocol T B L R K_peel hB).run G st
      (schedLayerRankRounds B L R K_peel)).toOuterMeasure
      {st' | ¬ ((∀ v, (st' v).pairIdx = pairIdx + 1 ∧ (st' v).justMatched = false) ∧
        BuildInv G M T B L info (pairIdx + 1) (fun v ↦ (st' v).node))}).toReal ≤
      ((L + 1 : ℕ) : ℝ) * errPhase + 2 * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
  classical
  intro δ errPhase
  let i := schedLayer T L pairIdx
  let r := schedRank L pairIdx
  have hi_eq : i = T - pairIdx / (L + 1) := schedLayer_eq T L pairIdx
  have hr_eq : r = L - pairIdx % (L + 1) := schedRank_eq L pairIdx
  -- Decompose the 4 sequential stages of `schedLayerRankProtocol`.
  have hseq4 := RadioProtocol.seq_run
    (((absorbHigherRankProtocol T B L).seq (R * L)
        (peelAllPhasesProtocol T B L R K_peel hB)).seq
      (R * L + ((L + 1) * K_peel) * peelEpochRounds B L R)
      (fastMatchDecayProtocol T B L))
    ((R * L + ((L + 1) * K_peel) * peelEpochRounds B L R) + R * L)
    (fastHandshakeProtocol T B L) G st 1
  have hseq3 := RadioProtocol.seq_run
    ((absorbHigherRankProtocol T B L).seq (R * L)
      (peelAllPhasesProtocol T B L R K_peel hB))
    (R * L + ((L + 1) * K_peel) * peelEpochRounds B L R)
    (fastMatchDecayProtocol T B L) G st (R * L)
  have hseq2 := RadioProtocol.seq_run
    (absorbHigherRankProtocol T B L) (R * L)
    (peelAllPhasesProtocol T B L R K_peel hB) G st (((L + 1) * K_peel) * peelEpochRounds B L R)
  -- Intermediate good predicates after Subphases 1, 2, 3a.
  let good1 (s1 : V → SchedBuildState T B) : Prop :=
    (∀ v, (s1 v).pairIdx = pairIdx) ∧
    BuildInv G M T B L info pairIdx (fun v ↦ (s1 v).node) ∧
    (∀ v ∈ bRemFinset i r (fun v ↦ (s1 v).node),
      ∀ u, G.Adj v u → (info u).interiorLvl = some i → (s1 u).node.locked = false)
  let good2 (s2 : V → SchedBuildState T B) : Prop :=
    good1 s2 ∧
    ∀ u ∈ aFreeFinset i (fun v ↦ (s2 v).node),
      ((G.neighborFinset u).filter fun v ↦ v ∈ bRemFinset i r (fun v ↦ (s2 v).node)).card ≤ 1
  let good3 (s3 : V → SchedBuildState T B) : Prop :=
    ∃ s2 : V → SchedBuildState T B, good2 s2 ∧
      (∀ v, (s3 v).pairIdx = pairIdx ∧ (s3 v).node.cluster = info v ∧
        (s3 v).node.rk = (s2 v).node.rk ∧ (s3 v).node.locked = (s2 v).node.locked ∧
        (s3 v).node.isFastParent = (s2 v).node.isFastParent) ∧
      (∀ v, v ∉ bRemFinset i r (fun x ↦ (s2 x).node) →
        (s3 v).node.parentId = (s2 v).node.parentId ∧
        (s3 v).node.isFastChild = (s2 v).node.isFastChild ∧ (s3 v).justMatched = false) ∧
      (∀ v, v ∈ bRemFinset i r (fun x ↦ (s2 x).node) →
        ∃ p ∈ aFreeFinset i (fun x ↦ (s2 x).node), G.Adj p v ∧
          (s3 v).node.parentId = some (info p).selfId ∧
          (s3 v).node.isFastChild = true ∧ (s3 v).justMatched = true)
  -- Subphase 1 (`absorbHigherRankProtocol`): failure prob `≤ n ^ (-c)`.
  have hf1 : (((absorbHigherRankProtocol T B L).run G st (R * L)).toOuterMeasure
      {s1 | ¬ good1 s1}).toReal ≤ (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    refine decayStepProtocol_failure_le G hn c L R hL hcard hR _ _ st good1 fun heard hok ↦ ?_
    let out : V → SchedBuildState T B := fun v ↦
      let nd :=
        if isBRemNode (schedLayer T L (st v).pairIdx) (schedRank L (st v).pairIdx) (st v).node then
          match heard v with
          | some pid => { (st v).node with parentId := some pid, isFastChild := false }
          | none => (st v).node
        else (st v).node
      { st v with node := nd }
    have hpar_eq : ∀ v, (out v).pairIdx = pairIdx := fun v ↦ (hst_idx v).1
    have hout_eq_fields : ∀ v, (out v).node.cluster = info v ∧ (out v).node.rk = (st v).node.rk ∧
        (out v).node.locked = (st v).node.locked ∧
        (out v).node.isFastParent = (st v).node.isFastParent := fun v ↦ by
      dsimp only [out]; split_ifs
      · cases heard v <;> exact ⟨hinv.cluster_eq v, rfl, rfl, rfl⟩
      · exact ⟨hinv.cluster_eq v, rfl, rfl, rfl⟩
    have hout_par : ∀ v,
        (v ∉ bRemFinset i r (fun x ↦ (st x).node) →
          (out v).node.parentId = (st v).node.parentId ∧
          (out v).node.isFastChild = (st v).node.isFastChild) ∧
        (v ∈ bRemFinset i r (fun x ↦ (st x).node) →
          match heard v with
          | some pid => (out v).node.parentId = some pid ∧ (out v).node.isFastChild = false
          | none => (out v).node.parentId = none ∧
            (out v).node.isFastChild = (st v).node.isFastChild) := by
      intro v
      have hpv : (st v).pairIdx = pairIdx := (hst_idx v).1
      constructor
      · intro hnb
        have hbf : isBRemNode (schedLayer T L pairIdx) (schedRank L pairIdx) (st v).node =
          false := by
          cases h : isBRemNode i r (st v).node
          · rfl
          · exfalso; exact hnb ((mem_bRemFinset_iff i r _ v).mpr h)
        dsimp only [out]; rw [hpv, hbf]; exact ⟨rfl, rfl⟩
      · intro hb
        have hbt : isBRemNode (schedLayer T L pairIdx) (schedRank L pairIdx) (st v).node = true :=
          (mem_bRemFinset_iff i r _ v).mp hb
        have hpn : (st v).node.parentId = none := by
          rw [isBRemNode_eq] at hbt
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hbt; exact hbt.2
        dsimp only [out]; rw [hpv, hbt]; simp only [↓reduceIte]
        cases heard v <;> simp [hpn]
    have hsub_mono : ∀ depth u, subtreeSet info (fun x ↦ (st x).node) depth u ⊆
        subtreeSet info (fun x ↦ (out x).node) depth u := by
      intro depth
      induction depth with
      | zero => intro u; rw [subtreeSet_zero, subtreeSet_zero]
      | succ depth ih =>
        intro u x hx
        rw [subtreeSet_succ] at hx ⊢
        simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx ⊢
        rcases hx with rfl | ⟨v, ⟨hvl, hvp⟩, hxv⟩
        · exact Or.inl rfl
        · right
          refine ⟨v, ⟨hvl, ?_⟩, ih v hxv⟩
          have hnb : v ∉ bRemFinset i r (fun x ↦ (st x).node) := fun hb ↦ by
            have hbt := (mem_bRemFinset_iff i r _ v).mp hb
            rw [isBRemNode_eq] at hbt
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hbt
            rw [hbt.2] at hvp; cases hvp
          rw [((hout_par v).1 hnb).1, hvp]
    have hbrem_char : ∀ v, v ∈ bRemFinset i r (fun x ↦ (st x).node) →
        (info v).interiorLvl = some (i + 1) ∧ (st v).node.rk = r ∧ (st v).node.parentId = none := by
      intro v hv
      have hbt := (mem_bRemFinset_iff i r _ v).mp hv
      rw [isBRemNode_eq, hinv.cluster_eq v] at hbt
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hbt
      exact ⟨hbt.1.1, hbt.1.2, hbt.2⟩
    refine ⟨hpar_eq,
      { cluster_eq := fun v ↦ (hout_eq_fields v).1
        subtree_ge := fun u j huj ↦ by
          rw [(hout_eq_fields u).2.1]
          exact (hinv.subtree_ge u j huj).trans (Finset.card_le_card (hsub_mono _ u))
        nonInt := fun v hv ↦ by
          have hnb : v ∉ bRemFinset i r (fun x ↦ (st x).node) := fun hb ↦ by
            have := (hbrem_char v hb).1; rw [hv] at this; cases this
          have h0 := hinv.nonInt v hv
          exact ⟨(hout_eq_fields v).2.1.trans h0.1, (hout_eq_fields v).2.2.1.trans h0.2.1,
            ((hout_par v).1 hnb).1.trans h0.2.2.1, ((hout_par v).1 hnb).2.trans h0.2.2.2.1,
            (hout_eq_fields v).2.2.2.trans h0.2.2.2.2⟩
        lvl0 := fun v hv ↦ by
          have hnb : v ∉ bRemFinset i r (fun x ↦ (st x).node) := fun hb ↦ by
            have := (hbrem_char v hb).1; rw [hv] at this; cases this
          exact ⟨((hout_par v).1 hnb).1.trans (hinv.lvl0 v hv).1,
            ((hout_par v).1 hnb).2.trans (hinv.lvl0 v hv).2⟩
        unprocessed_below := fun v j hvj hj ↦ by
          have hnb : v ∉ bRemFinset i r (fun x ↦ (st x).node) := fun hb ↦ by
            have := (hbrem_char v hb).1; rw [hvj] at this; cases this; omega
          have h0 := hinv.unprocessed_below v j hvj hj
          refine ⟨((hout_par v).1 hnb).1.trans h0.1, ((hout_par v).1 hnb).2.trans h0.2.1,
            fun hj' ↦ ?_⟩
          exact ⟨(hout_eq_fields v).2.1.trans (h0.2.2 hj').1,
            (hout_eq_fields v).2.2.1.trans (h0.2.2 hj').2.1,
            (hout_eq_fields v).2.2.2.trans (h0.2.2 hj').2.2⟩
        curr_layer_lock := fun hlt u hui ↦ by
          rw [(hout_eq_fields u).2.1, (hout_eq_fields u).2.2.1, (hout_eq_fields u).2.2.2]
          exact hinv.curr_layer_lock hlt u hui
        assigned_spec := fun v j pid hvj hpid ↦ by
          by_cases hvb : v ∈ bRemFinset i r (fun x ↦ (st x).node)
          · have hji : j = i := by
              have := (hbrem_char v hvb).1; rw [hvj] at this
              exact Nat.succ.inj (Option.some.inj this)
            subst hji
            have hp2 := (hout_par v).2 hvb
            cases hh : heard v with
            | none => rw [hh] at hp2; rw [hp2.1] at hpid; cases hpid
            | some pid' =>
              rw [hh] at hp2
              have heq : pid' = pid := Option.some.inj (hp2.1.symm.trans hpid)
              subst pid'
              rcases hok.sound hh with ⟨p, hvp, hp_act⟩
              dsimp only at hp_act
              have hpp : (st p).pairIdx = pairIdx := (hst_idx p).1
              rw [hpp, hinv.cluster_eq p] at hp_act
              split_ifs at hp_act with hcond
              have hpideq : pid = (info p).selfId := (Option.some.inj hp_act).symm
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              have hsame := (hpart.interior_adj p v i (i + 1) hvp.symm hcond.1 hvj).1
              refine ⟨p, hvp.symm, hcond.1, hsame, hpideq, Or.inr ⟨hp2.2, ?_⟩⟩
              rw [(hout_eq_fields v).2.1, (hout_eq_fields p).2.1, (hbrem_char v hvb).2.1]
              exact hcond.2
          · have hpa := (hout_par v).1 hvb
            rw [hpa.1] at hpid
            rcases hinv.assigned_spec v j pid hvj hpid with ⟨p, hadj, hpl, hpc, rfl, hspec⟩
            refine ⟨p, hadj, hpl, hpc, rfl, ?_⟩
            rcases hspec with ⟨hfc, hfp, hrkp, huniq_u, huniq_v⟩ | ⟨hfc, hrklt⟩
            · left
              refine ⟨hpa.2.trans hfc, (hout_eq_fields p).2.2.2.trans hfp,
                (hout_eq_fields p).2.1.trans (hrkp.trans (hout_eq_fields v).2.1.symm),
                fun u' hu'v hu'l hu'fp hu'rk ↦ huniq_u u' hu'v hu'l
                  ((hout_eq_fields u').2.2.2.symm.trans hu'fp)
                  ((hout_eq_fields u').2.1.symm.trans (hu'rk.trans (hout_eq_fields v).2.1)),
                fun v' hpv' hv'l hv'fc hv'rk ↦ ?_⟩
              have hnb' : v' ∉ bRemFinset i r (fun x ↦ (st x).node) := fun hb' ↦ by
                have hji : j = i := Nat.succ.inj
                  (Option.some.inj (hv'l.symm.trans (hbrem_char v' hb').1))
                have hpl_i : (info p).interiorLvl = some i := hji ▸ hpl
                have hv'rk0 : (st v').node.rk = r := (hbrem_char v' hb').2.1
                have hv_rk0 : (st v).node.rk = r := by
                  rw [← (hout_eq_fields v).2.1, ← hv'rk, (hout_eq_fields v').2.1, hv'rk0]
                have hp_rk0 : (st p).node.rk = r := hrkp.trans hv_rk0
                by_cases hplk : (st p).node.locked = true
                · have hgt := (hinv.curr_layer_lock hpair p hpl_i).1 hplk
                  change r < (st p).node.rk at hgt; omega
                · have hlf : (st p).node.locked = false := Bool.eq_false_iff.mpr hplk
                  have hfp0 := ((hinv.curr_layer_lock hpair p hpl_i).2 hlf).2
                  rw [hfp0] at hfp; cases hfp
              exact huniq_v v' hpv' hv'l (((hout_par v').1 hnb').2.symm.trans hv'fc)
                ((hout_eq_fields v').2.1.symm.trans (hv'rk.trans (hout_eq_fields v).2.1))
            · right
              rw [(hout_eq_fields v).2.1, (hout_eq_fields p).2.1]
              exact ⟨hpa.2.trans hfc, hrklt⟩
        completed_has_parent := fun v j hvj hcomp ↦ by
          rw [(hout_eq_fields v).2.1] at hcomp
          have hp0 := hinv.completed_has_parent v j hvj hcomp
          have hnb : v ∉ bRemFinset i r (fun x ↦ (st x).node) := fun hb ↦ by
            have := (hbrem_char v hb).2.2; rw [this] at hp0; cases hp0
          rw [((hout_par v).1 hnb).1]; exact hp0 },
      fun v hv u hvu hui ↦ ?_⟩
    -- No remaining `v ∈ bRem(out)` can have a locked neighbor `u` at layer `i`!
    rw [(hout_eq_fields u).2.2.1]
    by_contra hlk
    have hlk_t : (st u).node.locked = true := by cases h : (st u).node.locked <;> simp_all
    have hurk : r < (st u).node.rk := (hinv.curr_layer_lock hpair u hui).1 hlk_t
    have hact_u : (if ((st u).node.cluster.interiorLvl == some (schedLayer T L (st u).pairIdx)) &&
        decide (schedRank L (st u).pairIdx < (st u).node.rk) then
          some (st u).node.cluster.selfId else none).isSome = true := by
      simp [(hst_idx u).1, hinv.cluster_eq u, hui, hurk, i, r]
    have hhs := hok.complete ⟨u, hvu, hact_u⟩
    rcases Option.isSome_iff_exists.mp hhs with ⟨pid, hpid⟩
    have hvb0 : v ∈ bRemFinset i r (fun x ↦ (st x).node) := by
      have hbt := (mem_bRemFinset_iff i r _ v).mp hv
      rw [isBRemNode_eq, (hout_eq_fields v).1, (hout_eq_fields v).2.1] at hbt
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hbt
      by_cases hb0 : v ∈ bRemFinset i r (fun x ↦ (st x).node)
      · exact hb0
      · have hp1 := ((hout_par v).1 hb0).1
        rw [hp1] at hbt
        exact (mem_bRemFinset_iff i r _ v).mpr (by
          rw [isBRemNode_eq, hinv.cluster_eq v]; simp [hbt.1.1, hbt.1.2, hbt.2])
    have hp2 := (hout_par v).2 hvb0
    rw [hpid] at hp2
    have hbt := (mem_bRemFinset_iff i r _ v).mp hv
    rw [isBRemNode_eq] at hbt
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hbt
    rw [hp2.1] at hbt; cases hbt.2
  -- Subphase 2 (`peelAllPhasesProtocol`): failure prob `≤ (L + 1) * errPhase`.
  have hf2 : ∀ s1, good1 s1 →
      (((peelAllPhasesProtocol T B L R K_peel hB).run G s1
        (((L + 1) * K_peel) * peelEpochRounds B L R)).toOuterMeasure
        {s2 | ¬ good2 s2}).toReal ≤ ((L + 1 : ℕ) : ℝ) * errPhase := by
    intro s1 ⟨hs1_idx, hs1_inv, hs1_nl⟩
    have hpeel := peelAllPhases_correct_whp hn hB hL hRpos hKpos hcard hR hpart hpair s1
      hs1_idx hs1_inv hs1_nl
    have hset : ({s2 | ¬ good2 s2} : Set _) =
        {st' | ¬ ((∀ v, (st' v).pairIdx = pairIdx) ∧
          BuildInv G M T B L info pairIdx (fun v ↦ (st' v).node) ∧
          (∀ v ∈ bRemFinset i r (fun v ↦ (st' v).node),
            ∀ u, G.Adj v u → (info u).interiorLvl = some i → (st' u).node.locked = false) ∧
          ∀ u ∈ aFreeFinset i (fun v ↦ (st' v).node),
            ((G.neighborFinset u).filter fun v ↦
              v ∈ bRemFinset i r (fun v ↦ (st' v).node)).card ≤ 1)} := by
      ext s2; simp only [Set.mem_ofPred_eq, good2, good1, and_assoc]
    rw [hset]
    exact hpeel
  -- Subphase 3a (`fastMatchDecayProtocol`): failure prob `≤ n ^ (-c)`.
  have hf3 : ∀ s2, good2 s2 →
      (((fastMatchDecayProtocol T B L).run G s2 (R * L)).toOuterMeasure
        {s3 | ¬ good3 s3}).toReal ≤ (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    intro s2 hs2
    rcases hs2 with ⟨⟨hs2_idx, hs2_inv, hs2_nl⟩, hs2_deg1⟩
    refine decayStepProtocol_failure_le G hn c L R hL hcard hR _ _ s2 good3 fun heard hok ↦ ?_
    refine ⟨s2, ⟨⟨hs2_idx, hs2_inv, hs2_nl⟩, hs2_deg1⟩, fun v ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · dsimp only; split_ifs
      · cases heard v <;> exact ⟨hs2_idx v, hs2_inv.cluster_eq v, rfl, rfl, rfl⟩
      · exact ⟨hs2_idx v, hs2_inv.cluster_eq v, rfl, rfl, rfl⟩
    · have hbf : isBRemNode (schedLayer T L pairIdx) (schedRank L pairIdx) (s2 v).node =
        false := by
        cases h : isBRemNode i r (s2 v).node
        · rfl
        · exfalso; exact hv ((mem_bRemFinset_iff i r _ v).mpr h)
      dsimp only; rw [hs2_idx v, hbf]
      exact ⟨rfl, rfl, rfl⟩
    · have hbt : isBRemNode (schedLayer T L pairIdx) (schedRank L pairIdx) (s2 v).node = true :=
        (mem_bRemFinset_iff i r _ v).mp hv
      have hvl : (info v).interiorLvl = some (i + 1) := by
        rw [isBRemNode_eq, hs2_inv.cluster_eq v] at hbt
        simp only [Bool.and_eq_true, beq_iff_eq] at hbt; exact hbt.1.1
      rcases hpart.interior_pred v i hvl with ⟨u₀, hvu₀, hu₀l, _⟩
      have hu₀_nl : (s2 u₀).node.locked = false := hs2_nl v hv u₀ hvu₀ hu₀l
      have hact_u₀ : (if isAFreeNode (schedLayer T L (s2 u₀).pairIdx) (s2 u₀).node then
          some (s2 u₀).node.cluster.selfId else none).isSome = true := by
        rw [hs2_idx u₀, isAFreeNode_eq, hs2_inv.cluster_eq u₀, hu₀l, hu₀_nl]; simp [i]
      have hhs := hok.complete ⟨u₀, hvu₀, hact_u₀⟩
      rcases Option.isSome_iff_exists.mp hhs with ⟨pid, hpid⟩
      rcases hok.sound hpid with ⟨p, hvp, hp_act⟩
      dsimp only at hp_act
      rw [hs2_idx p] at hp_act
      split_ifs at hp_act with hpaf
      have hpideq : pid = (info p).selfId := by
        have := (Option.some.inj hp_act).symm; rwa [hs2_inv.cluster_eq p] at this
      refine ⟨p, (mem_aFreeFinset_iff i _ p).mpr hpaf, hvp.symm, ?_⟩
      dsimp only; rw [hs2_idx v, hbt]; simp only [↓reduceIte, hpid, hpideq]
      exact ⟨trivial, trivial, trivial⟩
  -- Subphase 3b (`fastHandshakeProtocol`, deterministic!): failure prob `= 0` from `good3`!
  have hf4 : ∀ s3, good3 s3 →
      (((fastHandshakeProtocol T B L).run G s3 1).toOuterMeasure
        {st' | ¬ ((∀ v, (st' v).pairIdx = pairIdx + 1 ∧ (st' v).justMatched = false) ∧
          BuildInv G M T B L info (pairIdx + 1) (fun v ↦ (st' v).node))}).toReal ≤ 0 := by
    intro s3 ⟨s2, ⟨⟨hs2_idx, hs2_inv, hs2_nl⟩, hs2_deg1⟩, hs3_pres, hs3_notb, hs3_b⟩
    rw [fastHandshakeProtocol, detOneRoundProtocol_run]
    let tx : V → Option (Fin B → Bool) :=
      fun w ↦ if (s3 w).justMatched then (s3 w).node.parentId else none
    let out : V → SchedBuildState T B := fun v ↦
      let heard := radioDeliver G tx v
      let nd :=
        if isAFreeNode (schedLayer T L (s3 v).pairIdx) (s3 v).node &&
            (heard == some (s3 v).node.cluster.selfId) then
          { (s3 v).node with rk := schedRank L (s3 v).pairIdx, locked := true, isFastParent :=
            true }
        else (s3 v).node
      { node := nd, pairIdx := (s3 v).pairIdx + 1, justMatched := false }
    -- Prove `out` satisfies `BuildInv ... (pairIdx + 1)` deterministically!
    have hgood_out : (∀ v, (out v).pairIdx = pairIdx + 1 ∧ (out v).justMatched = false) ∧
        BuildInv G M T B L info (pairIdx + 1) (fun v ↦ (out v).node) := by
      -- Key 1-round collision-free handshake characterization for every `u ∈ aFreeFinset i s2`!
      have hhandshake : ∀ u ∈ aFreeFinset i (fun x ↦ (s2 x).node),
          (radioDeliver G tx u = some (info u).selfId ↔
            ∃ v ∈ bRemFinset i r (fun x ↦ (s2 x).node),
              G.Adj u v ∧ (s3 v).node.parentId = some (info u).selfId) := by
        intro u hu
        have hu_notb : u ∉ bRemFinset i r (fun x ↦ (s2 x).node) := fun hb ↦ by
          have h1 := (mem_aFreeFinset_iff i _ u).mp hu
          have h2 := (mem_bRemFinset_iff i r _ u).mp hb
          rw [isAFreeNode_eq, hs2_inv.cluster_eq u] at h1
          rw [isBRemNode_eq, hs2_inv.cluster_eq u] at h2
          simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
          rw [h1.1] at h2; cases h2.1.1
        have htx_u : tx u = none := by
          simp [tx, (hs3_notb u hu_notb).2.2]
        have htx_char : ∀ w, (tx w).isSome = true ↔ w ∈ bRemFinset i r (fun x ↦ (s2 x).node) :=
          fun w ↦ by
          by_cases hw : w ∈ bRemFinset i r (fun x ↦ (s2 x).node)
          · rcases hs3_b w hw with ⟨p, _, _, hp, _, hjm⟩
            simp [tx, hw, hjm, hp]
          · simp [tx, hw, (hs3_notb w hw).2.2]
        rw [radioDeliver_eq_some_iff]
        constructor
        · rintro ⟨_, v, huv, htv, _⟩
          have hvb : v ∈ bRemFinset i r (fun x ↦ (s2 x).node) := (htx_char v).mp (by simp [htv])
          rcases hs3_b v hvb with ⟨p, _, _, hp, _, hjm⟩
          have hpeq : (s3 v).node.parentId = some (info u).selfId := by
            simpa [tx, hjm] using htv
          exact ⟨v, hvb, huv, hpeq⟩
        · rintro ⟨v, hvb, huv, hpar⟩
          rcases hs3_b v hvb with ⟨p, _, _, _, _, hjm⟩
          refine ⟨htx_u, v, huv, by simp [tx, hjm, hpar], fun w huw htw ↦ ?_⟩
          have hwb : w ∈ bRemFinset i r (fun x ↦ (s2 x).node) := (htx_char w).mp htw
          have hle1 := hs2_deg1 u hu
          have hv_m : v ∈ (G.neighborFinset u).filter
              (fun x ↦ x ∈ bRemFinset i r (fun z ↦ (s2 z).node)) :=
            Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hvb⟩
          have hw_m : w ∈ (G.neighborFinset u).filter
              (fun x ↦ x ∈ bRemFinset i r (fun z ↦ (s2 z).node)) :=
            Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u w).mpr huw, hwb⟩
          exact Finset.card_le_one.mp hle1 w hw_m v hv_m
      -- Characterize newly elected fast parents `F_new`:
      let isNewFP (u : V) : Prop :=
        u ∈ aFreeFinset i (fun x ↦ (s2 x).node) ∧
        ∃ v ∈ bRemFinset i r (fun x ↦ (s2 x).node),
          G.Adj u v ∧ (s3 v).node.parentId = some (info u).selfId
      have hcond_iff : ∀ u : V,
          (isAFreeNode (schedLayer T L (s3 u).pairIdx) (s3 u).node &&
            (radioDeliver G tx u == some (s3 u).node.cluster.selfId)) = true ↔ isNewFP u :=
              fun u ↦ by
        have haf_eq : isAFreeNode (schedLayer T L (s3 u).pairIdx) (s3 u).node = true ↔
            u ∈ aFreeFinset i (fun x ↦ (s2 x).node) := by
          rw [(hs3_pres u).1, mem_aFreeFinset_iff, isAFreeNode_eq, isAFreeNode_eq,
            (hs3_pres u).2.1, (hs3_pres u).2.2.2.1, hs2_inv.cluster_eq u]
        simp only [Bool.and_eq_true, beq_iff_eq, haf_eq, (hs3_pres u).2.1]
        constructor
        · rintro ⟨hu, hdel⟩; exact ⟨hu, (hhandshake u hu).mp hdel⟩
        · rintro ⟨hu, hex⟩; exact ⟨hu, (hhandshake u hu).mpr hex⟩
      have hout_cl : ∀ v, (out v).node.cluster = info v := fun v ↦ by
        dsimp only [out]; split_ifs <;> exact (hs3_pres v).2.1
      have hout_par_eq : ∀ v, (out v).node.parentId = (s3 v).node.parentId ∧
          (out v).node.isFastChild = (s3 v).node.isFastChild := fun v ↦ by
        dsimp only [out]; split_ifs <;> exact ⟨rfl, rfl⟩
      have hout_rk_lock : ∀ u,
          (isNewFP u → (out u).node.rk = r ∧ (out u).node.locked = true ∧
            (out u).node.isFastParent = true) ∧
          (¬ isNewFP u →
            (out u).node.rk = (s2 u).node.rk ∧ (out u).node.locked = (s2 u).node.locked ∧
            (out u).node.isFastParent = (s2 u).node.isFastParent) := fun u ↦ by
        constructor
        · intro hfp
          have ht := (hcond_iff u).mpr hfp
          dsimp only [out]; rw [ht]; simp only [↓reduceIte, (hs3_pres u).1]
          exact ⟨rfl, trivial, trivial⟩
        · intro hnfp
          have hf : (isAFreeNode (schedLayer T L (s3 u).pairIdx) (s3 u).node &&
              (radioDeliver G tx u == some (s3 u).node.cluster.selfId)) = false := by
            cases h : (isAFreeNode (schedLayer T L (s3 u).pairIdx) (s3 u).node &&
              (radioDeliver G tx u == some (s3 u).node.cluster.selfId))
            · rfl
            · exfalso; exact hnfp ((hcond_iff u).mp h)
          dsimp only [out]; rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨(hs3_pres u).2.2.1, (hs3_pres u).2.2.2.1, (hs3_pres u).2.2.2.2⟩
      have hsub_mono : ∀ depth u, subtreeSet info (fun x ↦ (s2 x).node) depth u ⊆
          subtreeSet info (fun x ↦ (out x).node) depth u := by
        intro depth
        induction depth with
        | zero => intro u; rw [subtreeSet_zero, subtreeSet_zero]
        | succ depth ih =>
          intro u x hx
          rw [subtreeSet_succ] at hx ⊢
          simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and] at hx ⊢
          rcases hx with rfl | ⟨v, ⟨hvl, hvp⟩, hxv⟩
          · exact Or.inl rfl
          · right
            refine ⟨v, ⟨hvl, ?_⟩, ih v hxv⟩
            have hnb : v ∉ bRemFinset i r (fun x ↦ (s2 x).node) := fun hb ↦ by
              have hbt := (mem_bRemFinset_iff i r _ v).mp hb
              rw [isBRemNode_eq] at hbt
              simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hbt
              rw [hbt.2] at hvp; cases hvp
            rw [(hout_par_eq v).1, (hs3_notb v hnb).1, hvp]
      have hbrem_char : ∀ v, v ∈ bRemFinset i r (fun x ↦ (s2 x).node) →
          (info v).interiorLvl = some (i + 1) ∧ (s2 v).node.rk = r ∧
            (s2 v).node.parentId = none := by
        intro v hv
        have hbt := (mem_bRemFinset_iff i r _ v).mp hv
        rw [isBRemNode_eq, hs2_inv.cluster_eq v] at hbt
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hbt
        exact ⟨hbt.1.1, hbt.1.2, hbt.2⟩
      have hafree_char : ∀ u, u ∈ aFreeFinset i (fun x ↦ (s2 x).node) →
          (info u).interiorLvl = some i ∧ (s2 u).node.locked = false := by
        intro u hu
        have h1 := (mem_aFreeFinset_iff i _ u).mp hu
        rw [isAFreeNode_eq, hs2_inv.cluster_eq u] at h1
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
        exact h1
      -- Arithmetic on `(pairIdx + 1) / (L + 1)` and `(pairIdx + 1) % (L + 1)`:
      have hdiv_step :
          (pairIdx % (L + 1) < L ∧ (pairIdx + 1) / (L + 1) = pairIdx / (L + 1) ∧
            (pairIdx + 1) % (L + 1) = pairIdx % (L + 1) + 1) ∨
          (pairIdx % (L + 1) = L ∧ (pairIdx + 1) / (L + 1) = pairIdx / (L + 1) + 1 ∧
            (pairIdx + 1) % (L + 1) = 0) := by
        have hmod : pairIdx % (L + 1) ≤ L :=
          Nat.lt_succ_iff.mp (Nat.mod_lt pairIdx (Nat.succ_pos L))
        by_cases hlt : pairIdx % (L + 1) < L
        · left
          have h1 : pairIdx = (L + 1) * (pairIdx / (L + 1)) + pairIdx % (L + 1) :=
            (Nat.div_add_mod pairIdx (L + 1)).symm
          refine ⟨hlt, ?_, ?_⟩
          · have : pairIdx + 1 = (pairIdx % (L + 1) + 1) + (L + 1) * (pairIdx / (L + 1)) := by omega
            rw [this, Nat.add_mul_div_left _ _ (Nat.succ_pos L), Nat.div_eq_of_lt (by omega),
              zero_add]
          · have : pairIdx + 1 = (pairIdx % (L + 1) + 1) + (L + 1) * (pairIdx / (L + 1)) := by omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        · right
          have heq : pairIdx % (L + 1) = L := by omega
          have h1 : pairIdx + 1 = (L + 1) * (pairIdx / (L + 1) + 1) := by
            have := Nat.div_add_mod pairIdx (L + 1)
            rw [mul_add, mul_one]; omega
          refine ⟨heq, ?_, ?_⟩
          · rw [h1, Nat.mul_div_right _ (Nat.succ_pos L)]
          · rw [h1, Nat.mul_mod_right]
      refine ⟨fun v ↦ ⟨by simp [out, (hs3_pres v).1], rfl⟩,
        { cluster_eq := hout_cl
          subtree_ge := fun u j huj ↦ by
            by_cases hfp : isNewFP u
            · rcases hfp with ⟨huaf, v, hvb, huv, hpar⟩
              have hji : j = i := Option.some.inj (huj.symm.trans (hafree_char u huaf).1)
              subst hji
              rw [((hout_rk_lock u).1 ⟨huaf, v, hvb, huv, hpar⟩).1]
              have hi_le : i ≤ T := by rw [hi_eq]; exact Nat.sub_le T _
              have hdepth : T + 1 - i = (T + 1 - (i + 1)) + 1 := by omega
              rw [hdepth]
              let ch := Finset.univ.filter fun w : V ↦
                (info w).interiorLvl = some (i + 1) ∧ (out w).node.parentId = some (info u).selfId
              have hv_ch : v ∈ ch := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (hbrem_char v hvb).1, (hout_par_eq v).1.trans hpar⟩
              have h1 := Finset.single_le_sum
                (f := fun w ↦ (subtreeSet info (fun x ↦ (out x).node) (T + 1 - (i + 1)) w).card)
                (fun _ _ ↦ Nat.zero_le _) hv_ch
              have hv_ge : 2 ^ r ≤
                (subtreeSet info (fun x ↦ (out x).node) (T + 1 - (i + 1)) v).card := by
                have h2 := hs2_inv.subtree_ge v (i + 1) (hbrem_char v hvb).1
                rw [(hbrem_char v hvb).2.1] at h2
                exact h2.trans (Finset.card_le_card (hsub_mono _ v))
              have hbase := subtreeSet_card_ge info (fun x ↦ (out x).node) hpart.ids_injective
                (T + 1 - (i + 1)) u i huj
              dsimp only [ch] at h1
              omega
            · rw [((hout_rk_lock u).2 hfp).1]
              exact (hs2_inv.subtree_ge u j huj).trans (Finset.card_le_card (hsub_mono _ u))
          nonInt := fun v hv ↦ by
            have hnfp : ¬ isNewFP v := fun ⟨haf, _⟩ ↦ by
              have := (hafree_char v haf).1; rw [hv] at this; cases this
            have hnb : v ∉ bRemFinset i r (fun x ↦ (s2 x).node) := fun hb ↦ by
              have := (hbrem_char v hb).1; rw [hv] at this; cases this
            have h0 := hs2_inv.nonInt v hv
            have hrl := (hout_rk_lock v).2 hnfp
            exact ⟨hrl.1.trans h0.1, hrl.2.1.trans h0.2.1,
              (hout_par_eq v).1.trans ((hs3_notb v hnb).1.trans h0.2.2.1),
              (hout_par_eq v).2.trans ((hs3_notb v hnb).2.1.trans h0.2.2.2.1),
              hrl.2.2.trans h0.2.2.2.2⟩
          lvl0 := fun v hv ↦ by
            have hnb : v ∉ bRemFinset i r (fun x ↦ (s2 x).node) := fun hb ↦ by
              have := (hbrem_char v hb).1; rw [hv] at this; cases this
            exact ⟨(hout_par_eq v).1.trans ((hs3_notb v hnb).1.trans (hs2_inv.lvl0 v hv).1),
              (hout_par_eq v).2.trans ((hs3_notb v hnb).2.1.trans (hs2_inv.lvl0 v hv).2)⟩
          unprocessed_below := fun v j hvj hj ↦ by
            have hle_div : pairIdx / (L + 1) ≤ (pairIdx + 1) / (L + 1) := by
              rcases hdiv_step with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
            have hnb : v ∉ bRemFinset i r (fun x ↦ (s2 x).node) := fun hb ↦ by
              have := (hbrem_char v hb).1; rw [hvj] at this; cases this; omega
            have h0 := hs2_inv.unprocessed_below v j hvj (by omega)
            refine ⟨(hout_par_eq v).1.trans ((hs3_notb v hnb).1.trans h0.1),
              (hout_par_eq v).2.trans ((hs3_notb v hnb).2.1.trans h0.2.1), fun hj' ↦ ?_⟩
            have hnfp : ¬ isNewFP v := fun ⟨haf, _⟩ ↦ by
              have := (hafree_char v haf).1; rw [hvj] at this; cases this; omega
            have hrl := (hout_rk_lock v).2 hnfp
            have h0' := h0.2.2 (by omega)
            exact ⟨hrl.1.trans h0'.1, hrl.2.1.trans h0'.2.1, hrl.2.2.trans h0'.2.2⟩
          curr_layer_lock := fun hlt u hui ↦ by
            rw [schedLayer_eq] at hui
            rw [schedRank_eq]
            rcases hdiv_step with ⟨hmod_lt, hd_eq, hm_eq⟩ | ⟨hmod_eq, hd_eq, hm_eq⟩
            · -- Stay on the same layer `i`, rank decreases from `r` to `r - 1`!
              rw [hd_eq] at hui; rw [hm_eq]
              have hui' : (info u).interiorLvl = some i := by rw [hi_eq]; exact hui
              by_cases hfp : isNewFP u
              · have hrl := (hout_rk_lock u).1 hfp
                exact ⟨fun _ ↦ by rw [hrl.1]; omega, fun hf ↦ by rw [hrl.2.1] at hf; cases hf⟩
              · have hrl := (hout_rk_lock u).2 hfp
                have h0 := hs2_inv.curr_layer_lock hpair u hui'
                rw [hrl.1, hrl.2.1, hrl.2.2]
                exact ⟨fun ht ↦ by have := h0.1 ht; omega, h0.2⟩
            · -- Advance to layer `i - 1`, rank resets to `L`! All nodes at `i - 1` unprocessed!
              rw [hd_eq] at hui
              have hdiv_le : (pairIdx + 1) / (L + 1) ≤ T :=
                Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
              have hlt_unp : T - (pairIdx / (L + 1) + 1) < T - pairIdx / (L + 1) := by omega
              have h0 := (hs2_inv.unprocessed_below u _ hui (by omega)).2.2 hlt_unp
              have hnfp : ¬ isNewFP u := fun ⟨haf, _⟩ ↦ by
                have hji : i = T - (pairIdx / (L + 1) + 1) :=
                  Option.some.inj ((hafree_char u haf).1.symm.trans hui)
                omega
              have hrl := (hout_rk_lock u).2 hnfp
              rw [hrl.1, hrl.2.1, hrl.2.2]
              exact ⟨fun ht ↦ (by rw [h0.2.1] at ht; cases ht), fun _ ↦ ⟨h0.1, h0.2.2⟩⟩
          assigned_spec := fun v j pid hvj hpid ↦ by
            rw [(hout_par_eq v).1] at hpid
            by_cases hvb : v ∈ bRemFinset i r (fun x ↦ (s2 x).node)
            · -- Newly matched fast child `v ∈ bRem`!
              have hji : j = i := by
                have := (hbrem_char v hvb).1; rw [hvj] at this
                exact Nat.succ.inj (Option.some.inj this)
              subst hji
              rcases hs3_b v hvb with ⟨p, hpaf, hpv, hppar, hvfc, _⟩
              have hpideq : pid = (info p).selfId := Option.some.inj (hpid.symm.trans hppar)
              have hp_new : isNewFP p := ⟨hpaf, v, hvb, hpv, hppar⟩
              have hv_notnew : ¬ isNewFP v := fun ⟨haf, _⟩ ↦ by
                have := (hafree_char v haf).1; rw [hvj] at this; cases this
              have hv_rk : (out v).node.rk = r :=
                ((hout_rk_lock v).2 hv_notnew).1.trans (hbrem_char v hvb).2.1
              have hp_rl := (hout_rk_lock p).1 hp_new
              have hpl := (hafree_char p hpaf).1
              have hsame := (hpart.interior_adj p v i (i + 1) hpv hpl hvj).1
              refine ⟨p, hpv, hpl, hsame, hpideq, Or.inl ⟨(hout_par_eq v).2.trans hvfc,
                hp_rl.2.2, hp_rl.1.trans hv_rk.symm, fun u' hu'v hu'l hu'fp hu'rk ↦ ?_,
                fun v' hpv' hv'l hv'fc hv'rk ↦ ?_⟩⟩
              · -- Uniqueness of fast parent `u'` adjacent to `v`:
                have hu'_nl : (s2 u').node.locked = false := hs2_nl v hvb u' hu'v.symm hu'l
                have hu'_new : isNewFP u' := by
                  by_contra hnf
                  have hfp0 := ((hs2_inv.curr_layer_lock hpair u' hu'l).2 hu'_nl).2
                  rw [((hout_rk_lock u').2 hnf).2.2, hfp0] at hu'fp; cases hu'fp
                rcases hu'_new with ⟨hu'af, v', hv'b, hu'v', hv'par⟩
                have hle1 := hs2_deg1 u' hu'af
                have hv_eq_v' : v' = v := Finset.card_le_one.mp hle1
                  v' (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u' v').mpr hu'v', hv'b⟩)
                  v (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u' v).mpr hu'v, hvb⟩)
                subst hv_eq_v'
                rw [hppar] at hv'par
                exact (hpart.ids_injective (Option.some.inj hv'par)).symm
              · -- Uniqueness of fast child `v'` adjacent to `p`:
                have hv'_b : v' ∈ bRemFinset i r (fun x ↦ (s2 x).node) := by
                  by_contra hnb'
                  have hv'fc0 : (s2 v').node.isFastChild = true :=
                    ((hout_par_eq v').2.trans (hs3_notb v' hnb').2.1).symm.trans hv'fc
                  have hv'_notnew : ¬ isNewFP v' := fun ⟨haf, _⟩ ↦ by
                    have := (hafree_char v' haf).1; rw [hv'l] at this; cases this
                  have hv'rk0 : (s2 v').node.rk = r :=
                    ((hout_rk_lock v').2 hv'_notnew).1.symm.trans (hv'rk.trans hv_rk)
                  -- `v'` had a parent in `s2` with `isFastChild = true`, so its parent `p'` had
                  -- `rk p' = r` and `isFastParent = true`, impossible by `curr_layer_lock`!
                  have hv'p_some : (s2 v').node.parentId ≠ none := fun hpn ↦
                    hnb' ((mem_bRemFinset_iff i r _ v').mpr (by
                      rw [isBRemNode_eq, hs2_inv.cluster_eq v']; simp [hv'l, hv'rk0, hpn]))
                  rcases Option.ne_none_iff_exists'.mp hv'p_some with ⟨pid', hpid'⟩
                  rcases hs2_inv.assigned_spec v' i pid' hv'l hpid' with
                    ⟨p', _, hp'l, _, _, ⟨_, hp'fp, hp'rk, _, _⟩ | ⟨hfc_f, _⟩⟩
                  · by_cases hp'lk : (s2 p').node.locked = true
                    · have hgt := (hs2_inv.curr_layer_lock hpair p' hp'l).1 hp'lk
                      change r < (s2 p').node.rk at hgt; omega
                    · have hlf : (s2 p').node.locked = false := Bool.eq_false_iff.mpr hp'lk
                      have hfp0 := ((hs2_inv.curr_layer_lock hpair p' hp'l).2 hlf).2
                      rw [hfp0] at hp'fp; cases hp'fp
                  · rw [hfc_f] at hv'fc0; cases hv'fc0
                exact Finset.card_le_one.mp (hs2_deg1 p hpaf)
                  v' (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset p v').mpr hpv', hv'_b⟩)
                  v (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset p v).mpr hpv, hvb⟩)
            · -- Previously assigned node `v ∉ bRem`!
              rw [(hs3_notb v hvb).1] at hpid
              rcases hs2_inv.assigned_spec v j pid hvj hpid with ⟨p, hadj, hpl, hpc, rfl, hspec⟩
              have hv_notnew : ¬ isNewFP v := fun ⟨haf, _⟩ ↦ by
                have h1 := (hafree_char v haf).1
                have hji : j + 1 = i := Option.some.inj (hvj.symm.trans h1)
                have hdiv_le : pairIdx / (L + 1) ≤ T :=
                  Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
                have h0 := hs2_inv.unprocessed_below v (j + 1) hvj (by omega)
                rw [h0.1] at hpid; cases hpid
              have hv_rk : (out v).node.rk = (s2 v).node.rk := ((hout_rk_lock v).2 hv_notnew).1
              have hv_fc : (out v).node.isFastChild = (s2 v).node.isFastChild :=
                (hout_par_eq v).2.trans (hs3_notb v hvb).2.1
              refine ⟨p, hadj, hpl, hpc, rfl, ?_⟩
              rcases hspec with ⟨hfc, hfp, hrkp, huniq_u, huniq_v⟩ | ⟨hfc, hrklt⟩
              · have hp_notnew : ¬ isNewFP p := fun ⟨haf, _⟩ ↦ by
                  have hlk := (hafree_char p haf).2
                  have h1 := ((hs2_inv.curr_layer_lock hpair p (hafree_char p haf).1).2 hlk).2
                  rw [h1] at hfp; cases hfp
                have hprl := (hout_rk_lock p).2 hp_notnew
                left
                refine ⟨hv_fc.trans hfc, hprl.2.2.trans hfp, hprl.1.trans (hrkp.trans hv_rk.symm),
                  fun u' hu'v hu'l hu'fp hu'rk ↦ ?_, fun v' hpv' hv'l hv'fc hv'rk ↦ ?_⟩
                · -- Could `u'` be a newly created fast parent at `(i, r)`?
                  have hu'_notnew : ¬ isNewFP u' := fun hnf ↦ by
                    have hji : j = i := Option.some.inj (hu'l.symm.trans (hafree_char u' hnf.1).1)
                    subst hji
                    have hrk_u' := ((hout_rk_lock u').1 hnf).1
                    -- Then `(s2 p).node.rk = r`, contradicting `curr_layer_lock` for locked `p`!
                    by_cases hplk : (s2 p).node.locked = true
                    · have hgt := (hs2_inv.curr_layer_lock hpair p hpl).1 hplk
                      change r < (s2 p).node.rk at hgt; omega
                    · have hlf : (s2 p).node.locked = false := Bool.eq_false_iff.mpr hplk
                      have hfp0 := ((hs2_inv.curr_layer_lock hpair p hpl).2 hlf).2
                      rw [hfp0] at hfp; cases hfp
                  have hu'rl := (hout_rk_lock u').2 hu'_notnew
                  exact huniq_u u' hu'v hu'l (hu'rl.2.2.symm.trans hu'fp)
                    (hu'rl.1.symm.trans (hu'rk.trans hv_rk))
                · have hv'_notb : v' ∉ bRemFinset i r (fun x ↦ (s2 x).node) := fun hb' ↦ by
                    have hji : j = i := by
                      have := (hbrem_char v' hb').1; rw [hv'l] at this
                      exact Nat.succ.inj (Option.some.inj this)
                    subst hji
                    have hv'_notnew : ¬ isNewFP v' := fun ⟨haf, _⟩ ↦ by
                      have := (hafree_char v' haf).1; rw [hv'l] at this; cases this
                    have hv'rk := ((hout_rk_lock v').2 hv'_notnew).1.trans (hbrem_char v' hb').2.1
                    by_cases hplk : (s2 p).node.locked = true
                    · have hgt := (hs2_inv.curr_layer_lock hpair p hpl).1 hplk
                      change r < (s2 p).node.rk at hgt; omega
                    · have hlf : (s2 p).node.locked = false := Bool.eq_false_iff.mpr hplk
                      have hfp0 := ((hs2_inv.curr_layer_lock hpair p hpl).2 hlf).2
                      rw [hfp0] at hfp; cases hfp
                  have hv'_notnew : ¬ isNewFP v' := fun ⟨haf, _⟩ ↦ by
                    have h1 := (hafree_char v' haf).1
                    have hji : j + 1 = i := Option.some.inj (hv'l.symm.trans h1)
                    have hdiv_le : pairIdx / (L + 1) ≤ T :=
                      Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
                    have h0 := hs2_inv.unprocessed_below v' (j + 1) hv'l (by omega)
                    have := ((hout_par_eq v').2.trans (hs3_notb v' hv'_notb).2.1).symm.trans hv'fc
                    rw [h0.2.1] at this; cases this
                  exact huniq_v v' hpv' hv'l
                    (((hout_par_eq v').2.trans (hs3_notb v' hv'_notb).2.1).symm.trans hv'fc)
                    (((hout_rk_lock v').2 hv'_notnew).1.symm.trans (hv'rk.trans hv_rk))
              · right
                refine ⟨hv_fc.trans hfc, ?_⟩
                by_cases hpn : isNewFP p
                · have hlk := (hafree_char p hpn.1).2
                  have hrk0 := ((hs2_inv.curr_layer_lock hpair p (hafree_char p hpn.1).1).2 hlk).1
                  omega
                · rw [((hout_rk_lock p).2 hpn).1, hv_rk]; exact hrklt
          completed_has_parent := fun v j hvj hcomp ↦ by
            rw [(hout_par_eq v).1]
            by_cases hvb : v ∈ bRemFinset i r (fun x ↦ (s2 x).node)
            · rcases hs3_b v hvb with ⟨p, _, _, hp, _, _⟩; simp [hp]
            · rw [(hs3_notb v hvb).1]
              have hv_notnew : ¬ isNewFP v := fun hfp ↦ by
                have h1 := (hafree_char v hfp.1).1
                have hji : j + 1 = i := Option.some.inj (hvj.symm.trans h1)
                have hrkv : (out v).node.rk = r := ((hout_rk_lock v).1 hfp).1
                rcases hcomp with hpeq | ⟨hlt, hgt | ⟨hjeq, hrgt⟩⟩
                · have hdiv_end : (pairIdx + 1) / (L + 1) = T + 1 := by
                    rw [hpeq, Nat.mul_div_left _ (Nat.succ_pos L)]
                  rcases hdiv_step with ⟨_, hd, _⟩ | ⟨_, hd, _⟩ <;> omega
                · rw [schedLayer_eq] at hgt
                  rcases hdiv_step with ⟨_, hd, _⟩ | ⟨_, hd, _⟩ <;> omega
                · rw [schedLayer_eq] at hjeq; rw [schedRank_eq] at hrgt
                  rcases hdiv_step with ⟨_, hd, _⟩ | ⟨_, hd, hm⟩
                  · omega
                  · rw [hm, Nat.sub_zero, hrkv] at hrgt; omega
              have hv_rk : (out v).node.rk = (s2 v).node.rk := ((hout_rk_lock v).2 hv_notnew).1
              rw [hv_rk] at hcomp
              have hv_rk_le : (s2 v).node.rk ≤ L := hs2_inv.rk_le hcard v
              -- Either already completed at `pairIdx`, or `(j = i ∧ rk = r)` (which had a parent
              -- since `v ∉ bRem`)!
              by_cases hjeq : j = i ∧ (s2 v).node.rk = r
              · by_contra hpn
                have hnone : (s2 v).node.parentId = none := by
                  cases h : (s2 v).node.parentId
                  · rfl
                  · rw [h] at hpn; simp at hpn
                exact hvb ((mem_bRemFinset_iff i r _ v).mpr (by
                  rw [isBRemNode_eq, hs2_inv.cluster_eq v]; simp [hjeq.1 ▸ hvj, hjeq.2, hnone]))
              · refine hs2_inv.completed_has_parent v j hvj (Or.inr ⟨hpair, ?_⟩)
                rcases hcomp with hpeq | ⟨hlt, hgt | ⟨hje, hrgt⟩⟩
                · have hdiv_end : pairIdx / (L + 1) = T ∧ pairIdx % (L + 1) = L := by
                    have h1 := Nat.div_add_mod pairIdx (L + 1)
                    rcases hdiv_step with ⟨hltm, hd, _⟩ | ⟨heqm, hd, _⟩
                    · exfalso
                      have : (pairIdx + 1) % (L + 1) = 0 := by rw [hpeq]; exact Nat.mul_mod_left _ _
                      omega
                    · have : (pairIdx + 1) / (L + 1) = T + 1 := by
                        rw [hpeq, Nat.mul_div_left _ (Nat.succ_pos L)]
                      omega
                  by_cases hj0 : j = 0
                  · right; refine ⟨by omega, ?_⟩
                    have : r = 0 := by omega
                    have : (s2 v).node.rk ≠ 0 := fun h0 ↦ hjeq ⟨by omega, by omega⟩
                    omega
                  · left; omega
                · rw [schedLayer_eq] at hgt
                  rcases hdiv_step with ⟨_, hd, _⟩ | ⟨heqm, hd, _⟩
                  · left; omega
                  · by_cases hj_gt : i < j
                    · left; exact hj_gt
                    · have hji' : j = i := by omega
                      right; refine ⟨hji', ?_⟩
                      have : r = 0 := by omega
                      have : (s2 v).node.rk ≠ 0 := fun h0 ↦ hjeq ⟨hji', by omega⟩
                      omega
                · rw [schedLayer_eq] at hje; rw [schedRank_eq] at hrgt
                  rcases hdiv_step with ⟨hltm, hd, hm⟩ | ⟨heqm, hd, hm⟩
                  · right; refine ⟨by omega, ?_⟩
                    have : (s2 v).node.rk ≠ r := fun h ↦ hjeq ⟨by omega, h⟩
                    omega
                  · rw [hm] at hrgt; omega }⟩
    let badNext : Set (V → SchedBuildState T B) :=
      {st' | ¬ ((∀ v, (st' v).pairIdx = pairIdx + 1 ∧ (st' v).justMatched = false) ∧
        BuildInv G M T B L info (pairIdx + 1) (fun v ↦ (st' v).node))}
    have h0 : (PMF.pure out).toOuterMeasure badNext = 0 := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_eq_zero_iff.mpr fun y ↦ ?_
      by_cases hy : y = out
      · subst hy; simp [Set.indicator_of_notMem, badNext, hgood_out]
      · by_cases hm : y ∈ badNext
        · simp [Set.indicator_of_mem hm, PMF.pure_apply, hy]
        · simp [Set.indicator_of_notMem hm]
    change ((PMF.pure out).toOuterMeasure badNext).toReal ≤ 0
    rw [h0, ENNReal.toReal_zero]
  -- Combine all 4 subphases via `toOuterMeasure_bind_failure_toReal_le`.
  rw [schedLayerRankProtocol, schedLayerRankRounds, hseq4, hseq3, hseq2]
  have hb4 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    ((((absorbHigherRankProtocol T B L).run G st (R * L)).bind
        fun s1 ↦ (peelAllPhasesProtocol T B L R K_peel hB).run G s1
          (((L + 1) * K_peel) * peelEpochRounds B L R)).bind
      fun s2 ↦ (fastMatchDecayProtocol T B L).run G s2 (R * L))
    (fun s3 ↦ (fastHandshakeProtocol T B L).run G s3 1)
    {s3 | good3 s3}
    {st' | ¬ ((∀ v, (st' v).pairIdx = pairIdx + 1 ∧ (st' v).justMatched = false) ∧
      BuildInv G M T B L info (pairIdx + 1) (fun v ↦ (st' v).node))}
    le_rfl (fun s3 _ hs3 ↦ hf4 s3 hs3)
  have hb3 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (((absorbHigherRankProtocol T B L).run G st (R * L)).bind
      fun s1 ↦ (peelAllPhasesProtocol T B L R K_peel hB).run G s1
        (((L + 1) * K_peel) * peelEpochRounds B L R))
    (fun s2 ↦ (fastMatchDecayProtocol T B L).run G s2 (R * L))
    {s2 | good2 s2} {s3 | ¬ good3 s3}
    (by positivity : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ (-(c : ℝ)))
    (fun s2 _ hs2 ↦ hf3 s2 hs2)
  have hb2 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    ((absorbHigherRankProtocol T B L).run G st (R * L))
    (fun s1 ↦ (peelAllPhasesProtocol T B L R K_peel hB).run G s1
      (((L + 1) * K_peel) * peelEpochRounds B L R))
    {s1 | good1 s1} {s2 | ¬ good2 s2}
    (by positivity : (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) * errPhase)
    (fun s1 _ hs1 ↦ hf2 s1 hs1)
  have hc3 : ({s3 | good3 s3} : Set _)ᶜ = {s3 | ¬ good3 s3} := rfl
  have hc2 : ({s2 | good2 s2} : Set _)ᶜ = {s2 | ¬ good2 s2} := rfl
  have hc1 : ({s1 | good1 s1} : Set _)ᶜ = {s1 | ¬ good1 s1} := rfl
  rw [hc3] at hb4; rw [hc2] at hb3; rw [hc1] at hb2
  linarith

/-- **Main Distributed `GPX05` / `GHK13` Schedule Construction Theorem**: running
`buildScheduleProtocol T B L R K_peel` for `buildScheduleRounds T B L R K_peel` (`= O(T * log^6 n)`)
rounds on any `PartitionGood` clustering `info` outputs `ScheduleGood` w.h.p.! -/
theorem buildScheduleProtocol_correct_whp {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : 2 ≤ Fintype.card V)
    {M : Finset V} {T B L R K_peel c : ℕ}
    (hB : 0 < B) (hL : 1 ≤ L) (hRpos : 0 < R) (hKpos : 0 < K_peel)
    (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R : ℝ))
    {info : V → ClusterNodeInfo T B} (hpart : PartitionGood G M T B info) :
    let δ : ℝ := ((6 * B + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ))
    let errPhase : ℝ := (31 / 32 : ℝ) ^ K_peel * (Fintype.card V : ℝ) +
      ((K_peel : ℝ) + (Fintype.card V : ℝ) * (K_peel : ℝ) +
        (Fintype.card V : ℝ) * ((K_peel : ℝ) ^ 2)) * δ
    (((buildScheduleProtocol T B L R K_peel hB).run G info
      (buildScheduleRounds T B L R K_peel)).toOuterMeasure
      {sched | ¬ ScheduleGood G M T B L info sched}).toReal ≤
      (((T + 1) * (L + 1) : ℕ) : ℝ) *
        (((L + 1 : ℕ) : ℝ) * errPhase + 2 * (Fintype.card V : ℝ) ^ (-(c : ℝ))) := by
  classical
  intro δ errPhase
  have hDpos : 0 < schedLayerRankRounds B L R K_peel := by
    unfold schedLayerRankRounds; omega
  rw [buildScheduleProtocol, buildScheduleRounds, RadioProtocol.mapOutput_run,
    RadioProtocol.comapInput_run, radioIterate_run_eq_iterBind _ _ hDpos,
    PMF.toOuterMeasure_map_apply]
  let initSt : V → SchedBuildState T B := fun v ↦
    { node := { cluster := info v, rk := 0, locked := false, parentId := none,
                isFastChild := false, isFastParent := false },
      pairIdx := 0, justMatched := false }
  let stepErr : ℝ := ((L + 1 : ℕ) : ℝ) * errPhase + 2 * (Fintype.card V : ℝ) ^ (-(c : ℝ))
  let GoodPair (p : ℕ) (st : V → SchedBuildState T B) : Prop :=
    (∀ v, (st v).pairIdx = p ∧ (st v).justMatched = false) ∧
    BuildInv G M T B L info p (fun v ↦ (st v).node)
  have hinit : GoodPair 0 initSt := by
    refine ⟨fun _ ↦ ⟨rfl, rfl⟩,
      { cluster_eq := fun _ ↦ rfl
        subtree_ge := fun u j _ ↦ by
          have h1 : 1 ≤ (subtreeSet info (fun x ↦ (initSt x).node) (T + 1 - j) u).card := by
            cases T + 1 - j with
            | zero => rw [subtreeSet_zero]; simp
            | succ d => rw [subtreeSet_succ]; exact Finset.card_pos.mpr ⟨u,
              Finset.mem_insert_self _ _⟩
          have hpow : 2 ^ (initSt u).node.rk = 1 := rfl
          rw [hpow]; exact h1
        nonInt := fun _ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩
        lvl0 := fun _ _ ↦ ⟨rfl, rfl⟩
        unprocessed_below := fun _ _ _ _ ↦ ⟨rfl, rfl, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
        curr_layer_lock := fun _ _ _ ↦ ⟨fun h ↦ (by cases h), fun _ ↦ ⟨rfl, rfl⟩⟩
        assigned_spec := fun _ _ _ _ h ↦ by cases h
        completed_has_parent := fun v j hvj hcomp ↦ by
          rcases hcomp with hpeq | ⟨_, hgt | ⟨_, hrgt⟩⟩
          · exfalso; have : 0 < (T + 1) * (L + 1) :=
              Nat.mul_pos (Nat.succ_pos T) (Nat.succ_pos L); omega
          · rw [schedLayer_eq, Nat.zero_div, Nat.sub_zero] at hgt
            have hd := (hpart.interior_nonBoundary v (j + 1) hvj).2; omega
          · rw [schedRank_eq, Nat.zero_mod, Nat.sub_zero] at hrgt
            change L < 0 at hrgt; omega }⟩
  have hind : ∀ p ≤ (T + 1) * (L + 1),
      ((iterBind (fun y ↦ (schedLayerRankProtocol T B L R K_peel hB).run G y
          (schedLayerRankRounds B L R K_peel)) p initSt).toOuterMeasure
        {st | ¬ GoodPair p st}).toReal ≤ (p : ℝ) * stepErr := by
    intro p
    induction p with
    | zero =>
      intro _
      have h0 : (PMF.pure initSt).toOuterMeasure {st | ¬ GoodPair 0 st} = 0 := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_eq_zero_iff.mpr fun y ↦ ?_
        by_cases hy : y = initSt
        · subst hy; simp [Set.indicator_of_notMem, hinit]
        · by_cases hm : y ∈ ({st | ¬ GoodPair 0 st} : Set _)
          · simp [Set.indicator_of_mem hm, PMF.pure_apply, hy]
          · simp [Set.indicator_of_notMem hm]
      simp [iterBind_zero, h0]
    | succ p ih =>
      intro hp
      rw [iterBind_succ]
      have hb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        (iterBind (fun y ↦ (schedLayerRankProtocol T B L R K_peel hB).run G y
          (schedLayerRankRounds B L R K_peel)) p initSt)
        (fun y ↦ (schedLayerRankProtocol T B L R K_peel hB).run G y
          (schedLayerRankRounds B L R K_peel))
        {st | GoodPair p st} {st' | ¬ GoodPair (p + 1) st'} (by positivity : (0 : ℝ) ≤ stepErr)
        (fun st _ ⟨hidx, hinv⟩ ↦ schedLayerRank_step_whp hn hB hL hRpos hKpos hcard hR hpart
          (by omega) st hidx hinv)
      have hc : ({st | GoodPair p st} : Set _)ᶜ = {st | ¬ GoodPair p st} := rfl
      rw [hc] at hb
      have hcast : ((p + 1 : ℕ) : ℝ) * stepErr = (p : ℝ) * stepErr + stepErr := by push_cast; ring
      linarith [ih (by omega)]
  have hsub :
      (fun (st : V → SchedBuildState T B) v ↦ (st v).node) ⁻¹'
        {sched | ¬ ScheduleGood G M T B L info sched} ⊆
      {st | ¬ GoodPair ((T + 1) * (L + 1)) st} := by
    intro st hnot ⟨_, hinv⟩
    exact hnot (hinv.toScheduleGood hcard)
  let μ := iterBind (fun y ↦ (schedLayerRankProtocol T B L R K_peel hB).run G y
      (schedLayerRankRounds B L R K_peel)) ((T + 1) * (L + 1)) initSt
  have hmono :
      (μ.toOuterMeasure ((fun (st : V → SchedBuildState T B) v ↦ (st v).node) ⁻¹'
        {sched | ¬ ScheduleGood G M T B L info sched})).toReal ≤
      (μ.toOuterMeasure {st | ¬ GoodPair ((T + 1) * (L + 1)) st}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (MeasureTheory.OuterMeasure.mono μ.toOuterMeasure hsub)
  exact hmono.trans (hind ((T + 1) * (L + 1)) le_rfl)

end FullScheduleBuilder

end Papers.arxiv_2303_16832
