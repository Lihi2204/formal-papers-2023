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

public import Papers.arxiv_2303_16832.ScheduleDefs

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heavy-Parent Peeling Epoch Protocol and Single-Epoch Geometric Shrinkage

This module defines the 5-step heavy-parent peeling epoch (`peelEpochProtocol`) and proves its
exact single-epoch invariant preservation and `31 / 32` top-bucket geometric shrinkage theorem
(`peelEpoch_step_spec`).
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Set
open scoped ENNReal

section HeavyPeelingEpoch

/-- Step 1 of one peeling epoch (`2 * B * R * L` rounds): detect `isHeavy`. -/
noncomputable def peelStep1Protocol (T B L R : ℕ) :=
  ((bitScanCarryProtocol (PeelState T B) B L R).comapInput fun st : PeelState T B ↦
      let i := schedLayer T L st.pairIdx
      let r := schedRank L st.pairIdx
      BitScanState.init B st (isBRemNode i r st.node) st.node.cluster.selfId).mapOutput
    fun bs ↦
      let st := bs.payload
      let i := schedLayer T L st.pairIdx
      let sawTwo : Bool := decide (∃ k : Fin B, bs.sawFalse k = true ∧ bs.sawTrue k = true)
      { st with isHeavy := isAFreeNode i st.node && sawTwo }

/-- Step 2 of one peeling epoch (`1` silent round): candidates flip `bernoulliReal (peelProb k)`. -/
noncomputable def peelStep2Protocol (T B L K_peel : ℕ) :=
  localSampleProtocol
    (fun st : PeelState T B ↦
      let k := L - st.peelStep / K_peel
      bernoulliReal (peelProb k))
    (fun st b ↦ { st with marked := st.isHeavy && b })
    (fun st ↦ { st with marked := false })

/-- Step 3 of one peeling epoch (`2 * B * R * L` rounds): detect `isExcl`. -/
noncomputable def peelStep3Protocol (T B L R : ℕ) (hB : 0 < B) :=
  ((bitScanCarryProtocol (PeelState T B) B L R).comapInput fun st : PeelState T B ↦
      BitScanState.init B st (st.isHeavy && st.marked) st.node.cluster.selfId).mapOutput
    fun bs ↦
      let st := bs.payload
      let i := schedLayer T L st.pairIdx
      let r := schedRank L st.pairIdx
      let sawOne : Bool := bs.sawFalse ⟨0, hB⟩ || bs.sawTrue ⟨0, hB⟩
      let sawTwo : Bool := decide (∃ k : Fin B, bs.sawFalse k = true ∧ bs.sawTrue k = true)
      { st with isExcl := isBRemNode i r st.node && sawOne && !sawTwo }

/-- Step 4 of one peeling epoch (`2 * B * R * L` rounds): detect `won` (`|N(u) ∩ B_excl| ≥ 2`)
and immediately set `rk := r + 1`, `locked := true` on winners. -/
noncomputable def peelStep4Protocol (T B L R : ℕ) :=
  ((bitScanCarryProtocol (PeelState T B) B L R).comapInput fun st : PeelState T B ↦
      BitScanState.init B st st.isExcl st.node.cluster.selfId).mapOutput
    fun bs ↦
      let st := bs.payload
      let r := schedRank L st.pairIdx
      let sawTwo : Bool := decide (∃ k : Fin B, bs.sawFalse k = true ∧ bs.sawTrue k = true)
      let w : Bool := st.isHeavy && st.marked && sawTwo
      let nd := if w then { st.node with rk := r + 1, locked := true } else st.node
      { st with node := nd, won := w }

/-- Step 5 of one peeling epoch (`R * L` rounds): `H_win` broadcasts `selfId` via `Decay`;
neighbors in `B_rem` adopt slow parent and leave `B_rem`; flags reset and `peelStep` increments. -/
noncomputable def peelStep5Protocol (T B L : ℕ) :=
  decayStepProtocol L
    (fun st : PeelState T B ↦ if st.won then some st.node.cluster.selfId else none)
    (fun st heard ↦
      let i := schedLayer T L st.pairIdx
      let r := schedRank L st.pairIdx
      let nd :=
        if isBRemNode i r st.node then
          match heard with
          | some pid => { st.node with parentId := some pid, isFastChild := false }
          | none => st.node
        else st.node
      { node := nd, pairIdx := st.pairIdx, peelStep := st.peelStep + 1,
        isHeavy := false, marked := false, isExcl := false, won := false })

/-- Number of radio rounds in one peeling epoch (`O(B * R * L) = O(log^3 n)`). -/
def peelEpochRounds (B L R : ℕ) : ℕ :=
  ((((2 * B) * (R * L) + 1) + (2 * B) * (R * L)) + (2 * B) * (R * L)) + R * L

theorem peelEpochRounds_eq (B L R : ℕ) :
    peelEpochRounds B L R =
      ((((2 * B) * (R * L) + 1) + (2 * B) * (R * L)) + (2 * B) * (R * L)) + R * L := by
  rfl

/-- One complete peeling epoch (`peelEpochRounds B L R` rounds). -/
noncomputable def peelEpochProtocol (T B L R K_peel : ℕ) (hB : 0 < B) :=
  ((((peelStep1Protocol T B L R).seq ((2 * B) * (R * L))
      (peelStep2Protocol T B L K_peel)).seq ((2 * B) * (R * L) + 1)
    (peelStep3Protocol T B L R hB)).seq (((2 * B) * (R * L) + 1) + (2 * B) * (R * L))
      (peelStep4Protocol T B L R)).seq
    ((((2 * B) * (R * L) + 1) + (2 * B) * (R * L)) + (2 * B) * (R * L))
    (peelStep5Protocol T B L)

/-- Full `(L + 1) * K_peel`-epoch heavy-peeling subphase for one `(layer i, rank r)`. -/
noncomputable def peelAllPhasesProtocol (T B L R K_peel : ℕ) (hB : 0 < B) :=
  ((radioIterate (peelEpochProtocol T B L R K_peel hB) (peelEpochRounds B L R)).comapInput
    fun st : SchedBuildState T B ↦
      ({ node := st.node, pairIdx := st.pairIdx, peelStep := 0,
         isHeavy := false, marked := false, isExcl := false, won :=
           false } : PeelState T B)).mapOutput
    fun pst ↦ ({ node := pst.node, pairIdx := pst.pairIdx, justMatched :=
      false } : SchedBuildState T B)

/-- One peeling epoch takes strictly positive rounds. -/
theorem peelEpochRounds_pos {B L R : ℕ} (hRL : 0 < R * L) : 0 < peelEpochRounds B L R := by
  rw [peelEpochRounds]; omega

/-- Unfolding `peelAllPhasesProtocol.run` over `k` epochs into `iterBind` + `PMF.map`. -/
theorem peelAllPhasesProtocol_run_eq_map_iterBind {V : Type*} [Fintype V]
    {G : SimpleGraph V} {T B L R K_peel k : ℕ} {hB : 0 < B}
    (hEpos : 0 < peelEpochRounds B L R) (st : V → SchedBuildState T B) :
    (peelAllPhasesProtocol T B L R K_peel hB).run G st (k * peelEpochRounds B L R) =
      (iterBind (fun y ↦ (peelEpochProtocol T B L R K_peel hB).run G y (peelEpochRounds B L R)) k
        (fun v ↦
          ({ node := (st v).node, pairIdx := (st v).pairIdx, peelStep := 0,
             isHeavy := false, marked := false, isExcl := false, won := false }
            : PeelState T B))).map
        (fun pst v ↦
          ({ node := (pst v).node, pairIdx := (pst v).pairIdx,
             justMatched := false } : SchedBuildState T B)) := by
  rw [peelAllPhasesProtocol, RadioProtocol.mapOutput_run, RadioProtocol.comapInput_run,
    radioIterate_run_eq_iterBind _ _ hEpos]
  rfl

/-- One heavy-peeling epoch preserves `PeelInv` and the degree cap `2^(k + 1)` w.h.p. while
shrinking the expected `k`-bucket size `|B_k|` by a factor `31 / 32`. -/
theorem peelEpoch_step_spec {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : 2 ≤ Fintype.card V)
    {M : Finset V} {T B L R K_peel c : ℕ}
    (hB : 0 < B) (hL : 1 ≤ L) (hRpos : 0 < R)
    (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R : ℝ))
    {info : V → ClusterNodeInfo T B} (hpart : PartitionGood G M T B info)
    {pairIdx peelStep : ℕ} (hpair : pairIdx < (T + 1) * (L + 1))
    (pst : V → PeelState T B) (hpinv : PeelInv G M T B L info pairIdx peelStep pst)
    (hcap : ∀ v ∈ bRemFinset (schedLayer T L pairIdx) (schedRank L pairIdx) (fun v ↦ (pst v).node),
      heavyDeg G (schedLayer T L pairIdx) (schedRank L pairIdx) (fun v ↦ (pst v).node) v <
        2 ^ (L - peelStep / K_peel + 1)) :
    let i := schedLayer T L pairIdx
    let r := schedRank L pairIdx
    let k := L - peelStep / K_peel
    let GoodNext (pst' : V → PeelState T B) : Prop :=
      PeelInv G M T B L info pairIdx (peelStep + 1) pst' ∧
      (∀ v ∈ bRemFinset i r (fun v ↦ (pst' v).node),
        heavyDeg G i r (fun v ↦ (pst' v).node) v < 2 ^ (k + 1))
    (((peelEpochProtocol T B L R K_peel hB).run G pst (peelEpochRounds B L R)).toOuterMeasure
      {pst' | ¬ GoodNext pst'}).toReal ≤ ((6 * B + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) ∧
    (∑' pst', (peelEpochProtocol T B L R K_peel hB).run G pst (peelEpochRounds B L R) pst' *
      (by classical
        exact if GoodNext pst' then
          ENNReal.ofReal ((bucketFinset G i r k (fun v ↦ (pst' v).node)).card : ℝ)
        else 0)) ≤
      ENNReal.ofReal ((31 / 32 : ℝ) *
        ((bucketFinset G i r k (fun v ↦ (pst v).node)).card : ℝ) +
        (Fintype.card V : ℝ) * ((6 * B + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ))) := by
  classical
  intro i r k GoodNext
  have hRL : 0 < R * L := Nat.mul_pos hRpos (by omega)
  let sched : V → ScheduleNodeInfo T B := fun v ↦ (pst v).node
  rcases (peelInv_iff G M T B L info pairIdx peelStep pst).mp hpinv with ⟨hfields, hinv, hnolock⟩
  -- Decompose the 5 sequential steps of `peelEpochProtocol`.
  have hrun5 := RadioProtocol.seq_run
    ((((peelStep1Protocol T B L R).seq ((2 * B) * (R * L))
        (peelStep2Protocol T B L K_peel)).seq ((2 * B) * (R * L) + 1)
      (peelStep3Protocol T B L R hB)).seq (((2 * B) * (R * L) + 1) + (2 * B) * (R * L))
        (peelStep4Protocol T B L R))
    ((((2 * B) * (R * L) + 1) + (2 * B) * (R * L)) + (2 * B) * (R * L))
    (peelStep5Protocol T B L) G pst (R * L)
  have hrun4 := RadioProtocol.seq_run
    (((peelStep1Protocol T B L R).seq ((2 * B) * (R * L))
        (peelStep2Protocol T B L K_peel)).seq ((2 * B) * (R * L) + 1)
      (peelStep3Protocol T B L R hB))
    (((2 * B) * (R * L) + 1) + (2 * B) * (R * L))
    (peelStep4Protocol T B L R) G pst ((2 * B) * (R * L))
  have hrun3 := RadioProtocol.seq_run
    ((peelStep1Protocol T B L R).seq ((2 * B) * (R * L))
      (peelStep2Protocol T B L K_peel))
    ((2 * B) * (R * L) + 1)
    (peelStep3Protocol T B L R hB) G pst ((2 * B) * (R * L))
  have hrun2 := RadioProtocol.seq_run
    (peelStep1Protocol T B L R) ((2 * B) * (R * L))
    (peelStep2Protocol T B L K_peel) G pst 1
  -- Exact deterministic state after Step 1 (`s1_exact`) given `BitScanCorrect`.
  let s1_exact : V → PeelState T B := fun u ↦
    { pst u with isHeavy := decide (u ∈ heavyFinset G i r sched) }
  -- Exact deterministic state after Step 2 given coin vector `m : V → Bool`.
  let s2_of (m : V → Bool) : V → PeelState T B := fun u ↦
    { s1_exact u with marked := (s1_exact u).isHeavy && m u }
  -- Exact exclusive set `B_excl(m)` and winning heavy set `H_win(m)` for coin vector `m`.
  let hMark (m : V → Bool) : Finset V :=
    (heavyFinset G i r sched).filter fun u ↦ m u = true
  let bExcl (m : V → Bool) : Finset V :=
    (bRemFinset i r sched).filter fun v ↦
      ((G.neighborFinset v).filter fun u ↦ u ∈ hMark m).card = 1
  let hWin (m : V → Bool) : Finset V :=
    (hMark m).filter fun u ↦
      2 ≤ ((G.neighborFinset u).filter fun v ↦ v ∈ bExcl m).card
  let s3_of (m : V → Bool) : V → PeelState T B := fun v ↦
    { s2_of m v with isExcl := decide (v ∈ bExcl m) }
  let s4_of (m : V → Bool) : V → PeelState T B := fun u ↦
    let w := decide (u ∈ hWin m)
    let nd := if w then { (s3_of m u).node with rk := r + 1, locked := true } else (s3_of m u).node
    { s3_of m u with node := nd, won := w }
  -- Helper: given any `heard` satisfying `DecayOK` on `H_win(m)`, the Step 5 output satisfies
  -- `GoodNext` AND removes every neighbor of `H_win(m)` from `B_rem`!
  have hdet5 : ∀ (m : V → Bool) (heard : V → Option (Fin B → Bool)),
      DecayOK G (fun u ↦ if (s4_of m u).won then some (s4_of m u).node.cluster.selfId else none)
        heard →
      let out : V → PeelState T B := fun v ↦
        let st := s4_of m v
        let nd :=
          if isBRemNode i r st.node then
            match heard v with
            | some pid => { st.node with parentId := some pid, isFastChild := false }
            | none => st.node
          else st.node
        { node := nd, pairIdx := pairIdx, peelStep := peelStep + 1,
          isHeavy := false, marked := false, isExcl := false, won := false }
      GoodNext out ∧
      bucketFinset G i r k (fun x ↦ (out x).node) ⊆
        (bucketFinset G i r k sched).filter fun v ↦ ¬ ∃ u ∈ hWin m, G.Adj v u := by
    intro m heard hok out
    -- First characterize what `out v` looks like for every `v`.
    have hout_cluster : ∀ v, (out v).node.cluster = info v := fun v ↦ by
      dsimp only [out, s4_of, s3_of, s2_of, s1_exact]
      split_ifs <;> (cases heard v <;> simp [hinv.cluster_eq v])
    have hout_fields : ∀ v, (out v).pairIdx = pairIdx ∧ (out v).peelStep = peelStep + 1 ∧
        (out v).isHeavy = false ∧ (out v).marked = false ∧
        (out v).isExcl = false ∧ (out v).won = false := fun v ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hcl_sched : ∀ v, (sched v).cluster = info v := hinv.cluster_eq
    have hi_def : i = T - pairIdx / (L + 1) := schedLayer_eq T L pairIdx
    have hdiv_le : pairIdx / (L + 1) ≤ T :=
      Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
    have hhwin_sub_afree : ∀ u ∈ hWin m, u ∈ aFreeFinset i sched := fun u hu ↦
      ((mem_heavyFinset_iff G i r sched u).mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1
    have hhwin_lvl : ∀ u ∈ hWin m, (info u).interiorLvl = some i ∧ (sched u).locked = false := by
      intro u hu
      have haf := (mem_aFreeFinset_iff i sched u).mp (hhwin_sub_afree u hu)
      simp only [isAFreeNode_eq, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
        hcl_sched u] at haf
      exact haf
    have hbrem_char : ∀ v, v ∈ bRemFinset i r sched ↔
        (info v).interiorLvl = some (i + 1) ∧ (sched v).rk = r ∧ (sched v).parentId = none := by
      intro v
      rw [mem_bRemFinset_iff, isBRemNode_eq]
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, hcl_sched v,
        and_assoc]
    have hdisj_win_brem : ∀ v, v ∈ hWin m → v ∉ bRemFinset i r sched := fun v hv hb ↦ by
      have h1 := (hhwin_lvl v hv).1
      have h2 := (hbrem_char v).mp hb
      rw [h1] at h2; cases h2.1
    -- For every `u ∈ hWin m`, `u` has `rk := r + 1`, `locked := true`, same `parentId`,
    -- `isFastParent`.
    -- For every `v ∉ hWin m`, `v` keeps `rk`, `locked`, `isFastParent`.
    have hout_rk_lock : ∀ u,
        (u ∈ hWin m → (out u).node.rk = r + 1 ∧ (out u).node.locked = true ∧
          (out u).node.parentId = (sched u).parentId ∧
          (out u).node.isFastChild = (sched u).isFastChild ∧
          (out u).node.isFastParent = (sched u).isFastParent) ∧
        (u ∉ hWin m → (out u).node.rk = (sched u).rk ∧ (out u).node.locked = (sched u).locked ∧
          (out u).node.isFastParent = (sched u).isFastParent) := fun u ↦ by
      constructor
      · intro hu
        have hnb : isBRemNode i r { (pst u).node with rk := r + 1, locked := true } = false := by
          have hl := (hhwin_lvl u hu).1
          rw [isBRemNode_eq]; simp [hinv.cluster_eq u, hl]
        dsimp only [out, s4_of, s3_of, s2_of, s1_exact]
        simp only [hu, decide_true, ↓reduceIte]
        rw [hnb]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · intro hu
        dsimp only [out, s4_of, s3_of, s2_of, s1_exact]
        simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hb : isBRemNode i r (pst u).node = true
        · simp only [hb, ↓reduceIte]
          cases heard u <;> exact ⟨rfl, rfl, rfl⟩
        · simp only [hb]
          exact ⟨rfl, rfl, rfl⟩
    -- Characterization of `parentId` and `isFastChild` in `out`:
    have hout_par : ∀ v,
        (v ∉ bRemFinset i r sched →
          (out v).node.parentId = (sched v).parentId ∧
          (out v).node.isFastChild = (sched v).isFastChild) ∧
        (v ∈ bRemFinset i r sched →
          match heard v with
          | some pid => (out v).node.parentId = some pid ∧ (out v).node.isFastChild = false
          | none => (out v).node.parentId = none ∧
            (out v).node.isFastChild = (sched v).isFastChild) := by
      intro v
      constructor
      · intro hnb
        by_cases hw : v ∈ hWin m
        · exact ⟨(hout_rk_lock v).1 hw |>.2.2.1, (hout_rk_lock v).1 hw |>.2.2.2.1⟩
        · have hbf : isBRemNode i r (pst v).node = false := by
            cases h : isBRemNode i r (pst v).node
            · rfl
            · exfalso; exact hnb ((mem_bRemFinset_iff i r sched v).mpr h)
          dsimp only [out, s4_of, s3_of, s2_of, s1_exact]
          simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [hbf]
          exact ⟨rfl, rfl⟩
      · intro hb
        have hnw : v ∉ hWin m := fun hw ↦ hdisj_win_brem v hw hb
        have hbt : isBRemNode i r (pst v).node = true := (mem_bRemFinset_iff i r sched v).mp hb
        have hpnone : (pst v).node.parentId = none := ((hbrem_char v).mp hb).2.2
        dsimp only [out, s4_of, s3_of, s2_of, s1_exact]
        simp only [hnw, decide_false, Bool.false_eq_true, ↓reduceIte, hbt]
        cases hh : heard v <;> simp [hpnone, sched]
    -- Every `v ∈ bRemFinset i r sched` adjacent to some `u ∈ hWin m` gets heard and leaves `bRem`!
    have hrem_adj : ∀ v ∈ bRemFinset i r sched, (∃ u ∈ hWin m, G.Adj v u) →
        ∃ u ∈ hWin m, G.Adj v u ∧ heard v = some (info u).selfId := by
      intro v _ ⟨u, hu, hvu⟩
      have hact_u : (if (s4_of m u).won then some (s4_of m u).node.cluster.selfId
          else none).isSome = true := by
        simp [s4_of, hu]
      have hhs := hok.complete ⟨u, hvu, hact_u⟩
      rcases Option.isSome_iff_exists.mp hhs with ⟨pid, hpid⟩
      rcases hok.sound hpid with ⟨u', hvu', hu'⟩
      have hu'w : u' ∈ hWin m := by
        by_contra hnw
        simp [s4_of, hnw] at hu'
      have hpideq : pid = (info u').selfId := by
        have h1 : some (s4_of m u').node.cluster.selfId = some pid := by
          simpa [s4_of, hu'w] using hu'
        have h2 := Option.some.inj h1
        have hcl : (s4_of m u').node.cluster = info u' := by
          simp [s4_of, s3_of, s2_of, s1_exact, hu'w, hinv.cluster_eq u']
        rw [hcl] at h2; exact h2.symm
      exact ⟨u', hu'w, hvu', hpideq ▸ hpid⟩
    -- Even sharper: for `u ∈ hWin m` and `v ∈ bExcl m` with `G.Adj u v`, `v` MUST hear `u`!
    have hexcl_adopts : ∀ u ∈ hWin m, ∀ v ∈ bExcl m, G.Adj u v →
        (out v).node.parentId = some (info u).selfId := by
      intro u hu v hv huv
      have hvbrem : v ∈ bRemFinset i r sched := (Finset.mem_filter.mp hv).1
      rcases hrem_adj v hvbrem ⟨u, hu, huv.symm⟩ with ⟨u', hu', hvu', hhv⟩
      have hu_mark : u ∈ hMark m := (Finset.mem_filter.mp hu).1
      have hu'_mark : u' ∈ hMark m := (Finset.mem_filter.mp hu').1
      have hcard1 : ((G.neighborFinset v).filter fun w ↦ w ∈ hMark m).card = 1 :=
        (Finset.mem_filter.mp hv).2
      have hu_mem : u ∈ (G.neighborFinset v).filter fun w ↦ w ∈ hMark m :=
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, hu_mark⟩
      have hu'_mem : u' ∈ (G.neighborFinset v).filter fun w ↦ w ∈ hMark m :=
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u').mpr hvu', hu'_mark⟩
      have heq : u' = u := Finset.card_le_one.mp (le_of_eq hcard1) u' hu'_mem u hu_mem
      subst heq
      have hp := (hout_par v).2 hvbrem
      rw [hhv] at hp
      exact hp.1
    -- Monotonicity of `bRem`, `aFree`, `heavy`, `heavyDeg`!
    have hbrem_sub : bRemFinset i r (fun x ↦ (out x).node) ⊆ bRemFinset i r sched := by
      intro v hv
      rw [mem_bRemFinset_iff, isBRemNode_eq] at hv
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, hout_cluster v] at hv
      have hnw : v ∉ hWin m := fun hw ↦ by
        have hl := (hhwin_lvl v hw).1; rw [hl] at hv; cases hv.1.1
      have hrk_eq : (sched v).rk = r := ((hout_rk_lock v).2 hnw).1.symm.trans hv.1.2
      by_cases hvb : v ∈ bRemFinset i r sched
      · exact hvb
      · have hp_eq := ((hout_par v).1 hvb).1
        rw [hp_eq] at hv
        exact (hbrem_char v).mpr ⟨hv.1.1, hrk_eq, hv.2⟩
    have hafree_sub : aFreeFinset i (fun x ↦ (out x).node) ⊆ aFreeFinset i sched := by
      intro u hu
      rw [mem_aFreeFinset_iff, isAFreeNode_eq] at hu ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', hout_cluster u,
        hcl_sched u] at hu ⊢
      have hnw : u ∉ hWin m := fun hw ↦ by
        have hlk := ((hout_rk_lock u).1 hw).2.1
        rw [hlk] at hu; cases hu.2
      exact ⟨hu.1, ((hout_rk_lock u).2 hnw).2.1.symm.trans hu.2⟩
    have hheavy_sub : heavyFinset G i r (fun x ↦ (out x).node) ⊆ heavyFinset G i r sched := by
      intro u hu
      rw [mem_heavyFinset_iff] at hu ⊢
      refine ⟨hafree_sub hu.1, hu.2.trans (Finset.card_le_card fun v hv ↦ ?_)⟩
      simp only [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, hbrem_sub hv.2⟩
    have hdeg_le : ∀ v, heavyDeg G i r (fun x ↦ (out x).node) v ≤ heavyDeg G i r sched v := fun v ↦
      by
        rw [heavyDeg_eq, heavyDeg_eq]
        exact Finset.card_le_card fun u hu ↦ by
          simp only [Finset.mem_filter] at hu ⊢
          exact ⟨hu.1, hheavy_sub hu.2⟩
    -- Prove `subtree_ge` for `out`: subtrees only GROW (parent links only added at layer `i+1`),
    -- and every `u ∈ hWin m` gets `≥ 2` distinct children in `bExcl m` of rank `r`!
    have hsub_mono : ∀ depth u, subtreeSet info sched depth u ⊆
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
          have hnb : v ∉ bRemFinset i r sched := fun hb ↦ by
            have := ((hbrem_char v).mp hb).2.2; rw [this] at hvp; cases hvp
          rw [((hout_par v).1 hnb).1, hvp]
    have hbuild_out : BuildInv G M T B L info pairIdx (fun x ↦ (out x).node) :=
      { cluster_eq := hout_cluster
        subtree_ge := fun u j huj ↦ by
          by_cases huw : u ∈ hWin m
          · have hji : j = i := Option.some.inj (huj.symm.trans (hhwin_lvl u huw).1)
            subst hji
            have hrk : (out u).node.rk = r + 1 := ((hout_rk_lock u).1 huw).1
            rw [hrk]
            have h2ex : 2 ≤ ((G.neighborFinset u).filter fun v ↦ v ∈ bExcl m).card :=
              (Finset.mem_filter.mp huw).2
            obtain ⟨v₁, hv₁, v₂, hv₂, hvne⟩ :=
              Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by norm_num) h2ex)
            have hv₁_adj : G.Adj u v₁ := (G.mem_neighborFinset u v₁).mp (Finset.mem_filter.mp hv₁).1
            have hv₂_adj : G.Adj u v₂ := (G.mem_neighborFinset u v₂).mp (Finset.mem_filter.mp hv₂).1
            have hv₁_ex : v₁ ∈ bExcl m := (Finset.mem_filter.mp hv₁).2
            have hv₂_ex : v₂ ∈ bExcl m := (Finset.mem_filter.mp hv₂).2
            have hv₁_brem : v₁ ∈ bRemFinset i r sched := (Finset.mem_filter.mp hv₁_ex).1
            have hv₂_brem : v₂ ∈ bRemFinset i r sched := (Finset.mem_filter.mp hv₂_ex).1
            have hi_le : i ≤ T := by rw [hi_def]; exact Nat.sub_le T _
            have hdepth : T + 1 - i = (T + 1 - (i + 1)) + 1 := by omega
            rw [hdepth]
            let ch := Finset.univ.filter fun v : V ↦
              (info v).interiorLvl = some (i + 1) ∧ (out v).node.parentId = some (info u).selfId
            have hv₁_ch : v₁ ∈ ch := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ((hbrem_char v₁).mp hv₁_brem).1,
                hexcl_adopts u huw v₁ hv₁_ex hv₁_adj⟩
            have hv₂_ch : v₂ ∈ ch := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ((hbrem_char v₂).mp hv₂_brem).1,
                hexcl_adopts u huw v₂ hv₂_ex hv₂_adj⟩
            have hpair_sub : ({v₁, v₂} : Finset V) ⊆ ch := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hv₁_ch
              · rw [Finset.mem_singleton.mp hx']; exact hv₂_ch
            have hsum_ge :
                (subtreeSet info (fun x ↦ (out x).node) (T + 1 - (i + 1)) v₁).card +
                (subtreeSet info (fun x ↦ (out x).node) (T + 1 - (i + 1)) v₂).card ≤
                ∑ v ∈ ch, (subtreeSet info (fun x ↦ (out x).node) (T + 1 - (i + 1)) v).card := by
              calc _ = ∑ v ∈ ({v₁, v₂} : Finset V),
                        (subtreeSet info (fun x ↦ (out x).node) (T + 1 - (i + 1)) v).card := by
                        rw [Finset.sum_pair hvne]
                _ ≤ _ := Finset.sum_le_sum_of_subset hpair_sub
            have hc1 : 2 ^ r ≤
              (subtreeSet info (fun x ↦ (out x).node) (T + 1 - (i + 1)) v₁).card := by
              have h1 := hinv.subtree_ge v₁ (i + 1) ((hbrem_char v₁).mp hv₁_brem).1
              rw [((hbrem_char v₁).mp hv₁_brem).2.1] at h1
              exact h1.trans (Finset.card_le_card (hsub_mono _ v₁))
            have hc2 : 2 ^ r ≤
              (subtreeSet info (fun x ↦ (out x).node) (T + 1 - (i + 1)) v₂).card := by
              have h2 := hinv.subtree_ge v₂ (i + 1) ((hbrem_char v₂).mp hv₂_brem).1
              rw [((hbrem_char v₂).mp hv₂_brem).2.1] at h2
              exact h2.trans (Finset.card_le_card (hsub_mono _ v₂))
            have hbase := subtreeSet_card_ge info (fun x ↦ (out x).node) hpart.ids_injective
              (T + 1 - (i + 1)) u i huj
            have hpow2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
            dsimp only [ch] at hsum_ge
            omega
          · rw [((hout_rk_lock u).2 huw).1]
            exact (hinv.subtree_ge u j huj).trans (Finset.card_le_card (hsub_mono _ u))
        nonInt := fun v hv ↦ by
          have hnw : v ∉ hWin m := fun hw ↦ by
            have hl := (hhwin_lvl v hw).1; rw [hl] at hv; cases hv
          have hnb : v ∉ bRemFinset i r sched := fun hb ↦ by
            have hl := ((hbrem_char v).mp hb).1; rw [hl] at hv; cases hv
          have h0 := hinv.nonInt v hv
          have hrl := (hout_rk_lock v).2 hnw
          have hpa := (hout_par v).1 hnb
          exact ⟨hrl.1.trans h0.1, hrl.2.1.trans h0.2.1, hpa.1.trans h0.2.2.1,
            hpa.2.trans h0.2.2.2.1, hrl.2.2.trans h0.2.2.2.2⟩
        lvl0 := fun v hv ↦ by
          have hnb : v ∉ bRemFinset i r sched := fun hb ↦ by
            have hl := ((hbrem_char v).mp hb).1; rw [hl] at hv; cases hv
          have hpa := (hout_par v).1 hnb
          have h0 := hinv.lvl0 v hv
          exact ⟨hpa.1.trans h0.1, hpa.2.trans h0.2⟩
        unprocessed_below := fun v j hvj hj ↦ by
          have hnb : v ∉ bRemFinset i r sched := fun hb ↦ by
            have hl := ((hbrem_char v).mp hb).1
            have hji : j = i + 1 := Option.some.inj (hvj.symm.trans hl)
            omega
          have hpa := (hout_par v).1 hnb
          have h0 := hinv.unprocessed_below v j hvj hj
          refine ⟨hpa.1.trans h0.1, hpa.2.trans h0.2.1, fun hj' ↦ ?_⟩
          have hnw : v ∉ hWin m := fun hw ↦ by
            have hl := (hhwin_lvl v hw).1
            have hji : j = i := Option.some.inj (hvj.symm.trans hl)
            omega
          have hrl := (hout_rk_lock v).2 hnw
          have h0' := h0.2.2 hj'
          exact ⟨hrl.1.trans h0'.1, hrl.2.1.trans h0'.2.1, hrl.2.2.trans h0'.2.2⟩
        curr_layer_lock := fun hlt u hui ↦ by
          by_cases huw : u ∈ hWin m
          · have hrl := (hout_rk_lock u).1 huw
            exact ⟨fun _ ↦ by rw [hrl.1]; omega, fun hf ↦ by rw [hrl.2.1] at hf; cases hf⟩
          · have hrl := (hout_rk_lock u).2 huw
            have h0 := hinv.curr_layer_lock hlt u hui
            rw [hrl.1, hrl.2.1, hrl.2.2]; exact h0
        assigned_spec := fun v j pid hvj hpid ↦ by
          by_cases hvb : v ∈ bRemFinset i r sched
          · have hji : j = i := by
              have h1 := ((hbrem_char v).mp hvb).1
              rw [hvj] at h1; exact Option.some.inj (Nat.succ.inj (Option.some.inj h1) ▸ rfl)
            subst hji
            have hp2 := (hout_par v).2 hvb
            cases hh : heard v with
            | none => rw [hh] at hp2; rw [hp2.1] at hpid; cases hpid
            | some pid' =>
              rw [hh] at hp2
              have hpideq : pid' = pid := Option.some.inj (hp2.1.symm.trans hpid)
              subst pid'
              rcases hok.sound hh with ⟨p, hvp, hp_act⟩
              have hpw : p ∈ hWin m := by
                by_contra hnw; simp [s4_of, hnw] at hp_act
              have hpid_eq : pid = (info p).selfId := by
                have h1 : some (s4_of m p).node.cluster.selfId = some pid := by
                  simpa [s4_of, hpw] using hp_act
                have hcl : (s4_of m p).node.cluster = info p := by
                  simp [s4_of, s3_of, s2_of, s1_exact, hpw, hinv.cluster_eq p]
                have h2 := Option.some.inj h1
                rw [hcl] at h2; exact h2.symm
              have hpl := (hhwin_lvl p hpw).1
              have hsame := (hpart.interior_adj p v i (i + 1) hvp.symm hpl hvj).1
              have hnw_v : v ∉ hWin m := fun hw ↦ hdisj_win_brem v hw hvb
              have hv_rk : (out v).node.rk = r :=
                ((hout_rk_lock v).2 hnw_v).1.trans ((hbrem_char v).mp hvb).2.1
              have hp_rk : (out p).node.rk = r + 1 := ((hout_rk_lock p).1 hpw).1
              refine ⟨p, hvp.symm, hpl, hsame, hpid_eq, Or.inr ⟨hp2.2, by omega⟩⟩
          · have hpa := (hout_par v).1 hvb
            rw [hpa.1] at hpid
            rcases hinv.assigned_spec v j pid hvj hpid with ⟨p, hadj, hpl, hpc, rfl, hspec⟩
            have hnw_v : v ∉ hWin m := fun hw ↦ by
              have h1 := (hhwin_lvl v hw).1
              have hji : j + 1 = i := Option.some.inj (hvj.symm.trans h1)
              have h0 := hinv.unprocessed_below v (j + 1) hvj (by omega)
              rw [h0.1] at hpid; cases hpid
            have hv_rk : (out v).node.rk = (sched v).rk := ((hout_rk_lock v).2 hnw_v).1
            refine ⟨p, hadj, hpl, hpc, rfl, ?_⟩
            rcases hspec with ⟨hfc, hfp, hrkp, huniq_u, huniq_v⟩ | ⟨hfc, hrklt⟩
            · -- Fast parent `p` was ALREADY locked (since `isFastParent = true`), so `p ∉ hWin m`!
              have hnw_p : p ∉ hWin m := fun hw ↦ by
                have hpl_i := (hhwin_lvl p hw).1
                have hji : j = i := Option.some.inj (hpl.symm.trans hpl_i)
                subst hji
                have hlk0 := (hhwin_lvl p hw).2
                have hfp0 := ((hinv.curr_layer_lock hpair p hpl_i).2 hlk0).2
                rw [hfp0] at hfp; cases hfp
              have hprl := (hout_rk_lock p).2 hnw_p
              left
              refine ⟨hpa.2.trans hfc, hprl.2.2.trans hfp, hprl.1.trans (hrkp.trans hv_rk.symm),
                fun u' hu'v hu'l hu'fp hu'rk ↦ ?_, fun v' hpv' hv'l hv'fc hv'rk ↦ ?_⟩
              · have hnw_u' : u' ∉ hWin m := fun hw ↦ by
                  have hfp_u' := ((hout_rk_lock u').1 hw).2.2.2.2
                  have hlk0 := (hhwin_lvl u' hw).2
                  have hfp0 := ((hinv.curr_layer_lock hpair u' (hhwin_lvl u' hw).1).2 hlk0).2
                  rw [hfp_u', hfp0] at hu'fp; cases hu'fp
                have hu'rl := (hout_rk_lock u').2 hnw_u'
                exact huniq_u u' hu'v hu'l (hu'rl.2.2.symm.trans hu'fp)
                  (hu'rl.1.symm.trans (hu'rk.trans hv_rk))
              · have hnb_v' : v' ∉ bRemFinset i r sched := fun hb' ↦ by
                  have hji : j = i := Nat.succ.inj
                    (Option.some.inj (hv'l.symm.trans ((hbrem_char v').mp hb').1))
                  have hpl_i : (info p).interiorLvl = some i := hji ▸ hpl
                  have hlk0 : (sched p).locked = false := hnolock v' hb' p hpv'.symm hpl_i
                  have hfp0 := ((hinv.curr_layer_lock hpair p hpl_i).2 hlk0).2
                  rw [hfp0] at hfp; cases hfp
                have hnw_v' : v' ∉ hWin m := fun hw ↦ by
                  have h1 := (hhwin_lvl v' hw).1
                  have hji : j + 1 = i := Option.some.inj (hv'l.symm.trans h1)
                  have h2 := (hinv.unprocessed_below v' (j + 1) hv'l (by omega)).2.1
                  have := ((hout_par v').1 hnb_v').2.symm.trans hv'fc
                  rw [h2] at this; cases this
                exact huniq_v v' hpv' hv'l (((hout_par v').1 hnb_v').2.symm.trans hv'fc)
                  (((hout_rk_lock v').2 hnw_v').1.symm.trans (hv'rk.trans hv_rk))
            · right
              refine ⟨hpa.2.trans hfc, ?_⟩
              by_cases hpw : p ∈ hWin m
              · have hp_rk := ((hout_rk_lock p).1 hpw).1
                have hji : j = i := Option.some.inj (hpl.symm.trans (hhwin_lvl p hpw).1)
                subst hji
                have hlk0 := (hhwin_lvl p hpw).2
                have hrk0 := ((hinv.curr_layer_lock hpair p hpl).2 hlk0).1
                omega
              · have hp_rk := ((hout_rk_lock p).2 hpw).1
                change (sched v).rk < (sched p).rk at hrklt
                omega
        completed_has_parent := fun v j hvj hcomp ↦ by
          have hnw_v : v ∉ hWin m := fun hw ↦ by
            have h1 := (hhwin_lvl v hw).1
            have hji : j + 1 = i := Option.some.inj (hvj.symm.trans h1)
            rcases hcomp with hpeq | ⟨_, hgt | ⟨rfl, _⟩⟩
            · omega
            · omega
            · omega
          have hv_rk : (out v).node.rk = (sched v).rk := ((hout_rk_lock v).2 hnw_v).1
          rw [hv_rk] at hcomp
          have hp0 := hinv.completed_has_parent v j hvj hcomp
          have hnb : v ∉ bRemFinset i r sched := fun hb ↦ by
            have := ((hbrem_char v).mp hb).2.2; rw [this] at hp0; cases hp0
          rw [((hout_par v).1 hnb).1]; exact hp0 }
    refine ⟨⟨(peelInv_iff ..).mpr ⟨hout_fields, hbuild_out, fun v hv u hvu hui ↦ ?_⟩,
        fun v hv ↦ (hdeg_le v).trans_lt (hcap v (hbrem_sub hv))⟩,
      fun v hv ↦ ?_⟩
    · have hvb0 : v ∈ bRemFinset i r sched := hbrem_sub hv
      have hnw_u : u ∉ hWin m := fun hw ↦ by
        rcases hrem_adj v hvb0 ⟨u, hw, hvu⟩ with ⟨u', _, _, hhv⟩
        have hp2 := (hout_par v).2 hvb0
        rw [hhv] at hp2
        rw [mem_bRemFinset_iff, isBRemNode_eq] at hv
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hv
        rw [hp2.1] at hv; cases hv.2
      exact ((hout_rk_lock u).2 hnw_u).2.1.trans (hnolock v hvb0 u hvu hui)
    · have hvb' : v ∈ bRemFinset i r (fun x ↦ (out x).node) := (mem_bucketFinset_iff ..).mp hv |>.1
      have hdk' : 2 ^ k ≤ heavyDeg G i r (fun x ↦ (out x).node) v :=
        (mem_bucketFinset_iff ..).mp hv |>.2
      have hvb0 : v ∈ bRemFinset i r sched := hbrem_sub hvb'
      refine Finset.mem_filter.mpr ⟨(mem_bucketFinset_iff ..).mpr ⟨hvb0, hdk'.trans (hdeg_le v)⟩,
        ?_⟩
      intro hex
      rcases hrem_adj v hvb0 hex with ⟨u', _, _, hhv⟩
      have hp2 := (hout_par v).2 hvb0
      rw [hhv] at hp2
      rw [mem_bRemFinset_iff, isBRemNode_eq] at hvb'
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hvb'
      rw [hp2.1] at hvb'; cases hvb'.2
  -- Conditional probability of Steps 1, 3, 4, 5 succeeding!
  have hfail1 :
      (((peelStep1Protocol T B L R).run G pst ((2 * B) * (R * L))).toOuterMeasure
        {s1 | s1 ≠ s1_exact}).toReal ≤ ((2 * B : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    rw [peelStep1Protocol, RadioProtocol.mapOutput_run, RadioProtocol.comapInput_run,
      PMF.toOuterMeasure_map_apply]
    let init1 := fun v ↦
      BitScanState.init B (pst v) (isBRemNode i r (pst v).node) (pst v).node.cluster.selfId
    have hinit1_eq :
        ((fun st : PeelState T B ↦
          let i' := schedLayer T L st.pairIdx
          let r' := schedRank L st.pairIdx
          BitScanState.init B st (isBRemNode i' r' st.node) st.node.cluster.selfId) ∘ pst) =
        init1 := by
      funext v
      simp only [Function.comp_apply, init1, (hfields v).1]
      rfl
    rw [hinit1_eq]
    have hsub : (fun bs v ↦
        let st := (bs v).payload
        let sawTwo : Bool :=
          decide (∃ k : Fin B, (bs v).sawFalse k = true ∧ (bs v).sawTrue k = true)
        { st with isHeavy := isAFreeNode (schedLayer T L st.pairIdx) st.node && sawTwo }) ⁻¹'
        {s1 | s1 ≠ s1_exact} ⊆ {bs | ¬ BitScanCorrect G init1 bs} := by
      intro bs hnot hcor
      apply hnot
      funext u
      have hpay : (bs u).payload = pst u := by
        rw [hcor.payload_eq u]; exact BitScanState.init_payload ..
      have hpidx : (pst u).pairIdx = pairIdx := (hfields u).1
      have hinj_bits : Function.Injective (fun w ↦ (init1 w).bits) := by
        intro w₁ w₂ heq
        simp only [init1, BitScanState.init_bits, hinv.cluster_eq w₁, hinv.cluster_eq w₂] at heq
        exact hpart.ids_injective heq
      have h2iff := bitScan_ge_two_iff hcor hinj_bits u
      let nb := (G.neighborFinset u).filter fun v ↦ v ∈ bRemFinset i r sched
      have hcard2_iff :
          (∃ k : Fin B, (bs u).sawFalse k = true ∧ (bs u).sawTrue k = true) ↔ 2 ≤ nb.card := by
        rw [h2iff, show (2 : ℕ) ≤ nb.card ↔ 1 < nb.card by omega, Finset.one_lt_card]
        constructor
        · rintro ⟨v₁, v₂, h₁, h₂, ha₁, ha₂, hne⟩
          simp only [init1, BitScanState.init_active] at ha₁ ha₂
          refine ⟨v₁, ?_, v₂, ?_, hne⟩
          · exact Finset.mem_filter.mpr
              ⟨(G.mem_neighborFinset u v₁).mpr h₁, (mem_bRemFinset_iff ..).mpr ha₁⟩
          · exact Finset.mem_filter.mpr
              ⟨(G.mem_neighborFinset u v₂).mpr h₂, (mem_bRemFinset_iff ..).mpr ha₂⟩
        · rintro ⟨v₁, hv₁, v₂, hv₂, hne⟩
          refine ⟨v₁, v₂, (G.mem_neighborFinset u v₁).mp (Finset.mem_filter.mp hv₁).1,
            (G.mem_neighborFinset u v₂).mp (Finset.mem_filter.mp hv₂).1, ?_, ?_, hne⟩
          · simp only [init1, BitScanState.init_active]
            exact (mem_bRemFinset_iff i r sched v₁).mp (Finset.mem_filter.mp hv₁).2
          · simp only [init1, BitScanState.init_active]
            exact (mem_bRemFinset_iff i r sched v₂).mp (Finset.mem_filter.mp hv₂).2
      have hheq : (isAFreeNode i (sched u) &&
          decide (∃ k : Fin B, (bs u).sawFalse k = true ∧ (bs u).sawTrue k = true)) =
          decide (u ∈ heavyFinset G i r sched) := by
        apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, mem_heavyFinset_iff,
          mem_aFreeFinset_iff, hcard2_iff]
      have haf_eq : isAFreeNode (schedLayer T L (pst u).pairIdx) (pst u).node =
          isAFreeNode i (sched u) := by rw [hpidx]
      dsimp only [s1_exact]
      rw [hpay, haf_eq, hheq]
    let μ1 := (bitScanCarryProtocol (PeelState T B) B L R).run G init1 ((2 * B) * (R * L))
    have hmono : (μ1.toOuterMeasure (_ ⁻¹' {s1 | s1 ≠ s1_exact})).toReal ≤
        (μ1.toOuterMeasure {bs | ¬ BitScanCorrect G init1 bs}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ1 _)
        (MeasureTheory.OuterMeasure.mono μ1.toOuterMeasure hsub)
    have hcor1 := bitScanCarryProtocol_correct_whp G hn c B L R hL hRpos hcard hR
      pst (fun v ↦ isBRemNode i r (pst v).node) (fun v ↦ (pst v).node.cluster.selfId)
    exact hmono.trans hcor1
  -- Steps 3, 4, 5 starting from `s2_of m` for any coin vector `m : V → Bool`.
  let step345 := ((peelStep3Protocol T B L R hB).seq ((2 * B) * (R * L))
      (peelStep4Protocol T B L R)).seq (((2 * B) * (R * L)) + (2 * B) * (R * L))
      (peelStep5Protocol T B L)
  let t345 := ((2 * B) * (R * L) + (2 * B) * (R * L)) + R * L
  let Good345 (m : V → Bool) (out : V → PeelState T B) : Prop :=
    GoodNext out ∧
      bucketFinset G i r k (fun x ↦ (out x).node) ⊆
        (bucketFinset G i r k sched).filter fun v ↦ ¬ ∃ u ∈ hWin m, G.Adj v u
  have hfail345 : ∀ m : V → Bool,
      ((step345.run G (s2_of m) t345).toOuterMeasure {out | ¬ Good345 m out}).toReal ≤
      ((4 * B + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    intro m
    have hr5 := RadioProtocol.seq_run
      ((peelStep3Protocol T B L R hB).seq ((2 * B) * (R * L)) (peelStep4Protocol T B L R))
      ((2 * B) * (R * L) + (2 * B) * (R * L)) (peelStep5Protocol T B L) G (s2_of m) (R * L)
    have hr4 := RadioProtocol.seq_run
      (peelStep3Protocol T B L R hB) ((2 * B) * (R * L))
      (peelStep4Protocol T B L R) G (s2_of m) ((2 * B) * (R * L))
    rw [show step345.run G (s2_of m) t345 = _ from hr5, hr4]
    -- Step 3 failure prob (`s3 ≠ s3_of m`): `≤ 2 B n^{-c}`.
    have hf3 :
        (((peelStep3Protocol T B L R hB).run G (s2_of m) ((2 * B) * (R * L))).toOuterMeasure
          {s3 | s3 ≠ s3_of m}).toReal ≤ ((2 * B : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
      rw [peelStep3Protocol, RadioProtocol.mapOutput_run, RadioProtocol.comapInput_run,
        PMF.toOuterMeasure_map_apply]
      let init3 := fun u ↦
        BitScanState.init B (s2_of m u) ((s2_of m u).isHeavy && (s2_of m u).marked)
          (s2_of m u).node.cluster.selfId
      let f3 : (V → BitScanState (PeelState T B) B) → V → PeelState T B := fun bs v ↦
        let st := (bs v).payload
        let i' := schedLayer T L st.pairIdx
        let r' := schedRank L st.pairIdx
        let sawOne : Bool := (bs v).sawFalse ⟨0, hB⟩ || (bs v).sawTrue ⟨0, hB⟩
        let sawTwo : Bool :=
          decide (∃ k : Fin B, (bs v).sawFalse k = true ∧ (bs v).sawTrue k = true)
        { st with isExcl := isBRemNode i' r' st.node && sawOne && !sawTwo }
      have hsub : f3 ⁻¹' {s3 | s3 ≠ s3_of m} ⊆ {bs | ¬ BitScanCorrect G init3 bs} := by
        intro bs hnot hcor
        apply hnot; funext v
        have hpay : (bs v).payload = s2_of m v := by
          rw [hcor.payload_eq v]; exact BitScanState.init_payload ..
        have hinj3 : Function.Injective (fun u ↦ (init3 u).bits) := by
          intro u₁ u₂ heq
          simp only [init3, BitScanState.init_bits, s2_of, s1_exact, hinv.cluster_eq] at heq
          exact hpart.ids_injective heq
        have hact3 : ∀ u, (init3 u).active = true ↔ u ∈ hMark m := fun u ↦ by
          simp only [init3, BitScanState.init_active, s2_of, s1_exact, hMark,
            Bool.and_eq_true, decide_eq_true_eq, Finset.mem_filter]
          tauto
        have h1iff := bitScan_ge_one_iff hB hcor v
        have h2iff := bitScan_ge_two_iff hcor hinj3 v
        have hcard_eq1 :
            (((bs v).sawFalse ⟨0, hB⟩ || (bs v).sawTrue ⟨0, hB⟩) &&
              !decide (∃ k : Fin B, (bs v).sawFalse k = true ∧ (bs v).sawTrue k = true)) =
            decide (((G.neighborFinset v).filter fun u ↦ u ∈ hMark m).card = 1) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq, h1iff, h2iff]
          let N := (G.neighborFinset v).filter fun u ↦ u ∈ hMark m
          have hge1 : (∃ u, G.Adj v u ∧ (init3 u).active = true) ↔ 1 ≤ N.card := by
            rw [Finset.one_le_card]
            exact ⟨fun ⟨u, hvu, ha⟩ ↦ ⟨u, Finset.mem_filter.mpr
                ⟨(G.mem_neighborFinset v u).mpr hvu, (hact3 u).mp ha⟩⟩,
              fun ⟨u, hu⟩ ↦ ⟨u, (G.mem_neighborFinset v u).mp (Finset.mem_filter.mp hu).1,
                (hact3 u).mpr (Finset.mem_filter.mp hu).2⟩⟩
          have hge2 : (∃ u₁ u₂, G.Adj v u₁ ∧ G.Adj v u₂ ∧
              (init3 u₁).active = true ∧ (init3 u₂).active = true ∧ u₁ ≠ u₂) ↔ 2 ≤ N.card := by
            rw [show (2 : ℕ) ≤ N.card ↔ 1 < N.card by omega, Finset.one_lt_card]
            exact ⟨fun ⟨u₁, u₂, h₁, h₂, ha₁, ha₂, hne⟩ ↦ ⟨u₁, Finset.mem_filter.mpr
                ⟨(G.mem_neighborFinset v u₁).mpr h₁, (hact3 u₁).mp ha₁⟩, u₂, Finset.mem_filter.mpr
                ⟨(G.mem_neighborFinset v u₂).mpr h₂, (hact3 u₂).mp ha₂⟩, hne⟩,
              fun ⟨u₁, hu₁, u₂, hu₂, hne⟩ ↦ ⟨u₁, u₂,
                (G.mem_neighborFinset v u₁).mp (Finset.mem_filter.mp hu₁).1,
                (G.mem_neighborFinset v u₂).mp (Finset.mem_filter.mp hu₂).1,
                (hact3 u₁).mpr (Finset.mem_filter.mp hu₁).2,
                (hact3 u₂).mpr (Finset.mem_filter.mp hu₂).2, hne⟩⟩
          rw [hge1, hge2]; dsimp only [N]; omega
        have hpidx : (s2_of m v).pairIdx = pairIdx := (hfields v).1
        have heq_ex : (isBRemNode i r (sched v) &&
            (((bs v).sawFalse ⟨0, hB⟩ || (bs v).sawTrue ⟨0, hB⟩) &&
              !decide (∃ k : Fin B, (bs v).sawFalse k = true ∧ (bs v).sawTrue k = true))) =
            decide (v ∈ bExcl m) := by
          rw [hcard_eq1]
          apply Bool.eq_iff_iff.mpr
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          simp only [bExcl, Finset.mem_filter, mem_bRemFinset_iff]
        have hbr_eq : isBRemNode (schedLayer T L (s2_of m v).pairIdx)
            (schedRank L (s2_of m v).pairIdx) (s2_of m v).node = isBRemNode i r (sched v) := by
          rw [hpidx]
        have hassoc : (isBRemNode i r (sched v) &&
            ((bs v).sawFalse ⟨0, hB⟩ || (bs v).sawTrue ⟨0, hB⟩) &&
            !decide (∃ k : Fin B, (bs v).sawFalse k = true ∧ (bs v).sawTrue k = true)) =
            decide (v ∈ bExcl m) := by
          rw [Bool.and_assoc]; exact heq_ex
        dsimp only [f3, s3_of]
        rw [hpay, hbr_eq, hassoc]
      let μ3 := (bitScanCarryProtocol (PeelState T B) B L R).run G init3 ((2 * B) * (R * L))
      have hmono : (μ3.toOuterMeasure (f3 ⁻¹' {s3 | s3 ≠ s3_of m})).toReal ≤
          (μ3.toOuterMeasure {bs | ¬ BitScanCorrect G init3 bs}).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ3 _)
          (MeasureTheory.OuterMeasure.mono μ3.toOuterMeasure hsub)
      exact hmono.trans (bitScanCarryProtocol_correct_whp G hn c B L R hL hRpos hcard hR
        (s2_of m) (fun u ↦ (s2_of m u).isHeavy && (s2_of m u).marked)
        (fun u ↦ (s2_of m u).node.cluster.selfId))
    -- Step 4 failure prob from `s3_of m` (`s4 ≠ s4_of m`): `≤ 2 B n^{-c}`.
    have hf4 :
        (((peelStep4Protocol T B L R).run G (s3_of m) ((2 * B) * (R * L))).toOuterMeasure
          {s4 | s4 ≠ s4_of m}).toReal ≤ ((2 * B : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
      rw [peelStep4Protocol, RadioProtocol.mapOutput_run, RadioProtocol.comapInput_run,
        PMF.toOuterMeasure_map_apply]
      let init4 := fun v ↦
        BitScanState.init B (s3_of m v) (s3_of m v).isExcl (s3_of m v).node.cluster.selfId
      let f4 : (V → BitScanState (PeelState T B) B) → V → PeelState T B := fun bs u ↦
        let st := (bs u).payload
        let r' := schedRank L st.pairIdx
        let sawTwo : Bool :=
          decide (∃ k : Fin B, (bs u).sawFalse k = true ∧ (bs u).sawTrue k = true)
        let w : Bool := st.isHeavy && st.marked && sawTwo
        let nd := if w then { st.node with rk := r' + 1, locked := true } else st.node
        { st with node := nd, won := w }
      have hsub : f4 ⁻¹' {s4 | s4 ≠ s4_of m} ⊆ {bs | ¬ BitScanCorrect G init4 bs} := by
        intro bs hnot hcor
        apply hnot; funext u
        have hpay : (bs u).payload = s3_of m u := by
          rw [hcor.payload_eq u]; exact BitScanState.init_payload ..
        have hinj4 : Function.Injective (fun w ↦ (init4 w).bits) := by
          intro w₁ w₂ heq
          simp only [init4, BitScanState.init_bits, s3_of, s2_of, s1_exact, hinv.cluster_eq] at heq
          exact hpart.ids_injective heq
        have hact4 : ∀ v, (init4 v).active = true ↔ v ∈ bExcl m := fun v ↦ by
          simp only [init4, BitScanState.init_active, s3_of, decide_eq_true_eq]
        have h2iff := bitScan_ge_two_iff hcor hinj4 u
        have hw_eq : ((s3_of m u).isHeavy && (s3_of m u).marked &&
            decide (∃ k : Fin B, (bs u).sawFalse k = true ∧ (bs u).sawTrue k = true)) =
            decide (u ∈ hWin m) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq, h2iff, hWin, hMark, s3_of, s2_of,
            s1_exact, Finset.mem_filter]
          let nb4 := (G.neighborFinset u).filter fun v ↦ v ∈ bExcl m
          have hge2 : (∃ v₁ v₂, G.Adj u v₁ ∧ G.Adj u v₂ ∧
              (init4 v₁).active = true ∧ (init4 v₂).active = true ∧ v₁ ≠ v₂) ↔ 2 ≤ nb4.card := by
            rw [show (2 : ℕ) ≤ nb4.card ↔ 1 < nb4.card by omega, Finset.one_lt_card]
            exact ⟨fun ⟨v₁, v₂, h₁, h₂, ha₁, ha₂, hne⟩ ↦ ⟨v₁, Finset.mem_filter.mpr
                ⟨(G.mem_neighborFinset u v₁).mpr h₁, (hact4 v₁).mp ha₁⟩, v₂, Finset.mem_filter.mpr
                ⟨(G.mem_neighborFinset u v₂).mpr h₂, (hact4 v₂).mp ha₂⟩, hne⟩,
              fun ⟨v₁, hv₁, v₂, hv₂, hne⟩ ↦ ⟨v₁, v₂,
                (G.mem_neighborFinset u v₁).mp (Finset.mem_filter.mp hv₁).1,
                (G.mem_neighborFinset u v₂).mp (Finset.mem_filter.mp hv₂).1,
                (hact4 v₁).mpr (Finset.mem_filter.mp hv₁).2,
                (hact4 v₂).mpr (Finset.mem_filter.mp hv₂).2, hne⟩⟩
          rw [hge2]
          constructor
          · rintro ⟨⟨h1, _, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h1, h2⟩, h3⟩
        have hpidx : (s3_of m u).pairIdx = pairIdx := (hfields u).1
        have hrk_eq : schedRank L (s3_of m u).pairIdx = r := by rw [hpidx]
        dsimp only [f4, s4_of]
        rw [hpay, hrk_eq, hw_eq]
      let μ4 := (bitScanCarryProtocol (PeelState T B) B L R).run G init4 ((2 * B) * (R * L))
      have hmono : (μ4.toOuterMeasure (f4 ⁻¹' {s4 | s4 ≠ s4_of m})).toReal ≤
          (μ4.toOuterMeasure {bs | ¬ BitScanCorrect G init4 bs}).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ4 _)
          (MeasureTheory.OuterMeasure.mono μ4.toOuterMeasure hsub)
      exact hmono.trans (bitScanCarryProtocol_correct_whp G hn c B L R hL hRpos hcard hR
        (s3_of m) (fun v ↦ (s3_of m v).isExcl) (fun v ↦ (s3_of m v).node.cluster.selfId))
    -- Step 5 failure prob from `s4_of m`: `≤ n^{-c}`.
    have hf5 :
        (((peelStep5Protocol T B L).run G (s4_of m) (R * L)).toOuterMeasure
          {out | ¬ Good345 m out}).toReal ≤ (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
      refine decayStepProtocol_failure_le G hn c L R hL hcard hR _ _ (s4_of m) (Good345 m)
        fun heard hok ↦ ?_
      have h5 := hdet5 m heard hok
      have heq_out : (fun v ↦
          let st := s4_of m v
          let nd :=
            if isBRemNode (schedLayer T L st.pairIdx) (schedRank L st.pairIdx) st.node then
              match heard v with
              | some pid => { st.node with parentId := some pid, isFastChild := false }
              | none => st.node
            else st.node
          ({ node := nd, pairIdx := st.pairIdx, peelStep := st.peelStep + 1,
             isHeavy := false, marked := false, isExcl := false, won := false } : PeelState T B)) =
          fun v ↦
            let st := s4_of m v
            let nd :=
              if isBRemNode i r st.node then
                match heard v with
                | some pid => { st.node with parentId := some pid, isFastChild := false }
                | none => st.node
              else st.node
            { node := nd, pairIdx := pairIdx, peelStep := peelStep + 1,
              isHeavy := false, marked := false, isExcl := false, won := false } := by
        funext v
        have hp1 : (s4_of m v).pairIdx = pairIdx := (hfields v).1
        have hp2 : (s4_of m v).peelStep = peelStep := (hfields v).2.1
        simp only [hp1, hp2]
        rfl
      rw [heq_out]; exact h5
    have hb5 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (((peelStep3Protocol T B L R hB).run G (s2_of m) ((2 * B) * (R * L))).bind
        fun s3 ↦ (peelStep4Protocol T B L R).run G s3 ((2 * B) * (R * L)))
      (fun s4 ↦ (peelStep5Protocol T B L).run G s4 (R * L))
      {s4 | s4 = s4_of m} {out | ¬ Good345 m out}
      (by positivity : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ (-(c : ℝ)))
      (fun s4 _ hs4 ↦ by subst hs4; exact hf5)
    have hb4 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      ((peelStep3Protocol T B L R hB).run G (s2_of m) ((2 * B) * (R * L)))
      (fun s3 ↦ (peelStep4Protocol T B L R).run G s3 ((2 * B) * (R * L)))
      {s3 | s3 = s3_of m} {s4 | s4 ≠ s4_of m}
      (by positivity : (0 : ℝ) ≤ ((2 * B : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)))
      (fun s3 _ hs3 ↦ by subst hs3; exact hf4)
    have hc4 : ({s4 | s4 = s4_of m} : Set _)ᶜ = {s4 | s4 ≠ s4_of m} := rfl
    have hc3 : ({s3 | s3 = s3_of m} : Set _)ᶜ = {s3 | s3 ≠ s3_of m} := rfl
    rw [hc4] at hb5; rw [hc3] at hb4
    have hcast : ((4 * B + 1 : ℕ) : ℝ) = ((2 * B : ℕ) : ℝ) + ((2 * B : ℕ) : ℝ) + 1 := by
      push_cast; ring
    rw [hcast]; linarith
  -- Rewrite the full epoch run as Step 1 → Step 2 (coins `m`) → `step345`.
  have hrun_full :
      (peelEpochProtocol T B L R K_peel hB).run G pst (peelEpochRounds B L R) =
      ((peelStep1Protocol T B L R).run G pst ((2 * B) * (R * L))).bind fun s1 ↦
        ((peelStep2Protocol T B L K_peel).run G s1 1).bind fun s2 ↦
          step345.run G s2 t345 := by
    rw [peelEpochProtocol, peelEpochRounds, hrun5, hrun4, hrun3, hrun2]
    simp only [PMF.bind_bind]
    congr 1; funext s1
    congr 1; funext s2
    have hr5' := RadioProtocol.seq_run
      ((peelStep3Protocol T B L R hB).seq ((2 * B) * (R * L)) (peelStep4Protocol T B L R))
      ((2 * B) * (R * L) + (2 * B) * (R * L)) (peelStep5Protocol T B L) G s2 (R * L)
    have hr4' := RadioProtocol.seq_run
      (peelStep3Protocol T B L R hB) ((2 * B) * (R * L))
      (peelStep4Protocol T B L R) G s2 ((2 * B) * (R * L))
    rw [show step345.run G s2 t345 = _ from hr5', hr4', PMF.bind_bind]
  -- Exact Step 2 distribution from `s1_exact`!
  let P_m : PMF (V → Bool) := Cslib.Probability.PMF.pi fun _ : V ↦ bernoulliReal (peelProb k)
  have hstep2_eq :
      (peelStep2Protocol T B L K_peel).run G s1_exact 1 = P_m.map s2_of := by
    rw [peelStep2Protocol, localSampleProtocol_run]
    have hdist : (fun v : V ↦ bernoulliReal (peelProb (L - (s1_exact v).peelStep / K_peel))) =
        fun _ : V ↦ bernoulliReal (peelProb k) := by
      funext v; simp [s1_exact, (hfields v).2.1, k]
    rw [hdist]
  -- Part 1: Failure probability `ℙ(¬ GoodNext) ≤ (6 * B + 1) * n ^ (-c)`.
  have hpart1 :
      (((peelEpochProtocol T B L R K_peel hB).run G pst (peelEpochRounds B L R)).toOuterMeasure
        {pst' | ¬ GoodNext pst'}).toReal ≤
      ((6 * B + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    rw [hrun_full]
    have hb1 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      ((peelStep1Protocol T B L R).run G pst ((2 * B) * (R * L)))
      (fun s1 ↦ ((peelStep2Protocol T B L K_peel).run G s1 1).bind fun s2 ↦
        step345.run G s2 t345)
      {s1 | s1 = s1_exact} {pst' | ¬ GoodNext pst'}
      (by positivity : (0 : ℝ) ≤ ((4 * B + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)))
      (fun s1 _ hs1 ↦ by
        subst hs1
        rw [hstep2_eq, PMF.bind_map]
        have hb2 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
          P_m (fun m ↦ step345.run G (s2_of m) t345) Set.univ {pst' | ¬ GoodNext pst'}
          (by positivity : (0 : ℝ) ≤ ((4 * B + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)))
          (fun m _ _ ↦ by
            have hsub : {pst' | ¬ GoodNext pst'} ⊆ {pst' | ¬ Good345 m pst'} :=
              fun out hnot hg ↦ hnot hg.1
            have hmono := ENNReal.toReal_mono
              (Cslib.Probability.PMF.toOuterMeasure_ne_top (step345.run G (s2_of m) t345) _)
              (MeasureTheory.OuterMeasure.mono (step345.run G (s2_of m) t345).toOuterMeasure hsub)
            exact hmono.trans (hfail345 m))
        simpa [Set.compl_univ] using hb2)
    have hc1 : ({s1 | s1 = s1_exact} : Set _)ᶜ = {s1 | s1 ≠ s1_exact} := rfl
    rw [hc1] at hb1
    have hcast : ((6 * B + 1 : ℕ) : ℝ) = ((2 * B : ℕ) : ℝ) + ((4 * B + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast]; linarith
  -- Part 2: Geometric shrinkage `𝔼[|B_k'|] ≤ (31/32) |B_k| + n * (6 B + 1) * n^{-c}`!
  -- First, for every `v ∈ bucketFinset G i r k sched`, prove `ℙ_{m ∼ P_m}(∃ u ∈ hWin m, G.Adj v u)
  -- ≥ 1 / 32`!
  have hrem_prob : ∀ v ∈ bucketFinset G i r k sched,
      (1 / 32 : ℝ) ≤ (P_m.toOuterMeasure {m | ∃ u ∈ hWin m, G.Adj v u}).toReal := by
    intro v hv
    have hvbrem : v ∈ bRemFinset i r sched := (mem_bucketFinset_iff ..).mp hv |>.1
    have hdeg_ge : 2 ^ k ≤ heavyDeg G i r sched v := (mem_bucketFinset_iff ..).mp hv |>.2
    let N_v : Finset V := (G.neighborFinset v).filter fun u ↦ u ∈ heavyFinset G i r sched
    have hNv_card : 2 ^ k ≤ N_v.card := by rw [heavyDeg_eq] at hdeg_ge; exact hdeg_ge
    -- For each `u ∈ N_v`, pick a second neighbor `v' ∈ (N(u) ∩ B_rem) \ {v}`!
    have hex_v' : ∀ u ∈ N_v, ∃ v' ∈ bRemFinset i r sched, G.Adj u v' ∧ v' ≠ v := fun u hu ↦ by
      have huH : u ∈ heavyFinset G i r sched := (Finset.mem_filter.mp hu).2
      have h2 : 2 ≤ ((G.neighborFinset u).filter fun x ↦ x ∈ bRemFinset i r sched).card :=
        ((mem_heavyFinset_iff ..).mp huH).2
      obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ :=
        Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by norm_num) h2)
      by_cases h1 : x₁ = v
      · subst h1
        exact ⟨x₂, (Finset.mem_filter.mp hx₂).2,
          (G.mem_neighborFinset u x₂).mp (Finset.mem_filter.mp hx₂).1, hne.symm⟩
      · exact ⟨x₁, (Finset.mem_filter.mp hx₁).2,
          (G.mem_neighborFinset u x₁).mp (Finset.mem_filter.mp hx₁).1, h1⟩
    let partner (u : V) : V := if h : u ∈ N_v then Classical.choose (hex_v' u h) else v
    let S_u (u : V) : Finset V :=
      (N_v ∪ (G.neighborFinset (partner u)).filter fun w ↦ w ∈ heavyFinset G i r sched).erase u
    have hcyl_sub : {m : V → Bool | ∃ u ∈ N_v, m u = true ∧ ∀ w ∈ S_u u, m w = false} ⊆
        {m : V → Bool | ∃ u ∈ hWin m, G.Adj v u} := by
      intro m ⟨u, huN, hmu, hS0⟩
      have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_filter.mp huN).1
      have huH : u ∈ heavyFinset G i r sched := (Finset.mem_filter.mp huN).2
      have hu_mark : u ∈ hMark m := Finset.mem_filter.mpr ⟨huH, hmu⟩
      have hv'_spec := Classical.choose_spec (hex_v' u huN)
      let v' := partner u
      have hv'b : v' ∈ bRemFinset i r sched := by
        simp only [v', partner, huN, ↓reduceDIte]; exact hv'_spec.1
      have huv' : G.Adj u v' := by simp only [v', partner, huN, ↓reduceDIte]; exact hv'_spec.2.1
      have hv'ne : v' ≠ v := by simp only [v', partner, huN, ↓reduceDIte]; exact hv'_spec.2.2
      have hv_excl : v ∈ bExcl m := by
        refine Finset.mem_filter.mpr ⟨hvbrem, ?_⟩
        have hsing : ((G.neighborFinset v).filter fun w ↦ w ∈ hMark m) = {u} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_singleton, hMark]
          constructor
          · rintro ⟨hvw, hwH, hmw⟩
            by_contra hwu
            have hwS : w ∈ S_u u := Finset.mem_erase.mpr
              ⟨hwu, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvw, hwH⟩)⟩
            have := hS0 w hwS; rw [hmw] at this; cases this
          · intro hwu; rw [hwu]; exact ⟨(G.mem_neighborFinset v u).mpr hvu, huH, hmu⟩
        rw [hsing, Finset.card_singleton]
      have hv'_excl : v' ∈ bExcl m := by
        refine Finset.mem_filter.mpr ⟨hv'b, ?_⟩
        have hsing : ((G.neighborFinset v').filter fun w ↦ w ∈ hMark m) = {u} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_singleton, hMark]
          constructor
          · rintro ⟨hv'w, hwH, hmw⟩
            by_contra hwu
            have hwS : w ∈ S_u u := Finset.mem_erase.mpr
              ⟨hwu, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv'w, hwH⟩)⟩
            have := hS0 w hwS; rw [hmw] at this; cases this
          · intro hwu; rw [hwu]; exact ⟨(G.mem_neighborFinset v' u).mpr huv'.symm, huH, hmu⟩
        rw [hsing, Finset.card_singleton]
      have hu_win : u ∈ hWin m := by
        refine Finset.mem_filter.mpr ⟨hu_mark, ?_⟩
        have hsub2 : ({v, v'} : Finset V) ⊆ (G.neighborFinset u).filter fun x ↦ x ∈ bExcl m := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hxv | hx'
          · rw [hxv]; exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr hvu.symm, hv_excl⟩
          · rw [Finset.mem_singleton.mp hx']
            exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u v').mpr huv', hv'_excl⟩
        have h2 := Finset.card_le_card hsub2
        rw [Finset.card_pair hv'ne.symm] at h2; exact h2
      exact ⟨u, hu_win, hvu⟩
    have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top P_m _)
      (MeasureTheory.OuterMeasure.mono P_m.toOuterMeasure hcyl_sub)
    by_cases hk0 : k = 0
    · -- Case `k = 0`: `peelProb 0 = 1`, `N_v.card = 1`, `S_u = ∅`, probability is `1 ≥ 1 / 32`!
      have hp1 : peelProb k = 1 := by rw [hk0, peelProb_zero]
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by rw [hk0] at hNv_card; omega : 0 < N_v.card)
      have hSu0_emp : S_u u₀ = ∅ := by
        ext w
        simp only [Finset.notMem_empty, iff_false]
        intro hw
        rcases Finset.mem_erase.mp hw with ⟨hwu, hwU⟩
        rcases Finset.mem_union.mp hwU with hwN | hwN'
        · have hcap0 : heavyDeg G i r sched v < 2 ^ (k + 1) := hcap v hvbrem
          rw [hk0, heavyDeg_eq] at hcap0
          have h2 := Finset.card_le_card
            (Finset.insert_subset_iff.mpr ⟨hu₀, Finset.singleton_subset_iff.mpr hwN⟩)
          rw [Finset.card_pair hwu.symm] at h2
          dsimp only [N_v] at h2
          omega
        · have hv'_spec := Classical.choose_spec (hex_v' u₀ hu₀)
          have hv'b : partner u₀ ∈ bRemFinset i r sched := by
            simp only [partner, hu₀, ↓reduceDIte]; exact hv'_spec.1
          have huv' : G.Adj u₀ (partner u₀) := by
            simp only [partner, hu₀, ↓reduceDIte]; exact hv'_spec.2.1
          have hcap' : heavyDeg G i r sched (partner u₀) < 2 ^ (k + 1) := hcap (partner u₀) hv'b
          rw [hk0, heavyDeg_eq] at hcap'
          have hu₀_in : u₀ ∈ (G.neighborFinset (partner u₀)).filter
              (fun x ↦ x ∈ heavyFinset G i r sched) :=
            Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr huv'.symm,
              (Finset.mem_filter.mp hu₀).2⟩
          have h2 := Finset.card_le_card
            (Finset.insert_subset_iff.mpr ⟨hu₀_in, Finset.singleton_subset_iff.mpr hwN'⟩)
          rw [Finset.card_pair hwu.symm] at h2; omega
      have hsub_u0 : {m : V → Bool | m u₀ = true ∧ ∀ w ∈ S_u u₀, m w = false} ⊆
          {m : V → Bool | ∃ u ∈ N_v, m u = true ∧ ∀ w ∈ S_u u, m w = false} :=
        fun m hm ↦ ⟨u₀, hu₀, hm⟩
      have hm0 := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top P_m _)
        (MeasureTheory.OuterMeasure.mono P_m.toOuterMeasure hsub_u0)
      have heq1 := bernoulli_cylinder_prob_eq (peelProb_nonneg k) (peelProb_le_one k) u₀ (S_u u₀)
        (Finset.notMem_erase u₀ _)
      have h1rhs : peelProb k * (1 - peelProb k) ^ (S_u u₀).card = 1 := by
        rw [hp1, hSu0_emp, Finset.card_empty, pow_zero, mul_one]
      rw [h1rhs] at heq1
      have : (1 : ℝ) ≤ (P_m.toOuterMeasure {m | ∃ u ∈ hWin m, G.Adj v u}).toReal := by
        rw [← heq1]; exact hm0.trans hmono
      linarith
    · -- Case `k ≥ 1`: `peelProb k = 2^{-(k+1)} ≤ 1/4 ≤ 1/2`, `|S_u| ≤ 2^(k+2)`, prob `≥ 1/32`!
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hpk_eq : peelProb k = (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := peelProb_of_ne_zero hk0
      have hpk_half : peelProb k ≤ 1 / 2 := by
        rw [hpk_eq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
        exact inv_anti₀ (by norm_num) (le_trans (by norm_num)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ k + 1)))
      have hS_card : ∀ u ∈ N_v, (S_u u).card ≤ 2 ^ (k + 2) := fun u hu ↦ by
        have hv'_spec := Classical.choose_spec (hex_v' u hu)
        have hv'b : partner u ∈ bRemFinset i r sched := by
          simp only [partner, hu, ↓reduceDIte]; exact hv'_spec.1
        have h1 : N_v.card < 2 ^ (k + 1) := by
          have hc : heavyDeg G i r sched v < 2 ^ (k + 1) := hcap v hvbrem
          rw [heavyDeg_eq] at hc; exact hc
        have h2 : ((G.neighborFinset (partner u)).filter fun w ↦ w ∈ heavyFinset G i r sched).card <
            2 ^ (k + 1) := by
          have hc : heavyDeg G i r sched (partner u) < 2 ^ (k + 1) := hcap (partner u) hv'b
          rw [heavyDeg_eq] at hc; exact hc
        have h3 : (S_u u).card ≤ N_v.card +
            ((G.neighborFinset (partner u)).filter fun w ↦ w ∈ heavyFinset G i r sched).card :=
          (Finset.card_erase_le).trans (Finset.card_union_le _ _)
        have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ]; ring
        omega
      have hcyl := bernoulli_bipartite_cylinder_ge (peelProb_nonneg k) hpk_half N_v S_u
        (2 ^ (k + 2)) (fun u _ ↦ Finset.notMem_erase u _)
        (fun u _ w hw ↦ Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hw).1, Finset.mem_union_left _ (Finset.mem_erase.mp hw).2⟩)
        hS_card
      have hval : (1 / 32 : ℝ) ≤ (N_v.card : ℝ) * peelProb k *
          (4 : ℝ) ^ (-(peelProb k * ((2 ^ (k + 2) : ℕ) : ℝ))) := by
        have hN_ge : ((2 ^ k : ℕ) : ℝ) ≤ (N_v.card : ℝ) := by exact_mod_cast hNv_card
        have h2k_eq : ((2 ^ k : ℕ) : ℝ) * peelProb k = (1 / 2 : ℝ) := by
          rw [hpk_eq, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_natCast, pow_succ]
          have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [hne]
        have hprod2 : peelProb k * ((2 ^ (k + 2) : ℕ) : ℝ) = 2 := by
          rw [hpk_eq, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_natCast]
          have hne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
          have h2eq : (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 1) * 2 := by rw [pow_succ]
          rw [h2eq]
          field_simp [hne]
        rw [hprod2]
        have h4 : (4 : ℝ) ^ (-(2 : ℝ)) = 1 / 16 := by norm_num
        rw [h4]
        have h1 : (1 / 2 : ℝ) ≤ (N_v.card : ℝ) * peelProb k := by
          rw [← h2k_eq]; exact mul_le_mul_of_nonneg_right hN_ge (peelProb_nonneg k)
        linarith
      exact hval.trans (hcyl.trans hmono)
  -- Assemble the `ℝ≥0∞` expected bucket-size upper bound!
  refine ⟨hpart1, ?_⟩
  rw [hrun_full, tsum_bind_mul]
  let φ : (V → PeelState T B) → ℝ≥0∞ := fun pst' ↦
    if GoodNext pst' then ENNReal.ofReal ((bucketFinset G i r k (fun v ↦ (pst' v).node)).card : ℝ)
    else 0
  have hφ_le_n : ∀ pst', φ pst' ≤ ENNReal.ofReal (Fintype.card V : ℝ) := fun pst' ↦ by
    dsimp only [φ]; split_ifs
    · exact ENNReal.ofReal_le_ofReal (by exact_mod_cast Finset.card_le_univ _)
    · exact zero_le
  -- Bound the inner expectation starting from `s1_exact`.
  have hinner_exact :
      ∑' pst', (((peelStep2Protocol T B L K_peel).run G s1_exact 1).bind
        fun s2 ↦ step345.run G s2 t345) pst' * φ pst' ≤
      ENNReal.ofReal ((31 / 32 : ℝ) * ((bucketFinset G i r k sched).card : ℝ) +
        (Fintype.card V : ℝ) * ((4 * B + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ))) := by
    rw [hstep2_eq, PMF.bind_map, tsum_bind_mul]
    let surv (m : V → Bool) : ℝ :=
      ∑ v ∈ bucketFinset G i r k sched, if (∃ u ∈ hWin m, G.Adj v u) then (0 : ℝ) else 1
    have hsurv_nn : ∀ m, 0 ≤ surv m := fun m ↦
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hm_bound : ∀ m : V → Bool,
        ∑' pst', step345.run G (s2_of m) t345 pst' * φ pst' ≤
          ENNReal.ofReal (surv m) +
            ENNReal.ofReal (Fintype.card V : ℝ) *
              (step345.run G (s2_of m) t345).toOuterMeasure {out | ¬ Good345 m out} := by
      intro m
      have hpt : ∀ pst', step345.run G (s2_of m) t345 pst' * φ pst' ≤
          step345.run G (s2_of m) t345 pst' * ENNReal.ofReal (surv m) +
          ENNReal.ofReal (Fintype.card V : ℝ) *
            Set.indicator {out | ¬ Good345 m out} (step345.run G (s2_of m) t345) pst' :=
              fun pst' ↦ by
        by_cases hg : Good345 m pst'
        · have hnot : pst' ∉ ({out | ¬ Good345 m out} : Set _) := by simp [hg]
          rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          dsimp only [φ]
          simp only [hg.1, ↓reduceIte]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard_le :
              ((bucketFinset G i r k (fun x ↦ (pst' x).node)).card : ℝ) ≤
              (((bucketFinset G i r k sched).filter fun v ↦ ¬ ∃ u ∈ hWin m,
                G.Adj v u).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hg.2
          have hsurv_eq :
              surv m =
              (((bucketFinset G i r k sched).filter fun v ↦ ¬ ∃ u ∈ hWin m,
                G.Adj v u).card : ℝ) := by
            dsimp only [surv]
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
          linarith
        · have hmem : pst' ∈ ({out | ¬ Good345 m out} : Set _) := hg
          rw [Set.indicator_of_mem hmem]
          calc step345.run G (s2_of m) t345 pst' * φ pst'
              ≤ step345.run G (s2_of m) t345 pst' * ENNReal.ofReal (Fintype.card V : ℝ) :=
                mul_le_mul_of_nonneg_left (hφ_le_n pst') zero_le
            _ = ENNReal.ofReal (Fintype.card V : ℝ) * step345.run G (s2_of m) t345 pst' :=
              mul_comm _ _
            _ ≤ _ := le_add_self
      calc ∑' pst', step345.run G (s2_of m) t345 pst' * φ pst'
          ≤ ∑' pst', (step345.run G (s2_of m) t345 pst' * ENNReal.ofReal (surv m) +
              ENNReal.ofReal (Fintype.card V : ℝ) *
                Set.indicator {out | ¬ Good345 m out} (step345.run G (s2_of m) t345) pst') :=
            tsum_le_tsum hpt
        _ = (∑' pst', step345.run G (s2_of m) t345 pst' * ENNReal.ofReal (surv m)) +
            (∑' pst', ENNReal.ofReal (Fintype.card V : ℝ) *
              Set.indicator {out | ¬ Good345 m out} (step345.run G (s2_of m) t345) pst') :=
            tsum_add
        _ = ENNReal.ofReal (surv m) +
            ENNReal.ofReal (Fintype.card V : ℝ) *
              (step345.run G (s2_of m) t345).toOuterMeasure {out | ¬ Good345 m out} := by
            rw [ENNReal.tsum_mul_right, (step345.run G (s2_of m) t345).tsum_coe, one_mul,
              ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]
    have hfail345_enn : ∀ m,
        (step345.run G (s2_of m) t345).toOuterMeasure {out | ¬ Good345 m out} ≤
          ENNReal.ofReal (((4 * B + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ))) := fun m ↦ by
      have hle := ENNReal.ofReal_le_ofReal (hfail345 m)
      rwa [ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hle
    have hsum_surv :
        ∑' m, P_m m * ENNReal.ofReal (surv m) ≤
          ENNReal.ofReal ((31 / 32 : ℝ) * ((bucketFinset G i r k sched).card : ℝ)) := by
      rw [tsum_fintype]
      have hlhs_eq :
          (∑ m : V → Bool, P_m m * ENNReal.ofReal (surv m)) =
          ENNReal.ofReal (∑ m : V → Bool, (P_m m).toReal * surv m) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ mul_nonneg ENNReal.toReal_nonneg (hsurv_nn m)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (P_m.apply_ne_top m)]
      rw [hlhs_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hswap :
          (∑ m : V → Bool, (P_m m).toReal * surv m) =
          ∑ v ∈ bucketFinset G i r k sched,
            (1 - (P_m.toOuterMeasure {m | ∃ u ∈ hWin m, G.Adj v u}).toReal) := by
        dsimp only [surv]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P_m
          {m | ∃ u ∈ hWin m, G.Adj v u}
        have hcomp_eq :
            (P_m.toOuterMeasure ({m | ∃ u ∈ hWin m, G.Adj v u} : Set _)ᶜ).toReal =
            ∑ m : V → Bool, (P_m m).toReal * if (∃ u ∈ hWin m, G.Adj v u) then (0 : ℝ) else 1 := by
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases h : ∃ u ∈ hWin m, G.Adj v u
          · have hnm : m ∉ ({m | ∃ u ∈ hWin m, G.Adj v u} : Set _)ᶜ := by simp [h]
            simp [h, hnm]
          · have hm : m ∈ ({m | ∃ u ∈ hWin m, G.Adj v u} : Set _)ᶜ := by simp [h]
            simp [h, hm]
        linarith
      rw [hswap]
      calc ∑ v ∈ bucketFinset G i r k sched,
              (1 - (P_m.toOuterMeasure {m | ∃ u ∈ hWin m, G.Adj v u}).toReal)
          ≤ ∑ _v ∈ bucketFinset G i r k sched, (31 / 32 : ℝ) :=
            Finset.sum_le_sum fun v hv ↦ by linarith [hrem_prob v hv]
        _ = (31 / 32 : ℝ) * ((bucketFinset G i r k sched).card : ℝ) := by
            simp [nsmul_eq_mul]; ring
    calc ∑' m, P_m m * ∑' pst', step345.run G (s2_of m) t345 pst' * φ pst'
        ≤ ∑' m, P_m m * (ENNReal.ofReal (surv m) +
            ENNReal.ofReal (Fintype.card V : ℝ) *
              ENNReal.ofReal (((4 * B + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)))) :=
          tsum_le_tsum fun m ↦ mul_le_mul_of_nonneg_left
            ((hm_bound m).trans (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (hfail345_enn m) zero_le))) zero_le
      _ = (∑' m, P_m m * ENNReal.ofReal (surv m)) +
          (∑' m, P_m m * (ENNReal.ofReal (Fintype.card V : ℝ) *
            ENNReal.ofReal (((4 * B + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ))))) := by
            simp_rw [mul_add, tsum_add]
      _ ≤ ENNReal.ofReal ((31 / 32 : ℝ) * ((bucketFinset G i r k sched).card : ℝ)) +
          ENNReal.ofReal (Fintype.card V : ℝ) *
            ENNReal.ofReal (((4 * B + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ))) := by
            refine add_le_add hsum_surv ?_
            rw [ENNReal.tsum_mul_right, P_m.tsum_coe, one_mul]
      _ = ENNReal.ofReal ((31 / 32 : ℝ) * ((bucketFinset G i r k sched).card : ℝ) +
          (Fintype.card V : ℝ) * ((4 * B + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ))) := by
            rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
            congr 1; ring
  -- Combine Step 1 (`s1 = s1_exact` vs `s1 ≠ s1_exact`) with `hinner_exact`!
  have hfail1_enn :
      ((peelStep1Protocol T B L R).run G pst ((2 * B) * (R * L))).toOuterMeasure
        {s1 | s1 ≠ s1_exact} ≤
      ENNReal.ofReal (((2 * B : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ))) := by
    have hle := ENNReal.ofReal_le_ofReal hfail1
    rwa [ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hle
  let errInner : ℝ := (31 / 32 : ℝ) * ((bucketFinset G i r k sched).card : ℝ) +
    (Fintype.card V : ℝ) * ((4 * B + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ))
  have hpt1 : ∀ s1,
      ((peelStep1Protocol T B L R).run G pst ((2 * B) * (R * L)) s1) *
        (∑' pst', (((peelStep2Protocol T B L K_peel).run G s1 1).bind
          fun s2 ↦ step345.run G s2 t345) pst' * φ pst') ≤
      ((peelStep1Protocol T B L R).run G pst ((2 * B) * (R * L)) s1) * ENNReal.ofReal errInner +
        ENNReal.ofReal (Fintype.card V : ℝ) *
          Set.indicator {s1 | s1 ≠ s1_exact}
            ((peelStep1Protocol T B L R).run G pst ((2 * B) * (R * L))) s1 := fun s1 ↦ by
    by_cases hs1 : s1 = s1_exact
    · subst hs1
      have hnot : s1_exact ∉ ({s1 | s1 ≠ s1_exact} : Set _) := by simp
      rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left hinner_exact zero_le
    · have hmem : s1 ∈ ({s1 | s1 ≠ s1_exact} : Set _) := hs1
      rw [Set.indicator_of_mem hmem]
      have hle_n :
          ∑' pst', (((peelStep2Protocol T B L K_peel).run G s1 1).bind
            fun s2 ↦ step345.run G s2 t345) pst' * φ pst' ≤
          ENNReal.ofReal (Fintype.card V : ℝ) := by
        calc _ ≤ ∑' pst', (((peelStep2Protocol T B L K_peel).run G s1 1).bind
                fun s2 ↦ step345.run G s2 t345) pst' * ENNReal.ofReal (Fintype.card V : ℝ) :=
              tsum_le_tsum fun pst' ↦ mul_le_mul_of_nonneg_left (hφ_le_n pst') zero_le
          _ = ENNReal.ofReal (Fintype.card V : ℝ) := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      calc _ ≤ ((peelStep1Protocol T B L R).run G pst ((2 * B) * (R * L)) s1) *
              ENNReal.ofReal (Fintype.card V : ℝ) := mul_le_mul_of_nonneg_left hle_n zero_le
        _ = ENNReal.ofReal (Fintype.card V : ℝ) *
              ((peelStep1Protocol T B L R).run G pst ((2 * B) * (R * L)) s1) := mul_comm _ _
        _ ≤ _ := le_add_self
  calc ∑' s1, ((peelStep1Protocol T B L R).run G pst ((2 * B) * (R * L)) s1) *
          (∑' pst', (((peelStep2Protocol T B L K_peel).run G s1 1).bind
            fun s2 ↦ step345.run G s2 t345) pst' * φ pst')
      ≤ ∑' s1, (((peelStep1Protocol T B L R).run G pst ((2 * B) * (R * L)) s1) *
            ENNReal.ofReal errInner +
          ENNReal.ofReal (Fintype.card V : ℝ) *
            Set.indicator {s1 | s1 ≠ s1_exact}
              ((peelStep1Protocol T B L R).run G pst ((2 * B) * (R * L))) s1) :=
        tsum_le_tsum hpt1
    _ = ENNReal.ofReal errInner +
        ENNReal.ofReal (Fintype.card V : ℝ) *
          ((peelStep1Protocol T B L R).run G pst ((2 * B) * (R * L))).toOuterMeasure
            {s1 | s1 ≠ s1_exact} := by
          rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
            ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]
    _ ≤ ENNReal.ofReal errInner +
        ENNReal.ofReal (Fintype.card V : ℝ) *
          ENNReal.ofReal (((2 * B : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hfail1_enn zero_le)
    _ = ENNReal.ofReal ((31 / 32 : ℝ) * ((bucketFinset G i r k sched).card : ℝ) +
        (Fintype.card V : ℝ) * ((6 * B + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ))) := by
        rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1; dsimp only [errInner]; push_cast; ring

end HeavyPeelingEpoch

end Papers.arxiv_2303_16832
