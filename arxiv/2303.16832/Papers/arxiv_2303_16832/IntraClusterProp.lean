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

public import Papers.arxiv_2303_16832.IntraClusterDefs

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intra-Cluster Propagation (`alg:ICP` & `alg:ICP-B`) via Fast/Slow Schedule Interleaving

This module completes **Algorithm `alg:ICP`** (`Intra-Cluster Propagation(ℓ)`) and
**Algorithm `alg:ICP-B`** (Appendix A of Peter Davies, `arXiv:2303.16832`), building on
`downwardICPProtocol` (`IntraClusterDefs.lean`):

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

section UpwardICP

private theorem upTime_inj_near {L R ℓ i₁ i₂ r₁ r₂ : ℕ}
    (h1 : i₁ ≤ ℓ) (h2 : i₂ ≤ ℓ) (hi : i₁ ≤ i₂ + 2 ∧ i₂ ≤ i₁ + 2)
    (heq : icpUpTime L R ℓ i₁ r₁ = icpUpTime L R ℓ i₂ r₂) :
    r₁ = r₂ ∧ i₁ = i₂ := by
  rw [icpUpTime_eq, icpUpTime_eq, icpGap_eq] at heq
  have hr : r₁ = r₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (r₁ + 1) * (2 * (R * L) + 4) ≤ r₂ * (2 * (R * L) + 4) :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, one_mul] at this; omega
    · have : (r₂ + 1) * (2 * (R * L) + 4) ≤ r₁ * (2 * (R * L) + 4) :=
        Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, one_mul] at this; omega
  subst hr
  exact ⟨rfl, by omega⟩

/-- Inductive parent-tree reachability predicate for upward ICP: `UpReachable info sched ℓ cand p`
holds iff some node `u` in `p`'s `≤ ℓ`-subtree holds a non-`none` candidate message. -/
inductive UpReachable {V Msg : Type*} {T B : ℕ}
    (info : V → ClusterNodeInfo T B) (sched : V → ScheduleNodeInfo T B)
    (ℓ : ℕ) (cand : V → Option Msg) : V → Prop
  | base {v i} : (info v).interiorLvl = some i → i ≤ ℓ → (cand v).isSome = true →
      UpReachable info sched ℓ cand v
  | step {c p i} : (info c).interiorLvl = some (i + 1) → i + 1 ≤ ℓ →
      (info p).interiorLvl = some i → (sched c).parentId = some (info p).selfId →
      UpReachable info sched ℓ cand c → UpReachable info sched ℓ cand p

private theorem upReachable_to_center {V Msg : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {M : Finset V} {T B L ℓ : ℕ}
    {info : V → ClusterNodeInfo T B} (hpart : PartitionGood G M T B info)
    {sched : V → ScheduleNodeInfo T B} (hsched : ScheduleGood G M T B L info sched)
    {cand : V → Option Msg} {w : V} (hw : (info w).interiorLvl = some 0) :
    ∀ i u, (info u).interiorLvl = some i → i ≤ ℓ → (info u).centerId = (info w).selfId →
      UpReachable info sched ℓ cand u → UpReachable info sched ℓ cand w := by
  intro i
  induction i with
  | zero =>
    intro u hu _ hcid hreach
    have huw : u = w := hpart.ids_injective
      ((partition_layer_zero_centerId hconn hpart hu).symm.trans hcid)
    subst huw; exact hreach
  | succ i ih =>
    intro u hu hi hcid hreach
    rcases hsched.parent_spec u i hu with ⟨p, _, hpl, hpc, hppar, _⟩
    exact ih p hpl (by omega) (hpc.trans hcid)
      (UpReachable.step hu hi hpl hppar hreach)

/-- Local node state during one upward ICP pass, carrying arbitrary auxiliary data `Carry`. -/
@[ext]
structure UpICPState (T B : ℕ) (Msg Carry : Type*) where
  /-- Precomputed fast/slow intra-cluster schedule info at this node. -/
  sched : ScheduleNodeInfo T B
  /-- Best strictly-higher candidate message known at this node so far. -/
  upVal : Option Msg
  /-- Current macro-block counter `0, 1, ..., icpNumBlocks L R ℓ`. -/
  blockIdx : ℕ
  /-- Auxiliary local payload preserved untouched across the pass. -/
  carry : Carry

/-- Fast-channel transmit rule for round `j < R * L` of an upward ICP macro-block. -/
def upICPFastSend {T B : ℕ} {Msg Carry : Type*} (L R ℓ : ℕ)
    (j : ℕ) (st : UpICPState T B Msg Carry) : Option (Option (Fin B → Bool) × Msg) :=
  match st.sched.cluster.interiorLvl, st.upVal with
  | some (i + 1), some m =>
    if i + 1 ≤ ℓ && st.sched.isFastChild &&
        decide (icpUpTime L R ℓ (i + 1) st.sched.rk = st.blockIdx * (R * L) + j) then
      some (st.sched.parentId, m)
    else none
  | _, _ => none

/-- Fast-channel receive rule for round `j < R * L` of an upward ICP macro-block. -/
def upICPFastRecv {T B : ℕ} {Msg Carry : Type*} [LinearOrder Msg] (ℓ : ℕ)
    (_j : ℕ) (st : UpICPState T B Msg Carry) (heard : Option (Option (Fin B → Bool) × Msg)) :
    UpICPState T B Msg Carry :=
  match st.sched.cluster.interiorLvl, heard with
  | some i, some (pid, m) =>
    if i ≤ ℓ && (pid == some st.sched.cluster.selfId) then
      { st with upVal := optMax st.upVal (some m) }
    else st
  | _, _ => st

/-- Slow-channel `Decay` message snapshot at the start of an upward ICP macro-block. -/
def upICPSlowMsg {T B : ℕ} {Msg Carry : Type*} (ℓ : ℕ)
    (st : UpICPState T B Msg Carry) : Option ((Fin B → Bool) × Msg) :=
  match st.sched.cluster.interiorLvl, st.upVal with
  | some i, some m => if i ≤ ℓ then some (st.sched.cluster.centerId, m) else none
  | _, _ => none

/-- End-of-block merge for one upward ICP macro-block. -/
def upICPMerge {T B : ℕ} {Msg Carry : Type*} [LinearOrder Msg] (ℓ : ℕ)
    (st : UpICPState T B Msg Carry) (heard : Option ((Fin B → Bool) × Msg)) :
    UpICPState T B Msg Carry :=
  let up' :=
    match st.sched.cluster.interiorLvl, heard with
    | some i, some (cid, m) =>
      if i ≤ ℓ && (cid == st.sched.cluster.centerId) then optMax st.upVal (some m) else st.upVal
    | _, _ => st.upVal
  { st with upVal := up', blockIdx := st.blockIdx + 1 }

/-- One `(2 * R * L)`-round interleaved macro-block of upward ICP. -/
noncomputable def upICPBlockProtocol (T B L R ℓ : ℕ) (Msg Carry : Type*) [LinearOrder Msg] :=
  (prodDetDecay L
    (upICPFastSend (T := T) (B := B) (Msg := Msg) (Carry := Carry) L R ℓ)
    (upICPFastRecv (T := T) (B := B) (Msg := Msg) (Carry := Carry) ℓ)
    (upICPSlowMsg (T := T) (B := B) (Msg := Msg) (Carry := Carry) ℓ)).mapOutput
    fun p ↦ upICPMerge ℓ p.1 p.2

/-- Full upward intra-cluster convergecast protocol (`icpPhaseRounds L R ℓ = O(ℓ + log^3 n)` rounds)
for arbitrary `[LinearOrder Msg]`. Input is `(sched, cand, carry)` and output is `(upVal,
  carry)`. -/
noncomputable def upwardICPProtocol (T B L R ℓ : ℕ) (Msg Carry : Type*) [LinearOrder Msg] :=
  ((radioIterate (upICPBlockProtocol T B L R ℓ Msg Carry) (2 * (R * L))).comapInput
    fun inp : ScheduleNodeInfo T B × Option Msg × Carry ↦
      let uv0 :=
        match inp.1.cluster.interiorLvl with
        | some i => if i ≤ ℓ then inp.2.1 else none
        | none => none
      ({ sched := inp.1, upVal := uv0, blockIdx := 0, carry := inp.2.2 } :
        UpICPState T B Msg Carry)).mapOutput
    fun st ↦ (st.upVal, st.carry)

/-- **Upward ICP Correctness Theorem**: given `PartitionGood` and `ScheduleGood`,
`upwardICPProtocol` runs in `icpPhaseRounds L R ℓ = O(ℓ + R * L^2)` rounds and w.h.p.
(failure `≤ icpNumBlocks L R ℓ * n^(-c)`) delivers SOME genuine message from
`{u ∈ I(C_w) | lvl u ≤ ℓ ∧ (cand u).isSome}` to every cluster center `w` whose `ℓ`-interior holds
one, preserving `carry` identically and never inventing or leaking messages across clusters. -/
theorem upwardICPProtocol_correct_whp {V Msg Carry : Type*} [Fintype V] [LinearOrder Msg]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {M : Finset V} {T B L R ℓ c : ℕ}
    (hL : 1 ≤ L) (hRpos : 0 < R) (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R : ℝ))
    {info : V → ClusterNodeInfo T B} (hpart : PartitionGood G M T B info)
    {sched : V → ScheduleNodeInfo T B} (hsched : ScheduleGood G M T B L info sched)
    (cand : V → Option Msg) (carry : V → Carry) :
    (((upwardICPProtocol T B L R ℓ Msg Carry).run G
        (fun v ↦ (sched v, cand v, carry v)) (icpPhaseRounds L R ℓ)).toOuterMeasure
      {out | ¬ ((∀ v, (out v).2 = carry v) ∧
        (∀ v m, (out v).1 = some m →
          ∃ u iu, (info u).interiorLvl = some iu ∧ iu ≤ ℓ ∧
            (info u).centerId = (info v).centerId ∧ cand u = some m) ∧
        (∀ w, (info w).interiorLvl = some 0 →
          (∃ u iu, (info u).interiorLvl = some iu ∧ iu ≤ ℓ ∧
            (info u).centerId = (info w).selfId ∧ (cand u).isSome = true) →
          ((out w).1).isSome = true))}).toReal ≤
      (icpNumBlocks L R ℓ : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
  classical
  have hRL : 0 < R * L := Nat.mul_pos hRpos (by omega)
  have h2RL : 0 < 2 * (R * L) := by omega
  rw [upwardICPProtocol, icpPhaseRounds_eq, RadioProtocol.mapOutput_run,
    RadioProtocol.comapInput_run,
    radioIterate_run_eq_iterBind _ _ h2RL, PMF.toOuterMeasure_map_apply]
  let initSt : V → UpICPState T B Msg Carry := fun v ↦
    let uv0 :=
      match (sched v).cluster.interiorLvl with
      | some i => if i ≤ ℓ then cand v else none
      | none => none
    { sched := sched v, upVal := uv0, blockIdx := 0, carry := carry v }
  let UpSound (st : V → UpICPState T B Msg Carry) : Prop :=
    ∀ v m, (st v).upVal = some m →
      ∃ u iu, (info u).interiorLvl = some iu ∧ iu ≤ ℓ ∧
        (info u).centerId = (info v).centerId ∧ cand u = some m
  let UpBlockInv (b : ℕ) (st : V → UpICPState T B Msg Carry) : Prop :=
    (∀ v, (st v).sched = sched v ∧ (st v).blockIdx = b ∧ (st v).carry = carry v) ∧
    UpSound st ∧
    (∀ v i, (info v).interiorLvl = some i → i ≤ ℓ → (cand v).isSome = true →
      (st v).upVal.isSome = true) ∧
    (∀ v i, (info v).interiorLvl = some i → i ≤ ℓ → UpReachable info sched ℓ cand v →
      icpUpTime L R ℓ i (sched v).rk ≤ b * (R * L) → (st v).upVal.isSome = true) ∧
    (∀ p ip, (info p).interiorLvl = some ip → ip ≤ ℓ →
      ∀ c, G.Adj p c → (info c).interiorLvl = some (ip + 1) → ip + 1 ≤ ℓ →
        (sched c).parentId = some (info p).selfId →
        (sched c).isFastChild = false → (sched c).rk < (sched p).rk →
        UpReachable info sched ℓ cand c →
        icpUpTime L R ℓ (ip + 1) (sched c).rk + (R * L) ≤ b * (R * L) →
        (st p).upVal.isSome = true)
  have hrecv_pres : ∀ j (st : UpICPState T B Msg Carry) heard,
      (upICPFastRecv ℓ j st heard).sched = st.sched ∧
      (upICPFastRecv ℓ j st heard).blockIdx = st.blockIdx ∧
      (upICPFastRecv ℓ j st heard).carry = st.carry ∧
      (st.upVal.isSome = true → (upICPFastRecv ℓ j st heard).upVal.isSome = true) := by
    intro j st heard
    unfold upICPFastRecv
    cases st.sched.cluster.interiorLvl with
    | none => exact ⟨rfl, rfl, rfl, id⟩
    | some i =>
      cases heard with
      | none => exact ⟨rfl, rfl, rfl, id⟩
      | some hm =>
        rcases hm with ⟨pid, m'⟩
        dsimp only
        split_ifs
        · exact ⟨rfl, rfl, rfl, optMax_isSome_left⟩
        · exact ⟨rfl, rfl, rfl, id⟩
  have hstep : ∀ b st, UpBlockInv b st →
      (((upICPBlockProtocol T B L R ℓ Msg Carry).run G st (2 * (R * L))).toOuterMeasure
        {st' | ¬ UpBlockInv (b + 1) st'}).toReal ≤ (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    intro b st ⟨hmeta, hsnd, hbase, hup, hslow⟩
    refine prodDetDecay_map_failure_le G hn c L R hL hcard hR _ _ _ _ st (UpBlockInv (b + 1))
      fun heard hok ↦ ?_
    let fRun := detRun G
      (upICPFastSend (T := T) (B := B) (Msg := Msg) (Carry := Carry) L R ℓ)
      (upICPFastRecv (T := T) (B := B) (Msg := Msg) (Carry := Carry) ℓ) st
    have hfast : ∀ j ≤ R * L,
        (∀ v, (fRun j v).sched = sched v ∧ (fRun j v).blockIdx = b ∧ (fRun j v).carry = carry v) ∧
        UpSound (fRun j) ∧
        (∀ v, (st v).upVal.isSome = true → (fRun j v).upVal.isSome = true) ∧
        (∀ v i, (info v).interiorLvl = some i → i ≤ ℓ → UpReachable info sched ℓ cand v →
          icpUpTime L R ℓ i (sched v).rk ≤ b * (R * L) + j → (fRun j v).upVal.isSome = true) := by
      intro j
      induction j with
      | zero =>
        intro _
        have hf0 : fRun 0 = st := detRun_zero ..
        rw [hf0]
        refine ⟨hmeta, hsnd, fun _ h ↦ h, fun v i hvi hi hr ht ↦
          hup v i hvi hi hr (by simpa using ht)⟩
      | succ j ih =>
        intro hj
        rcases ih (by omega) with ⟨hm_j, hsnd_j, hmono_j, hup_j⟩
        have hfStep : ∀ v, fRun (j + 1) v = upICPFastRecv ℓ j (fRun j v)
            (radioDeliver G (fun u ↦ upICPFastSend L R ℓ j (fRun j u)) v) := fun v ↦ by
          dsimp only [fRun]; rw [detRun_succ, detStep_eq]
        have hmeta_s : ∀ v, (fRun (j + 1) v).sched = sched v ∧
            (fRun (j + 1) v).blockIdx = b ∧ (fRun (j + 1) v).carry = carry v := fun v ↦ by
          rw [hfStep v]
          have hr := hrecv_pres j (fRun j v)
            (radioDeliver G (fun u ↦ upICPFastSend L R ℓ j (fRun j u)) v)
          exact ⟨hr.1.trans (hm_j v).1, hr.2.1.trans (hm_j v).2.1, hr.2.2.1.trans (hm_j v).2.2⟩
        have hmono_s : ∀ v, (fRun j v).upVal.isSome = true → (fRun (j + 1) v).upVal.isSome = true :=
          fun v hv ↦ by
            rw [hfStep v]
            exact (hrecv_pres j (fRun j v) _).2.2.2 hv
        have hsnd_s : UpSound (fRun (j + 1)) := by
          intro v m hvm
          rw [hfStep v] at hvm
          unfold upICPFastRecv at hvm
          cases hlv : (fRun j v).sched.cluster.interiorLvl with
          | none => simp only [hlv] at hvm; exact hsnd_j v m hvm
          | some i =>
            cases hdel : radioDeliver G (fun u ↦ upICPFastSend L R ℓ j (fRun j u)) v with
            | none => simp only [hlv, hdel] at hvm; exact hsnd_j v m hvm
            | some pm =>
              rcases pm with ⟨pid, m'⟩
              simp only [hlv, hdel] at hvm
              split_ifs at hvm with hcond
              · rcases optMax_some_mem hvm with hleft | hright
                · exact hsnd_j v m hleft
                · have hm' : m' = m := Option.some.inj hright
                  subst hm'
                  rcases (radioDeliver_eq_some_iff ..).mp hdel with ⟨_, u, hvu, htxu, _⟩
                  unfold upICPFastSend at htxu
                  cases hlu : (fRun j u).sched.cluster.interiorLvl with
                  | none => simp [hlu] at htxu
                  | some iu =>
                    cases iu with
                    | zero => simp [hlu] at htxu
                    | succ iu' =>
                      cases huv : (fRun j u).upVal with
                      | none => simp [hlu, huv] at htxu
                      | some mu =>
                        simp only [hlu, huv] at htxu
                        split_ifs at htxu with hcu
                        have hmu : mu = m' := congrArg Prod.snd (Option.some.inj htxu)
                        subst hmu
                        rcases hsnd_j u mu huv with ⟨z, iz, hzl, hiz, hzc, hzm⟩
                        have hvi : (info v).interiorLvl = some i := by
                          rwa [(hm_j v).1, hsched.cluster_eq v] at hlv
                        have hui : (info u).interiorLvl = some (iu' + 1) := by
                          rwa [(hm_j u).1, hsched.cluster_eq u] at hlu
                        have hsame := (hpart.interior_adj v u i (iu' + 1) hvu hvi hui).1
                        exact ⟨z, iz, hzl, hiz, hzc.trans hsame.symm, hzm⟩
              · exact hsnd_j v m hvm
        refine ⟨hmeta_s, hsnd_s, fun v hv ↦ hmono_s v (hmono_j v hv),
          fun p ip hpl hip hreach ht ↦ ?_⟩
        by_cases hold : icpUpTime L R ℓ ip (sched p).rk ≤ b * (R * L) + j
        · exact hmono_s p (hup_j p ip hpl hip hreach hold)
        · have htime : icpUpTime L R ℓ ip (sched p).rk = b * (R * L) + j + 1 := by omega
          cases hreach with
          | base hv0 hi0 hc0 =>
            exact hmono_s p (hmono_j p (hbase p ip hpl hip hc0))
          | @step c _ ic hcl hic hpl' hppar hrc =>
            have hic_eq : ic = ip := Option.some.inj (hpl'.symm.trans hpl)
            subst ic
            rcases hsched.parent_spec c ip hcl with ⟨p', hp'c, hp'l, _, hp'par, hfp_spec | hsp_spec⟩
            · have hp_eq : p' = p := hpart.ids_injective (Option.some.inj (hp'par.symm.trans hppar))
              subst p'
              rcases hfp_spec with ⟨hcfc, _, hprk, _, huniq_v⟩
              have hc_time : icpUpTime L R ℓ (ip + 1) (sched c).rk = b * (R * L) + j := by
                rw [icpUpTime_eq, ← hprk]; rw [icpUpTime_eq] at htime; omega
              have hc_some := hup_j c (ip + 1) hcl hic hrc (le_of_eq hc_time)
              rcases Option.isSome_iff_exists.mp hc_some with ⟨mc, hmc⟩
              have htx_c : upICPFastSend L R ℓ j (fRun j c) =
                  some (some (info p).selfId, mc) := by
                unfold upICPFastSend
                rw [(hm_j c).1, (hm_j c).2.1, hsched.cluster_eq c, hcl, hmc, hppar]
                simp [hic, hcfc, hc_time]
              have htx_p : upICPFastSend L R ℓ j (fRun j p) = none := by
                unfold upICPFastSend
                rw [(hm_j p).1, (hm_j p).2.1, hsched.cluster_eq p, hpl]
                cases ip with
                | zero => rfl
                | succ ip' =>
                  cases (fRun j p).upVal with
                  | none => rfl
                  | some mp =>
                    simp [show icpUpTime L R ℓ (ip' + 1) (sched p).rk ≠ b * (R * L) + j by omega]
              have hdel : radioDeliver G (fun u ↦ upICPFastSend L R ℓ j (fRun j u)) p =
                  some (some (info p).selfId, mc) := by
                rw [radioDeliver_eq_some_iff]
                refine ⟨htx_p, c, hp'c, htx_c, fun u hpu htu ↦ ?_⟩
                unfold upICPFastSend at htu
                rw [(hm_j u).1, (hm_j u).2.1, hsched.cluster_eq u] at htu
                cases hlu : (info u).interiorLvl with
                | none => simp [hlu] at htu
                | some iu =>
                  cases iu with
                  | zero => simp [hlu] at htu
                  | succ iu' =>
                    cases huv : (fRun j u).upVal with
                    | none => simp [hlu, huv] at htu
                    | some mu =>
                      simp only [hlu, huv] at htu
                      split_ifs at htu with hcu
                      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcu
                        have hadj_lv := (hpart.interior_adj p u ip (iu' + 1) hpu hpl hlu).2
                        have ⟨hurk, hui⟩ := upTime_inj_near hcu.1.1 hic ⟨by omega, by omega⟩
                          (hcu.2.trans hc_time.symm)
                        exact huniq_v u hpu (hui ▸ hlu) hcu.1.2 hurk
                      · simp at htu
              rw [hfStep p]
              unfold upICPFastRecv
              rw [(hm_j p).1, hsched.cluster_eq p, hpl, hdel]
              simp only [hip, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]
              exact optMax_isSome_right rfl
            · have hp_eq : p' = p := hpart.ids_injective (Option.some.inj (hp'par.symm.trans hppar))
              subst p'
              rcases hsp_spec with ⟨hcfc_f, hrk_lt⟩
              have hgap_ge : icpUpTime L R ℓ (ip + 1) (sched c).rk + (2 * (R * L) + 5) ≤
                  icpUpTime L R ℓ ip (sched p).rk := by
                rw [icpUpTime_eq, icpUpTime_eq, icpGap_eq]
                have hmul : ((sched c).rk + 1) * (2 * (R * L) + 4) ≤
                    (sched p).rk * (2 * (R * L) + 4) := Nat.mul_le_mul_right _ hrk_lt
                rw [Nat.add_mul, one_mul] at hmul; omega
              have hc_prev : icpUpTime L R ℓ (ip + 1) (sched c).rk + (R * L) ≤ b * (R * L) := by
                omega
              have hp0 := hslow p ip hpl hip c hp'c hcl hic hppar hcfc_f hrk_lt hrc hc_prev
              exact hmono_s p (hmono_j p hp0)
    rcases hfast (R * L) le_rfl with ⟨hm_end, hsnd_end, hmono_end, hup_end⟩
    let out : V → UpICPState T B Msg Carry := fun v ↦ upICPMerge ℓ (fRun (R * L) v) (heard v)
    have hmerge_pres : ∀ v, (out v).sched = sched v ∧ (out v).blockIdx = b + 1 ∧
        (out v).carry = carry v ∧
        ((fRun (R * L) v).upVal.isSome = true → (out v).upVal.isSome = true) := fun v ↦ by
      refine ⟨(hm_end v).1, by simp [out, upICPMerge, (hm_end v).2.1], (hm_end v).2.2,
        fun hv ↦ ?_⟩
      dsimp only [out, upICPMerge]
      cases (fRun (R * L) v).sched.cluster.interiorLvl with
      | none => exact hv
      | some i =>
        cases heard v with
        | none => exact hv
        | some cm =>
          rcases cm with ⟨cid, m'⟩
          dsimp only
          split_ifs
          · exact optMax_isSome_left hv
          · exact hv
    refine ⟨fun v ↦ ⟨(hmerge_pres v).1, (hmerge_pres v).2.1, (hmerge_pres v).2.2.1⟩, ?_,
      fun v i hvi hi hc ↦ (hmerge_pres v).2.2.2 (hmono_end v (hbase v i hvi hi hc)), ?_, ?_⟩
    · -- `UpSound out`
      intro v m hvm
      dsimp only [out, upICPMerge] at hvm
      cases hlv : (fRun (R * L) v).sched.cluster.interiorLvl with
      | none => rw [hlv] at hvm; exact hsnd_end v m hvm
      | some i =>
        cases hhv : heard v with
        | none => rw [hlv, hhv] at hvm; exact hsnd_end v m hvm
        | some cm =>
          rcases cm with ⟨cid, m'⟩
          rw [hlv, hhv] at hvm; dsimp only at hvm
          split_ifs at hvm with hc
          · rcases optMax_some_mem hvm with hleft | hright
            · exact hsnd_end v m hleft
            · have hm' : m' = m := Option.some.inj hright
              subst hm'
              rcases hok.sound hhv with ⟨u, hvu, hu_act⟩
              unfold upICPSlowMsg at hu_act
              rw [(hmeta u).1, hsched.cluster_eq u] at hu_act
              cases hlu : (info u).interiorLvl with
              | none => simp [hlu] at hu_act
              | some iu =>
                cases huv : (st u).upVal with
                | none => simp [hlu, huv] at hu_act
                | some mu =>
                  simp only [hlu, huv] at hu_act
                  split_ifs at hu_act with hcu
                  have hmu : mu = m' := congrArg Prod.snd (Option.some.inj hu_act)
                  subst hmu
                  rcases hsnd u mu huv with ⟨z, iz, hzl, hiz, hzc, hzm⟩
                  have hvi : (info v).interiorLvl = some i := by
                    rwa [(hm_end v).1, hsched.cluster_eq v] at hlv
                  have hsame := (hpart.interior_adj v u i iu hvu hvi hlu).1
                  exact ⟨z, iz, hzl, hiz, hzc.trans hsame.symm, hzm⟩
          · exact hsnd_end v m hvm
    · -- Upward completeness up to `(b + 1) * (R * L)`
      intro v i hvi hi hr ht
      rw [Nat.add_mul, one_mul] at ht
      exact (hmerge_pres v).2.2.2 (hup_end v i hvi hi hr ht)
    · -- Slow-child readiness for block `b + 1`
      intro p ip hpl hip c hpc hcl hic _ _ _ hrc hcle
      have hc_le' : icpUpTime L R ℓ (ip + 1) (sched c).rk ≤ b * (R * L) := by
        rw [Nat.add_mul, one_mul] at hcle; omega
      have hc_some := hup c (ip + 1) hcl hic hrc hc_le'
      rcases Option.isSome_iff_exists.mp hc_some with ⟨mc, hmc⟩
      have hc_act : (upICPSlowMsg ℓ (st c)).isSome = true := by
        unfold upICPSlowMsg
        rw [(hmeta c).1, hsched.cluster_eq c, hcl, hmc]
        simp [hic]
      have hhs := hok.complete ⟨c, hpc, hc_act⟩
      rcases Option.isSome_iff_exists.mp hhs with ⟨⟨cid, m'⟩, hhv⟩
      rcases hok.sound hhv with ⟨u, hpu, hu_act⟩
      unfold upICPSlowMsg at hu_act
      rw [(hmeta u).1, hsched.cluster_eq u] at hu_act
      cases hlu : (info u).interiorLvl with
      | none => simp [hlu] at hu_act
      | some iu =>
        cases huv : (st u).upVal with
        | none => simp [hlu, huv] at hu_act
        | some mu =>
          simp only [hlu, huv] at hu_act
          split_ifs at hu_act with hcu
          have hcid_eq : cid = (info u).centerId := congrArg Prod.fst (Option.some.inj hu_act).symm
          have hsame : (info p).centerId = (info u).centerId :=
            (hpart.interior_adj p u ip iu hpu hpl hlu).1
          dsimp only [out, upICPMerge]
          rw [(hm_end p).1, hsched.cluster_eq p, hpl, hhv, hcid_eq, ← hsame]
          simp only [hip, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          exact optMax_isSome_right rfl
  have hinit : UpBlockInv 0 initSt := by
    refine ⟨fun _ ↦ ⟨rfl, rfl, rfl⟩, fun v m hvm ↦ ?_, fun v i hvi hi hc ↦ ?_,
      fun v i hvi hi hreach ht ↦ ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ hle ↦ by omega⟩
    · simp only [initSt, hsched.cluster_eq v] at hvm
      cases hlv : (info v).interiorLvl with
      | none => simp [hlv] at hvm
      | some i =>
        simp only [hlv] at hvm
        split_ifs at hvm with hi
        exact ⟨v, i, hlv, hi, rfl, hvm⟩
    · simp [initSt, hsched.cluster_eq v, hvi, hi, hc]
    · rw [Nat.zero_mul, icpUpTime_eq] at ht
      have hli : ℓ - i = 0 := by omega
      have hi_eq : i = ℓ := by omega
      cases hreach with
      | base _ _ hc0 => simp [initSt, hsched.cluster_eq v, hvi, hi, hc0]
      | step _ hic hpl' _ _ => rw [hvi] at hpl'; cases hpl'; omega
  let kernel := fun y ↦ (upICPBlockProtocol T B L R ℓ Msg Carry).run G y (2 * (R * L))
  have hind : ∀ b,
      ((iterBind kernel b initSt).toOuterMeasure {st | ¬ UpBlockInv b st}).toReal ≤
        (b : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    intro b
    induction b with
    | zero =>
      have h0 : (PMF.pure initSt).toOuterMeasure {st | ¬ UpBlockInv 0 st} = 0 := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_eq_zero_iff.mpr fun y ↦ ?_
        by_cases hy : y = initSt
        · subst hy; simp [Set.indicator_of_notMem, hinit]
        · by_cases hm : y ∈ ({st | ¬ UpBlockInv 0 st} : Set _)
          · simp [Set.indicator_of_mem hm, PMF.pure_apply, hy]
          · simp [Set.indicator_of_notMem hm]
      simp [iterBind_zero, h0]
    | succ b ih =>
      rw [iterBind_succ]
      have hb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        (iterBind kernel b initSt) kernel {st | UpBlockInv b st} {st' | ¬ UpBlockInv (b + 1) st'}
        (by positivity : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ (-(c : ℝ)))
        (fun st _ hst ↦ hstep b st hst)
      have hc : ({st | UpBlockInv b st} : Set _)ᶜ = {st | ¬ UpBlockInv b st} := rfl
      rw [hc] at hb
      have hcast : ((b + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) =
          (b : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) + (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
        push_cast; ring
      linarith
  let mapOut : (V → UpICPState T B Msg Carry) → V → Option Msg × Carry :=
    fun st v ↦ ((st v).upVal, (st v).carry)
  let badOut : Set (V → Option Msg × Carry) :=
    {out | ¬ ((∀ v, (out v).2 = carry v) ∧
      (∀ v m, (out v).1 = some m →
        ∃ u iu, (info u).interiorLvl = some iu ∧ iu ≤ ℓ ∧
          (info u).centerId = (info v).centerId ∧ cand u = some m) ∧
      (∀ w, (info w).interiorLvl = some 0 →
        (∃ u iu, (info u).interiorLvl = some iu ∧ iu ≤ ℓ ∧
          (info u).centerId = (info w).selfId ∧ (cand u).isSome = true) →
        ((out w).1).isSome = true))}
  have hsub : mapOut ⁻¹' badOut ⊆ {st | ¬ UpBlockInv (icpNumBlocks L R ℓ) st} := by
    intro st hnot ⟨hmeta, hsnd, _, hup, _⟩
    apply hnot
    refine ⟨fun v ↦ (hmeta v).2.2, hsnd, fun w hw ⟨u, iu, hul, hiu, huc, hcand⟩ ↦ ?_⟩
    have hreach_w := upReachable_to_center hconn hpart hsched hw iu u hul hiu huc
      (UpReachable.base hul hiu hcand)
    have hlt := icpUpTime_lt_total (L := L) (R := R) (ℓ := ℓ) (i := 0) hRL (hsched.rk_le w)
    exact hup w 0 hw (Nat.zero_le ℓ) hreach_w (le_of_lt hlt)
  let μ := iterBind kernel (icpNumBlocks L R ℓ) initSt
  have hmono : (μ.toOuterMeasure (mapOut ⁻¹' badOut)).toReal ≤
      (μ.toOuterMeasure {st | ¬ UpBlockInv (icpNumBlocks L R ℓ) st}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (MeasureTheory.OuterMeasure.mono μ.toOuterMeasure hsub)
  exact hmono.trans (hind (icpNumBlocks L R ℓ))

/-- Wire-message payload extractor for `upwardICPProtocol`. -/
def upWireMsg {B : ℕ} {Msg : Type*} :
    (Option (Fin B → Bool) × Msg) ⊕ ((Fin B → Bool) × Msg) → Msg
  | Sum.inl p => p.2
  | Sum.inr p => p.2

/-- Local invariant for `upwardICPProtocol`: preserves `sched = sc₀`, `carry = car₀`, keeps all
stored/sent/output messages within `GoodMsg`, and stays completely silent (`send = none`) whenever
`∀ i ≤ ℓ, sc₀.cluster.interiorLvl ≠ some i`. -/
theorem upwardICPProtocol_local_inv {T B L R ℓ : ℕ} {Msg Carry : Type*} [LinearOrder Msg]
    (GoodMsg : Msg → Prop) (sc₀ : ScheduleNodeInfo T B) (m₀ : Option Msg) (car₀ : Carry)
    (hm₀ : ∀ m, m₀ = some m → GoodMsg m) {st}
    (hr : (upwardICPProtocol T B L R ℓ Msg Carry).LocalReachableWhen
      (fun w ↦ GoodMsg (upWireMsg w)) (sc₀, m₀, car₀) st) :
    (∀ r c w, (upwardICPProtocol T B L R ℓ Msg Carry).send r st c = some w →
      GoodMsg (upWireMsg w)) ∧
    ((∀ i ≤ ℓ, sc₀.cluster.interiorLvl ≠ some i) →
      ∀ r c, (upwardICPProtocol T B L R ℓ Msg Carry).send r st c = none) ∧
    (∀ m, ((upwardICPProtocol T B L R ℓ Msg Carry).output st).1 = some m → GoodMsg m) ∧
    ((upwardICPProtocol T B L R ℓ Msg Carry).output st).2 = car₀ := by
  let UGood (u : UpICPState T B Msg Carry) : Prop :=
    u.sched = sc₀ ∧ (∀ m, u.upVal = some m → GoodMsg m) ∧ u.carry = car₀
  let DecGood (ds : DecayState ((Fin B → Bool) × Msg)) : Prop :=
    (∀ p, ds.activeMsg = some p → GoodMsg p.2) ∧
    (∀ p, ds.heard = some p → GoodMsg p.2) ∧
    ((∀ i ≤ ℓ, sc₀.cluster.interiorLvl ≠ some i) → ds.activeMsg = none)
  let BGood (p : UpICPState T B Msg Carry × DecayState ((Fin B → Bool) × Msg)) : Prop :=
    UGood p.1 ∧ DecGood p.2
  let SGood : (UpICPState T B Msg Carry × DecayState ((Fin B → Bool) × Msg)) ⊕
      UpICPState T B Msg Carry → Prop
    | Sum.inl p => BGood p
    | Sum.inr u => UGood u
  have hslow_good : ∀ u, UGood u →
      (∀ p, upICPSlowMsg ℓ u = some p → GoodMsg p.2) ∧
      ((∀ i ≤ ℓ, sc₀.cluster.interiorLvl ≠ some i) → upICPSlowMsg ℓ u = none) := by
    intro u ⟨hsc, hval, _⟩
    unfold upICPSlowMsg; rw [hsc]
    refine ⟨fun p hp ↦ ?_, fun hsil ↦ ?_⟩
    · cases hl : sc₀.cluster.interiorLvl with
      | none => rw [hl] at hp; cases hp
      | some i =>
        cases hv : u.upVal with
        | none => rw [hl, hv] at hp; cases hp
        | some m =>
          rw [hl, hv] at hp; dsimp only at hp
          split_ifs at hp
          have hm : p.2 = m := congrArg Prod.snd (Option.some.inj hp).symm
          exact hm ▸ hval m hv
    · cases hl : sc₀.cluster.interiorLvl with
      | none => rfl
      | some i =>
        cases hv : u.upVal with
        | none => rfl
        | some m =>
          dsimp only
          have hnot : ¬ i ≤ ℓ := fun hle ↦ hsil i hle hl
          simp [hnot]
  have hfast_send_good : ∀ r u, UGood u →
      (∀ p, upICPFastSend L R ℓ r u = some p → GoodMsg p.2) ∧
      ((∀ i ≤ ℓ, sc₀.cluster.interiorLvl ≠ some i) → upICPFastSend L R ℓ r u = none) := by
    intro r u ⟨hsc, hval, _⟩
    unfold upICPFastSend; rw [hsc]
    refine ⟨fun p hp ↦ ?_, fun hsil ↦ ?_⟩
    · cases hl : sc₀.cluster.interiorLvl with
      | none => rw [hl] at hp; cases hp
      | some i =>
        cases i with
        | zero => rw [hl] at hp; cases hp
        | succ i' =>
          cases hv : u.upVal with
          | none => rw [hl, hv] at hp; cases hp
          | some m =>
            rw [hl, hv] at hp; dsimp only at hp
            split_ifs at hp
            have hm : p.2 = m := congrArg Prod.snd (Option.some.inj hp).symm
            exact hm ▸ hval m hv
    · cases hl : sc₀.cluster.interiorLvl with
      | none => rfl
      | some i =>
        cases i with
        | zero => rfl
        | succ i' =>
          cases hv : u.upVal with
          | none => rfl
          | some m =>
            dsimp only
            have hnot : ¬ i' + 1 ≤ ℓ := fun hle ↦ hsil (i' + 1) hle hl
            simp [hnot]
  have hfast_recv_good : ∀ r u h₁, UGood u → (∀ p, h₁ = some p → GoodMsg p.2) →
      UGood (upICPFastRecv ℓ r u h₁) := by
    intro r u h₁ ⟨hsc, hval, hcar⟩ hh₁
    unfold upICPFastRecv
    cases hl : u.sched.cluster.interiorLvl with
    | none => exact ⟨hsc, hval, hcar⟩
    | some i =>
      cases h₁ with
      | none => exact ⟨hsc, hval, hcar⟩
      | some pm =>
        dsimp only; split_ifs
        · refine ⟨hsc, fun m hm ↦ ?_, hcar⟩
          rcases optMax_some_mem hm with h1 | h2
          · exact hval m h1
          · exact (Option.some.inj h2) ▸ hh₁ pm rfl
        · exact ⟨hsc, hval, hcar⟩
  have hmerge_good : ∀ p, BGood p → UGood (upICPMerge ℓ p.1 p.2.heard) := by
    intro ⟨u, ds⟩ ⟨⟨hsc, hval, hcar⟩, _, hds_h, _⟩
    unfold upICPMerge
    refine ⟨hsc, fun m hm ↦ ?_, hcar⟩
    dsimp only at hm
    cases hl : u.sched.cluster.interiorLvl with
    | none => rw [hl] at hm; exact hval m hm
    | some i =>
      cases hh : ds.heard with
      | none => rw [hl, hh] at hm; exact hval m hm
      | some cm =>
        rw [hl, hh] at hm; dsimp only at hm
        split_ifs at hm
        · rcases optMax_some_mem hm with h1 | h2
          · exact hval m h1
          · exact (Option.some.inj h2) ▸ hds_h cm hh
        · exact hval m hm
  have hinit_b : ∀ u, UGood u → BGood (u, (decayProtocol _ L).init (upICPSlowMsg ℓ u)) := by
    intro u hu
    rw [decayProtocol_init]
    exact ⟨hu, (hslow_good u hu).1, (fun _ h ↦ by cases h), (hslow_good u hu).2⟩
  have hbi : ∀ u, UGood u → BGood ((upICPBlockProtocol T B L R ℓ Msg Carry).init u) :=
    fun u hu ↦ by
      rw [upICPBlockProtocol, RadioProtocol.mapOutput_init, prodDetDecay_init]
      exact hinit_b u hu
  have hbo : ∀ p, BGood p → UGood ((upICPBlockProtocol T B L R ℓ Msg Carry).output p) :=
    fun p hp ↦ by
      rw [upICPBlockProtocol, RadioProtocol.mapOutput_output, prodDetDecay_output,
        decayProtocol_output]
      exact hmerge_good p hp
  have hblock_recv : ∀ k p c h, BGood p → (∀ w, h = some w → GoodMsg (upWireMsg w)) →
      BGood ((upICPBlockProtocol T B L R ℓ Msg Carry).recv k p c h) := by
    intro k p c h ⟨hu, hds_a, hds_h, hds_s⟩ hm
    rw [upICPBlockProtocol, RadioProtocol.mapOutput_recv, prodDetDecay_recv]
    split_ifs with hev
    · cases c with
      | inr _ => exact ⟨hu, hds_a, hds_h, hds_s⟩
      | inl _ =>
        dsimp only
        refine ⟨hfast_recv_good (k / 2) p.1 _ hu fun q hq ↦ ?_, hds_a, hds_h, hds_s⟩
        cases h with
        | none => cases hq
        | some w =>
          cases w with
          | inl q' => exact (Option.some.inj hq) ▸ hm (Sum.inl q') rfl
          | inr _ => cases hq
    · cases c with
      | inl _ => exact ⟨hu, hds_a, hds_h, hds_s⟩
      | inr b =>
        dsimp only
        rw [decayProtocol_recv]
        refine ⟨hu, hds_a, fun q hq ↦ ?_, hds_s⟩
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
      (upICPBlockProtocol T B L R ℓ Msg Carry).send k p c = some w →
      GoodMsg (upWireMsg w) := by
    intro k p c w ⟨hu, hds_a, _, _⟩ hw
    rw [upICPBlockProtocol, RadioProtocol.mapOutput_send, prodDetDecay_send] at hw
    split_ifs at hw with hev
    · cases c with
      | inr _ => cases hw
      | inl _ =>
        dsimp only at hw
        cases hf : upICPFastSend L R ℓ (k / 2) p.1 with
        | none => rw [hf] at hw; cases hw
        | some q =>
          rw [hf, Option.map_some] at hw
          rw [← Option.some.inj hw]; exact (hfast_send_good _ p.1 hu).1 q hf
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
      (upICPBlockProtocol T B L R ℓ Msg Carry).send k p c = none := by
    intro k p c ⟨hu, _, _, hds_s⟩ hsil
    rw [upICPBlockProtocol, RadioProtocol.mapOutput_send, prodDetDecay_send]
    split_ifs with hev
    · cases c with
      | inr _ => rfl
      | inl _ => dsimp only; rw [(hfast_send_good _ p.1 hu).2 hsil]; rfl
    · cases c with
      | inl _ => rfl
      | inr b => dsimp only; rw [decayProtocol_send, hds_s hsil]; simp
  have hinv : SGood st := by
    refine RadioProtocol.localReachableWhen_invariant SGood ?_ ?_ hr
    · rw [upwardICPProtocol, RadioProtocol.mapOutput_init, RadioProtocol.comapInput_init,
        radioIterate_init]
      refine ⟨rfl, fun m hm ↦ ?_, rfl⟩
      dsimp only at hm
      cases hl : sc₀.cluster.interiorLvl with
      | none => rw [hl] at hm; cases hm
      | some i =>
        rw [hl] at hm; dsimp only at hm
        split_ifs at hm
        exact hm₀ m hm
    · intro r s c h hs hm
      rw [upwardICPProtocol, RadioProtocol.mapOutput_recv, RadioProtocol.comapInput_recv,
        radioIterate_recv]
      dsimp only [SGood]
      split_ifs
      · cases s with
        | inl p => dsimp only; exact hblock_recv _ _ c h (hbi _ (hbo p hs)) hm
        | inr u => dsimp only; exact hblock_recv _ _ c h (hbi u hs) hm
      · cases s with
        | inl p => dsimp only; exact hblock_recv _ _ c h hs hm
        | inr u => dsimp only; exact hblock_recv _ _ c h (hbi u hs) hm
  refine ⟨fun r c w hw ↦ ?_, fun hsil r c ↦ ?_, fun m hm ↦ ?_, ?_⟩
  · rw [upwardICPProtocol, RadioProtocol.mapOutput_send, RadioProtocol.comapInput_send,
      radioIterate_send] at hw
    split_ifs at hw
    · cases st with
      | inl p => dsimp only at hw; exact hblock_send_sound _ _ c w (hbi _ (hbo p hinv)) hw
      | inr u => dsimp only at hw; exact hblock_send_sound _ _ c w (hbi u hinv) hw
    · cases st with
      | inl p => dsimp only at hw; exact hblock_send_sound _ _ c w hinv hw
      | inr u => dsimp only at hw; exact hblock_send_sound _ _ c w (hbi u hinv) hw
  · rw [upwardICPProtocol, RadioProtocol.mapOutput_send, RadioProtocol.comapInput_send,
      radioIterate_send]
    split_ifs
    · cases st with
      | inl p => dsimp only; exact hblock_send_sil _ _ c (hbi _ (hbo p hinv)) hsil
      | inr u => dsimp only; exact hblock_send_sil _ _ c (hbi u hinv) hsil
    · cases st with
      | inl p => dsimp only; exact hblock_send_sil _ _ c hinv hsil
      | inr u => dsimp only; exact hblock_send_sil _ _ c (hbi u hinv) hsil
  · rw [upwardICPProtocol, RadioProtocol.mapOutput_output, RadioProtocol.comapInput_output,
      radioIterate_output] at hm
    cases st with
    | inl p =>
      dsimp only at hm
      rw [upICPBlockProtocol, RadioProtocol.mapOutput_output, prodDetDecay_output,
        decayProtocol_output] at hm
      exact (hmerge_good p hinv).2.1 m hm
    | inr u => exact hinv.2.1 m hm
  · rw [upwardICPProtocol, RadioProtocol.mapOutput_output, RadioProtocol.comapInput_output,
      radioIterate_output]
    cases st with
    | inl p =>
      dsimp only
      rw [upICPBlockProtocol, RadioProtocol.mapOutput_output, prodDetDecay_output,
        decayProtocol_output]
      exact (hmerge_good p hinv).2.2
    | inr u => exact hinv.2.2

end UpwardICP

section FullICPAndBackground

/-- Total synchronous radio rounds of **Algorithm `alg:ICP`** (`Intra-Cluster Propagation(ℓ)`):
`3 * icpPhaseRounds L R ℓ = O(ℓ + R * L^2) = O(ℓ + log^3 n)`. -/
def icpRounds (L R ℓ : ℕ) : ℕ :=
  (icpPhaseRounds L R ℓ + icpPhaseRounds L R ℓ) + icpPhaseRounds L R ℓ

theorem icpRounds_eq (L R ℓ : ℕ) :
    icpRounds L R ℓ =
      (icpPhaseRounds L R ℓ + icpPhaseRounds L R ℓ) + icpPhaseRounds L R ℓ := by
  rw [icpRounds]

/-- **Algorithm `alg:ICP`** (`Intra-Cluster Propagation(ℓ)`, Appendix A of `arXiv:2303.16832`):
1. Broadcast the highest message known by each cluster center to all nodes in `I(C_w)` within
   distance `ℓ`.
2. All such nodes knowing a strictly higher message participate in an upward broadcast toward the
   cluster center.
3. Broadcast the updated highest message known by each cluster center to all nodes in `I(C_w)`
   within distance `ℓ`.
Input is `(sched, curMsg)` and output is the updated `Option Msg` at each node. -/
noncomputable def icpProtocol (T B L R ℓ : ℕ) (Msg : Type*) [LinearOrder Msg] :=
  let phase1 :=
    (downwardICPProtocol T B L R ℓ Msg (ScheduleNodeInfo T B × Option Msg)).comapInput
      (fun inp : ScheduleNodeInfo T B × Option Msg ↦ (inp.1, inp.2, inp))
  let phase2 :=
    (upwardICPProtocol T B L R ℓ Msg (ScheduleNodeInfo T B × Option Msg)).comapInput
      (fun p : Option Msg × (ScheduleNodeInfo T B × Option Msg) ↦
        let cur' := optMax p.2.2 p.1
        let cand := if optGt cur' p.1 then cur' else none
        (p.2.1, cand, (p.2.1, cur')))
  let phase3 :=
    ((downwardICPProtocol T B L R ℓ Msg (Option Msg)).comapInput
      (fun p : Option Msg × (ScheduleNodeInfo T B × Option Msg) ↦
        let cur'' := optMax p.2.2 p.1
        (p.2.1, cur'', cur''))).mapOutput
      (fun p : Option Msg × Option Msg ↦ optMax p.2 p.1)
  (phase1.seq (icpPhaseRounds L R ℓ) phase2).seq
    (icpPhaseRounds L R ℓ + icpPhaseRounds L R ℓ) phase3

/-- Exact correctness specification `ICPOk` of one call to **Algorithm `alg:ICP`** (`icpProtocol`):
1. **Monotonicity**: no node loses its message (`optLe (curMsg v) (out v)`).
2. **Soundness**: every output message originated at some node (`∃ u, curMsg u = some m`).
3. **Downward dissemination**: every `v ∈ I(C_w)` at depth `≤ ℓ` learns at least `curMsg w`.
4. **Strict cluster advancement**: if any `u ∈ I(C_w)` at depth `≤ ℓ` holds a message strictly
   larger than `curMsg w`, then there exists a genuine message `m'` (`∃ z, curMsg z = some m'`)
   strictly larger than `curMsg w` such that EVERY `v ∈ I(C_w)` at depth `≤ ℓ` learns at least
   `some m'`! -/
structure ICPOk {V Msg : Type*} [LinearOrder Msg] {T B : ℕ}
    (info : V → ClusterNodeInfo T B) (ℓ : ℕ)
    (curMsg out : V → Option Msg) : Prop where
  /-- Every node's message only increases (`curMsg v ≤ out v`). -/
  mono : ∀ v, optLe (curMsg v) (out v)
  /-- Every output message is a genuine input message from some node. -/
  sound : ∀ v m, out v = some m → ∃ u, curMsg u = some m
  /-- Every `ℓ`-interior node in `I(C_w)` learns at least the center's initial message. -/
  downward : ∀ w, (info w).interiorLvl = some 0 →
    ∀ v i, (info v).interiorLvl = some i → i ≤ ℓ →
      (info v).centerId = (info w).selfId → optLe (curMsg w) (out v)
  /-- If any `ℓ`-interior node in `I(C_w)` holds a message strictly higher than `curMsg w`, then
  some genuine message `m' > curMsg w` is learned by ALL `ℓ`-interior nodes in `I(C_w)`. -/
  advance : ∀ w, (info w).interiorLvl = some 0 →
    (∃ u iu, (info u).interiorLvl = some iu ∧ iu ≤ ℓ ∧
      (info u).centerId = (info w).selfId ∧ optGt (curMsg u) (curMsg w) = true) →
    ∃ m', (∃ z, curMsg z = some m') ∧ optGt (some m') (curMsg w) = true ∧
      ∀ v iv, (info v).interiorLvl = some iv → iv ≤ ℓ →
        (info v).centerId = (info w).selfId → optLe (some m') (out v)

/-- **Main Correctness Theorem for Algorithm `alg:ICP`**: running `icpProtocol T B L R ℓ` for
`icpRounds L R ℓ = O(ℓ + R * L^2)` rounds satisfies `ICPOk` with failure probability at most
`3 * icpNumBlocks L R ℓ * n^(-c)`. -/
theorem icpProtocol_correct_whp {V Msg : Type*} [Fintype V] [LinearOrder Msg]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {M : Finset V} {T B L R ℓ c : ℕ}
    (hL : 1 ≤ L) (hRpos : 0 < R) (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R : ℝ))
    {info : V → ClusterNodeInfo T B} (hpart : PartitionGood G M T B info)
    {sched : V → ScheduleNodeInfo T B} (hsched : ScheduleGood G M T B L info sched)
    (curMsg : V → Option Msg) :
    (((icpProtocol T B L R ℓ Msg).run G (fun v ↦ (sched v, curMsg v))
        (icpRounds L R ℓ)).toOuterMeasure
      {out | ¬ ICPOk info ℓ curMsg out}).toReal ≤
      (3 * icpNumBlocks L R ℓ : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
  classical
  let P1 := (downwardICPProtocol T B L R ℓ Msg (ScheduleNodeInfo T B × Option Msg)).comapInput
    (fun inp : ScheduleNodeInfo T B × Option Msg ↦ (inp.1, inp.2, inp))
  let P2 := (upwardICPProtocol T B L R ℓ Msg (ScheduleNodeInfo T B × Option Msg)).comapInput
    (fun p : Option Msg × (ScheduleNodeInfo T B × Option Msg) ↦
      let cur' := optMax p.2.2 p.1
      let cand := if optGt cur' p.1 then cur' else none
      (p.2.1, cand, (p.2.1, cur')))
  let P3 := ((downwardICPProtocol T B L R ℓ Msg (Option Msg)).comapInput
    (fun p : Option Msg × (ScheduleNodeInfo T B × Option Msg) ↦
      let cur'' := optMax p.2.2 p.1
      (p.2.1, cur'', cur''))).mapOutput
    (fun p : Option Msg × Option Msg ↦ optMax p.2 p.1)
  have hseq2 := RadioProtocol.seq_run (P1.seq (icpPhaseRounds L R ℓ) P2)
    (icpPhaseRounds L R ℓ + icpPhaseRounds L R ℓ) P3 G
    (fun v ↦ (sched v, curMsg v)) (icpPhaseRounds L R ℓ)
  have hseq1 := RadioProtocol.seq_run P1 (icpPhaseRounds L R ℓ) P2 G
    (fun v ↦ (sched v, curMsg v)) (icpPhaseRounds L R ℓ)
  let Good1 (s1 : V → Option Msg × (ScheduleNodeInfo T B × Option Msg)) : Prop :=
    (∀ v, (s1 v).2 = (sched v, curMsg v)) ∧
    (∀ v m, (s1 v).1 = some m →
      ∃ w, (info w).interiorLvl = some 0 ∧ (info v).centerId = (info w).selfId ∧
        curMsg w = some m) ∧
    (∀ w, (info w).interiorLvl = some 0 →
      ∀ v i, (info v).interiorLvl = some i → i ≤ ℓ →
        (info v).centerId = (info w).selfId → (s1 v).1 = curMsg w)
  let Good2 (s2 : V → Option Msg × (ScheduleNodeInfo T B × Option Msg)) : Prop :=
    (∀ v, (s2 v).2.1 = sched v ∧ optLe (curMsg v) (s2 v).2.2) ∧
    (∀ v m, (s2 v).2.2 = some m → ∃ u, curMsg u = some m) ∧
    (∀ v m, (s2 v).1 = some m → ∃ u, curMsg u = some m) ∧
    (∀ w, (info w).interiorLvl = some 0 →
      ∀ v i, (info v).interiorLvl = some i → i ≤ ℓ →
        (info v).centerId = (info w).selfId → optLe (curMsg w) (s2 v).2.2) ∧
    (∀ w, (info w).interiorLvl = some 0 →
      ∀ m, (s2 w).1 = some m → optGt (some m) (curMsg w) = true) ∧
    (∀ w, (info w).interiorLvl = some 0 →
      (∃ u iu, (info u).interiorLvl = some iu ∧ iu ≤ ℓ ∧
        (info u).centerId = (info w).selfId ∧ optGt (curMsg u) (curMsg w) = true) →
      ((s2 w).1).isSome = true)
  have hf1 : ((P1.run G (fun v ↦ (sched v, curMsg v)) (icpPhaseRounds L R ℓ)).toOuterMeasure
      {s1 | ¬ Good1 s1}).toReal ≤ (icpNumBlocks L R ℓ : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    rw [show P1.run G (fun v ↦ (sched v, curMsg v)) (icpPhaseRounds L R ℓ) =
        (downwardICPProtocol T B L R ℓ Msg (ScheduleNodeInfo T B × Option Msg)).run G
          (fun v ↦ (sched v, curMsg v, (sched v, curMsg v))) (icpPhaseRounds L R ℓ)
      from RadioProtocol.comapInput_run ..]
    exact downwardICPProtocol_correct_whp hconn hn hL hRpos hcard hR hpart hsched curMsg
      (fun v ↦ (sched v, curMsg v))
  have hf2 : ∀ s1, Good1 s1 →
      ((P2.run G s1 (icpPhaseRounds L R ℓ)).toOuterMeasure {s2 | ¬ Good2 s2}).toReal ≤
        (icpNumBlocks L R ℓ : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    intro s1 ⟨hs1_c, hs1_snd, hs1_dn⟩
    let cur1 : V → Option Msg := fun v ↦ optMax (curMsg v) (s1 v).1
    let cand1 : V → Option Msg := fun v ↦ if optGt (cur1 v) (s1 v).1 then cur1 v else none
    have hin_eq : ((fun p : Option Msg × (ScheduleNodeInfo T B × Option Msg) ↦
        let cur' := optMax p.2.2 p.1
        let cand := if optGt cur' p.1 then cur' else none
        (p.2.1, cand, (p.2.1, cur'))) ∘ s1) =
        fun v ↦ (sched v, cand1 v, (sched v, cur1 v)) := by
      funext v; simp [Function.comp_apply, hs1_c v, cur1, cand1]
    rw [show P2.run G s1 (icpPhaseRounds L R ℓ) = _ from RadioProtocol.comapInput_run .., hin_eq]
    let μ2 := (upwardICPProtocol T B L R ℓ Msg (ScheduleNodeInfo T B × Option Msg)).run G
      (fun v ↦ (sched v, cand1 v, (sched v, cur1 v))) (icpPhaseRounds L R ℓ)
    have hsub2 : {s2 | ¬ Good2 s2} ⊆
        {out | ¬ ((∀ v, (out v).2 = (sched v, cur1 v)) ∧
          (∀ v m, (out v).1 = some m →
            ∃ u iu, (info u).interiorLvl = some iu ∧ iu ≤ ℓ ∧
              (info u).centerId = (info v).centerId ∧ cand1 u = some m) ∧
          (∀ w, (info w).interiorLvl = some 0 →
            (∃ u iu, (info u).interiorLvl = some iu ∧ iu ≤ ℓ ∧
              (info u).centerId = (info w).selfId ∧ (cand1 u).isSome = true) →
            ((out w).1).isSome = true))} := by
      intro s2 hnot ⟨h2c, h2snd, h2up⟩
      apply hnot
      have hcur1_snd : ∀ v m, cur1 v = some m → ∃ u, curMsg u = some m := fun v m hm ↦ by
        rcases optMax_some_mem hm with hl | hr
        · exact ⟨v, hl⟩
        · rcases hs1_snd v m hr with ⟨w, _, _, hwm⟩; exact ⟨w, hwm⟩
      refine ⟨fun v ↦ ⟨congrArg Prod.fst (h2c v), by
          rw [congrArg Prod.snd (h2c v)]; exact optLe_optMax_left _ _⟩,
        fun v m hm ↦ by rw [congrArg Prod.snd (h2c v)] at hm; exact hcur1_snd v m hm,
        fun v m hm ↦ ?_,
        fun w hw v i hvi hi hcid ↦ by
          rw [congrArg Prod.snd (h2c v), ← hs1_dn w hw v i hvi hi hcid]
          exact optLe_optMax_right _ _,
        fun w hw m hm ↦ ?_,
        fun w hw ⟨u, iu, hul, hiu, huc, hgt⟩ ↦ ?_⟩
      · rcases h2snd v m hm with ⟨u, _, _, _, _, hcu⟩
        dsimp only [cand1] at hcu
        split_ifs at hcu
        exact hcur1_snd u m hcu
      · rcases h2snd w m hm with ⟨u, iu, hul, hiu, huc, hcu⟩
        have hwc : (info w).centerId = (info w).selfId :=
          partition_layer_zero_centerId hconn hpart hw
        have hs1u : (s1 u).1 = curMsg w := hs1_dn w hw u iu hul hiu (huc.trans hwc)
        dsimp only [cand1] at hcu
        split_ifs at hcu with hgtu
        rw [hcu, hs1u] at hgtu; exact hgtu
      · refine h2up w hw ⟨u, iu, hul, hiu, huc, ?_⟩
        have hs1u : (s1 u).1 = curMsg w := hs1_dn w hw u iu hul hiu huc
        have hgt1 : optGt (cur1 u) (s1 u).1 = true := by
          rw [hs1u]; exact optGt_of_optLe hgt (optLe_optMax_left _ _)
        dsimp only [cand1]
        rw [ite_eq_left hgt1]
        rcases (optGt_iff ..).mp hgt1 with ⟨m', hm', _⟩
        simp [hm']
    have hmono2 : (μ2.toOuterMeasure {s2 | ¬ Good2 s2}).toReal ≤
        (μ2.toOuterMeasure {out | ¬ _}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ2 _)
        (MeasureTheory.OuterMeasure.mono μ2.toOuterMeasure hsub2)
    exact hmono2.trans (upwardICPProtocol_correct_whp hconn hn hL hRpos hcard hR hpart hsched
      cand1 (fun v ↦ (sched v, cur1 v)))
  have hf3 : ∀ s2, Good2 s2 →
      ((P3.run G s2 (icpPhaseRounds L R ℓ)).toOuterMeasure
        {out | ¬ ICPOk info ℓ curMsg out}).toReal ≤
        (icpNumBlocks L R ℓ : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    intro s2 ⟨h2meta, h2snd2, h2snd1, h2dn, h2gt, h2adv⟩
    let cur2 : V → Option Msg := fun v ↦ optMax (s2 v).2.2 (s2 v).1
    have hin_eq : ((fun p : Option Msg × (ScheduleNodeInfo T B × Option Msg) ↦
        let cur'' := optMax p.2.2 p.1
        (p.2.1, cur'', cur'')) ∘ s2) = fun v ↦ (sched v, cur2 v, cur2 v) := by
      funext v; simp [Function.comp_apply, (h2meta v).1, cur2]
    rw [show P3.run G s2 (icpPhaseRounds L R ℓ) = _ from RadioProtocol.mapOutput_run ..,
      RadioProtocol.comapInput_run, hin_eq, PMF.toOuterMeasure_map_apply]
    let μ3 := (downwardICPProtocol T B L R ℓ Msg (Option Msg)).run G
      (fun v ↦ (sched v, cur2 v, cur2 v)) (icpPhaseRounds L R ℓ)
    let map3 : (V → Option Msg × Option Msg) → V → Option Msg := fun p v ↦ optMax (p v).2 (p v).1
    have hsub3 : map3 ⁻¹' {out | ¬ ICPOk info ℓ curMsg out} ⊆
        {out | ¬ ((∀ v, (out v).2 = cur2 v) ∧
          (∀ v m, (out v).1 = some m →
            ∃ w, (info w).interiorLvl = some 0 ∧ (info v).centerId = (info w).selfId ∧
              cur2 w = some m) ∧
          (∀ w, (info w).interiorLvl = some 0 →
            ∀ v i, (info v).interiorLvl = some i → i ≤ ℓ →
              (info v).centerId = (info w).selfId → (out v).1 = cur2 w))} := by
      intro p hnot ⟨h3c, h3snd, h3dn⟩
      apply hnot
      have hcur2_snd : ∀ v m, cur2 v = some m → ∃ u, curMsg u = some m := fun v m hm ↦ by
        rcases optMax_some_mem hm with hl | hr
        · exact h2snd2 v m hl
        · exact h2snd1 v m hr
      refine
        { mono := fun v ↦ by
            have h1 := (h2meta v).2
            have h2 := optLe_optMax_left (s2 v).2.2 (s2 v).1
            have h3 : optLe (cur2 v) (map3 p v) := by
              rw [← h3c v]; exact optLe_optMax_left _ _
            exact optLe_trans h1 (optLe_trans h2 h3)
          sound := fun v m hm ↦ by
            rcases optMax_some_mem hm with hl | hr
            · rw [h3c v] at hl; exact hcur2_snd v m hl
            · rcases h3snd v m hr with ⟨w, _, _, hwm⟩; exact hcur2_snd w m hwm
          downward := fun w hw v i hvi hi hcid ↦ by
            have h1 := h2dn w hw v i hvi hi hcid
            have h2 := optLe_optMax_left (s2 v).2.2 (s2 v).1
            have h3 : optLe (cur2 v) (map3 p v) := by
              rw [← h3c v]; exact optLe_optMax_left _ _
            exact optLe_trans h1 (optLe_trans h2 h3)
          advance := fun w hw hex ↦ by
            have hsome := h2adv w hw hex
            rcases Option.isSome_iff_exists.mp hsome with ⟨m', hm'⟩
            refine ⟨m', h2snd1 w m' hm', h2gt w hw m' hm', fun v iv hiv hiv_le hvc ↦ ?_⟩
            have h1 : optLe (some m') (cur2 w) := by
              rw [← hm']; exact optLe_optMax_right _ _
            have h2 : optLe (cur2 w) (map3 p v) := by
              rw [← h3dn w hw v iv hiv hiv_le hvc]; exact optLe_optMax_right _ _
            exact optLe_trans h1 h2 }
    have hmono3 : (μ3.toOuterMeasure (map3 ⁻¹' {out | ¬ ICPOk info ℓ curMsg out})).toReal ≤
        (μ3.toOuterMeasure {out | ¬ _}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ3 _)
        (MeasureTheory.OuterMeasure.mono μ3.toOuterMeasure hsub3)
    exact hmono3.trans (downwardICPProtocol_correct_whp hconn hn hL hRpos hcard hR hpart hsched
      cur2 cur2)
  change ((((P1.seq (icpPhaseRounds L R ℓ) P2).seq
      (icpPhaseRounds L R ℓ + icpPhaseRounds L R ℓ) P3).run G (fun v ↦ (sched v, curMsg v))
      ((icpPhaseRounds L R ℓ + icpPhaseRounds L R ℓ) + icpPhaseRounds L R ℓ)).toOuterMeasure
      {out | ¬ ICPOk info ℓ curMsg out}).toReal ≤ _
  rw [hseq2, hseq1]
  have hb2 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    ((P1.run G (fun v ↦ (sched v, curMsg v)) (icpPhaseRounds L R ℓ)).bind
      fun s1 ↦ P2.run G s1 (icpPhaseRounds L R ℓ))
    (fun s2 ↦ P3.run G s2 (icpPhaseRounds L R ℓ))
    {s2 | Good2 s2} {out | ¬ ICPOk info ℓ curMsg out}
    (by positivity : (0 : ℝ) ≤ (icpNumBlocks L R ℓ : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)))
    (fun s2 _ hs2 ↦ hf3 s2 hs2)
  have hb1 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (P1.run G (fun v ↦ (sched v, curMsg v)) (icpPhaseRounds L R ℓ))
    (fun s1 ↦ P2.run G s1 (icpPhaseRounds L R ℓ))
    {s1 | Good1 s1} {s2 | ¬ Good2 s2}
    (by positivity : (0 : ℝ) ≤ (icpNumBlocks L R ℓ : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)))
    (fun s1 _ hs1 ↦ hf2 s1 hs1)
  have hc2 : ({s2 | Good2 s2} : Set _)ᶜ = {s2 | ¬ Good2 s2} := rfl
  have hc1 : ({s1 | Good1 s1} : Set _)ᶜ = {s1 | ¬ Good1 s1} := rfl
  rw [hc2] at hb2; rw [hc1] at hb1
  linarith

/-- **Algorithm `alg:ICP-B`** (`Intra-Cluster Propagation Background Process`, Appendix A of
`arXiv:2303.16832`): for `i = 1, ..., L`, with probability `2^(-i)` (coordinated per cluster or
node), execute one `L`-round `Decay` iteration on the node's highest known message; otherwise
remain silent for `L` steps. Always preserves soundness and monotonicity of messages! -/
noncomputable def icpBackgroundProtocol (L : ℕ) (Msg : Type*) [LinearOrder Msg] :
    RadioProtocol (Option Msg) (Option Msg × Bool) Bool Msg (Option Msg) where
  init m := (m, false)
  coin r st :=
    if r % (L + 1) = 0 then
      let level := ((r / (L + 1)) % L) + 1
      bernoulliReal ((2 : ℝ) ^ (-(level : ℝ)))
    else if st.2 then
      bernoulliReal ((2 : ℝ) ^ (-((r % (L + 1) : ℕ) : ℝ)))
    else
      PMF.pure false
  send r st c :=
    if r % (L + 1) = 0 then none
    else if st.2 && c then st.1 else none
  recv r st c heard :=
    if r % (L + 1) = 0 then (st.1, c)
    else (optMax st.1 heard, st.2)
  output st := st.1

/-- Soundness and monotonicity of **Algorithm `alg:ICP-B`** (`icpBackgroundProtocol`): for EVERY
number of rounds `t` and EVERY configuration in the support of its output, messages only increase
(`optLe (init v) (out v)`) and every delivered message originated at some node (`∃ u, init u =
some m`). -/
theorem icpBackgroundProtocol_sound_mono {V Msg : Type*} [Fintype V] [LinearOrder Msg]
    (G : SimpleGraph V) (L : ℕ) (init : V → Option Msg) (t : ℕ) :
    ∀ out ∈ ((icpBackgroundProtocol L Msg).run G init t).support,
      (∀ v, optLe (init v) (out v)) ∧
      (∀ v m, out v = some m → ∃ u, init u = some m) := by
  have hstate : ∀ k cfg, cfg ∈ ((icpBackgroundProtocol L Msg).runState G init k).support →
      (∀ v, optLe (init v) (cfg v).1) ∧
      (∀ v m, (cfg v).1 = some m → ∃ u, init u = some m) := by
    intro k
    induction k with
    | zero =>
      intro cfg hcfg
      rw [RadioProtocol.runState_zero, PMF.mem_support_pure_iff] at hcfg
      subst hcfg
      exact ⟨fun v ↦ optLe_refl (init v), fun v m hm ↦ ⟨v, hm⟩⟩
    | succ k ih =>
      intro cfg' hcfg'
      rw [RadioProtocol.runState_succ, PMF.mem_support_bind_iff] at hcfg'
      rcases hcfg' with ⟨cfg, hcfg, hstep⟩
      rcases ih cfg hcfg with ⟨hmono, hsnd⟩
      rw [RadioProtocol.step_eq_map_pi, PMF.mem_support_map_iff] at hstep
      rcases hstep with ⟨coins, _, rfl⟩
      refine ⟨fun v ↦ ?_, fun v m hm ↦ ?_⟩
      · simp only [icpBackgroundProtocol]
        split_ifs
        · exact hmono v
        · exact optLe_trans (hmono v) (optLe_optMax_left _ _)
      · simp only [icpBackgroundProtocol] at hm
        split_ifs at hm with hmod
        · exact hsnd v m hm
        · rcases optMax_some_mem hm with hl | hr
          · exact hsnd v m hl
          · rcases (radioDeliver_eq_some_iff ..).mp hr with ⟨_, u, _, htxu, _⟩
            split_ifs at htxu
            exact hsnd u m htxu
  intro out hout
  rw [RadioProtocol.run_eq_map_runState, PMF.mem_support_map_iff] at hout
  rcases hout with ⟨cfg, hcfg, rfl⟩
  exact hstate t cfg hcfg

/-- Wire-message payload extractor for `icpProtocol`. -/
def icpWireMsg {B : ℕ} {Msg : Type*} :
    ((((Fin B → Bool) × Msg ⊕ (Fin B → Bool) × Msg) ⊕
      (Option (Fin B → Bool) × Msg ⊕ (Fin B → Bool) × Msg)) ⊕
     ((Fin B → Bool) × Msg ⊕ (Fin B → Bool) × Msg)) → Msg
  | Sum.inl (Sum.inl w) => downWireMsg w
  | Sum.inl (Sum.inr w) => upWireMsg w
  | Sum.inr w => downWireMsg w

/-- Combined local soundness & silence theorem for `icpProtocol`:
1. If `m₀` and every received wire message satisfy `GoodMsg`, then every sent wire message and
   every output message of `icpProtocol` satisfies `GoodMsg`.
2. If `∀ i ≤ ℓ, sc₀.cluster.interiorLvl ≠ some i`, then `icpProtocol` NEVER transmits
   (`send k st c = none` for every locally reachable state `st` and every coin `c`). -/
theorem icpProtocol_local_sound_silent {T B L R ℓ : ℕ} {Msg : Type*} [LinearOrder Msg]
    (GoodMsg : Msg → Prop) (sc₀ : ScheduleNodeInfo T B) (m₀ : Option Msg)
    (hm₀ : ∀ m, m₀ = some m → GoodMsg m) {st}
    (hr : (icpProtocol T B L R ℓ Msg).LocalReachableWhen
      (fun w ↦ GoodMsg (icpWireMsg w)) (sc₀, m₀) st) :
    (∀ r c w, (icpProtocol T B L R ℓ Msg).send r st c = some w → GoodMsg (icpWireMsg w)) ∧
    ((∀ i ≤ ℓ, sc₀.cluster.interiorLvl ≠ some i) →
      ∀ r c, (icpProtocol T B L R ℓ Msg).send r st c = none) ∧
    (∀ m, (icpProtocol T B L R ℓ Msg).output st = some m → GoodMsg m) := by
  let P1 := downwardICPProtocol T B L R ℓ Msg (ScheduleNodeInfo T B × Option Msg)
  let P2 := upwardICPProtocol T B L R ℓ Msg (ScheduleNodeInfo T B × Option Msg)
  let P3 := downwardICPProtocol T B L R ℓ Msg (Option Msg)
  let T1 := icpPhaseRounds L R ℓ
  let f1 : ScheduleNodeInfo T B × Option Msg →
      ScheduleNodeInfo T B × Option Msg × (ScheduleNodeInfo T B × Option Msg) :=
    fun inp ↦ (inp.1, inp.2, inp)
  let f2 : Option Msg × (ScheduleNodeInfo T B × Option Msg) →
      ScheduleNodeInfo T B × Option Msg × (ScheduleNodeInfo T B × Option Msg) := fun p ↦
    let cur' := optMax p.2.2 p.1
    let cand := if optGt cur' p.1 then cur' else none
    (p.2.1, cand, (p.2.1, cur'))
  let f3 : Option Msg × (ScheduleNodeInfo T B × Option Msg) →
      ScheduleNodeInfo T B × Option Msg × Option Msg := fun p ↦
    let cur'' := optMax p.2.2 p.1
    (p.2.1, cur'', cur'')
  let Inv1 (s1) : Prop :=
    P1.LocalReachableWhen (fun w ↦ GoodMsg (downWireMsg w)) (sc₀, m₀, (sc₀, m₀)) s1
  let Inv2 (s2) : Prop :=
    ∃ m2 c2, (∀ m, m2 = some m → GoodMsg m) ∧ (∀ m, c2 = some m → GoodMsg m) ∧
      P2.LocalReachableWhen (fun w ↦ GoodMsg (upWireMsg w)) (sc₀, m2, (sc₀, c2)) s2
  let Inv3 (s3) : Prop :=
    ∃ m3, (∀ m, m3 = some m → GoodMsg m) ∧
      P3.LocalReachableWhen (fun w ↦ GoodMsg (downWireMsg w)) (sc₀, m3, m3) s3
  let Inv : _ → Prop
    | Sum.inl (Sum.inl s1) => Inv1 s1
    | Sum.inl (Sum.inr s2) => Inv2 s2
    | Sum.inr s3 => Inv3 s3
  have h1_to_2 : ∀ s1, Inv1 s1 → Inv2 (P2.init (f2 (P1.output s1))) := by
    intro s1 hr1
    have hinv1 := downwardICPProtocol_local_inv GoodMsg sc₀ m₀ (sc₀, m₀) hm₀ hr1
    have hcar : (P1.output s1).2 = (sc₀, m₀) := hinv1.2.2.2
    have hcur : ∀ m, optMax (P1.output s1).2.2 (P1.output s1).1 = some m → GoodMsg m := by
      intro m hm
      rcases optMax_some_mem hm with hL | hR
      · rw [hcar] at hL; exact hm₀ m hL
      · exact hinv1.2.2.1 m hR
    have hcand : ∀ m, (if optGt (optMax (P1.output s1).2.2 (P1.output s1).1) (P1.output s1).1
        then optMax (P1.output s1).2.2 (P1.output s1).1 else none) = some m → GoodMsg m := by
      intro m hm; split_ifs at hm; exact hcur m hm
    refine ⟨_, _, hcand, hcur, ?_⟩
    have hf2 : f2 (P1.output s1) = (sc₀,
        (if optGt (optMax (P1.output s1).2.2 (P1.output s1).1) (P1.output s1).1
          then optMax (P1.output s1).2.2 (P1.output s1).1 else none),
        (sc₀, optMax (P1.output s1).2.2 (P1.output s1).1)) := by
      dsimp only [f2]; rw [hcar]
    rw [hf2]
    exact RadioProtocol.LocalReachableWhen.zero
  have h2_to_3 : ∀ s2, Inv2 s2 → Inv3 (P3.init (f3 (P2.output s2))) := by
    intro s2 ⟨m2, c2, hm2, hc2, hr2⟩
    have h2 := upwardICPProtocol_local_inv GoodMsg sc₀ m2 (sc₀, c2) hm2 hr2
    have hcur : ∀ m, optMax (P2.output s2).2.2 (P2.output s2).1 = some m → GoodMsg m := by
      intro m hm
      rcases optMax_some_mem hm with hL | hR
      · rw [h2.2.2.2] at hL; exact hc2 m hL
      · exact h2.2.2.1 m hR
    refine ⟨_, hcur, ?_⟩
    have hf3 : f3 (P2.output s2) = (sc₀, optMax (P2.output s2).2.2 (P2.output s2).1,
        optMax (P2.output s2).2.2 (P2.output s2).1) := by
      dsimp only [f3]; rw [h2.2.2.2]
    rw [hf3]
    exact RadioProtocol.LocalReachableWhen.zero
  have h12_to_3 : ∀ s12, Inv (Sum.inl s12) →
      Inv3 (P3.init (f3 (((P1.comapInput f1).seq T1 (P2.comapInput f2)).output s12))) := by
    intro s12 hs12
    rw [RadioProtocol.seq_output]
    cases s12 with
    | inl s1 =>
      dsimp only
      rw [RadioProtocol.comapInput_output, RadioProtocol.comapInput_init,
        RadioProtocol.comapInput_output]
      exact h2_to_3 _ (h1_to_2 s1 hs12)
    | inr s2 =>
      dsimp only
      rw [RadioProtocol.comapInput_output]
      exact h2_to_3 s2 hs12
  have h2_step : ∀ {r s2 c2 h2}, Inv2 s2 → (∀ m', h2 = some m' → GoodMsg (upWireMsg m')) →
      Inv2 (P2.recv r s2 c2 h2) := by
    rintro r s2 c2 h2 ⟨m2, c2v, hm2, hc2v, hr2⟩ hm2'
    exact ⟨m2, c2v, hm2, hc2v, RadioProtocol.LocalReachableWhen.succ hr2 hm2'⟩
  have h3_step : ∀ {r s3 c3 h3}, Inv3 s3 → (∀ m', h3 = some m' → GoodMsg (downWireMsg m')) →
      Inv3 (P3.recv r s3 c3 h3) := by
    rintro r s3 c3 h3 ⟨m3, hm3, hr3⟩ hm3'
    exact ⟨m3, hm3, RadioProtocol.LocalReachableWhen.succ hr3 hm3'⟩
  have h2_send : ∀ {r s2 c2 w}, Inv2 s2 →
      ((P2.send r s2 c2).map Sum.inr).map Sum.inl = some w → GoodMsg (icpWireMsg w) := by
    rintro r s2 c2 w ⟨m2, c2v, hm2, _, hr2⟩ hw
    cases hs2' : P2.send r s2 c2 with
    | none => rw [hs2'] at hw; cases hw
    | some w2 =>
      rw [hs2', Option.map_some, Option.map_some] at hw
      rw [← Option.some.inj hw]
      exact (upwardICPProtocol_local_inv GoodMsg sc₀ m2 (sc₀, c2v) hm2 hr2).1 r c2 w2 hs2'
  have h3_send : ∀ {r s3 c3 w}, Inv3 s3 →
      (P3.send r s3 c3).map Sum.inr = some w → GoodMsg (icpWireMsg w) := by
    rintro r s3 c3 w ⟨m3, hm3, hr3⟩ hw
    cases hs3' : P3.send r s3 c3 with
    | none => rw [hs3'] at hw; cases hw
    | some w3 =>
      rw [hs3', Option.map_some] at hw
      rw [← Option.some.inj hw]
      exact (downwardICPProtocol_local_inv GoodMsg sc₀ m3 m3 hm3 hr3).1 r c3 w3 hs3'
  have h2_sil : ∀ {r s2 c2}, Inv2 s2 → (∀ i ≤ ℓ, sc₀.cluster.interiorLvl ≠ some i) →
      P2.send r s2 c2 = none := by
    rintro r s2 c2 ⟨m2, c2v, hm2, _, hr2⟩ hsil
    exact (upwardICPProtocol_local_inv GoodMsg sc₀ m2 (sc₀, c2v) hm2 hr2).2.1 hsil r c2
  have h3_sil : ∀ {r s3 c3}, Inv3 s3 → (∀ i ≤ ℓ, sc₀.cluster.interiorLvl ≠ some i) →
      P3.send r s3 c3 = none := by
    rintro r s3 c3 ⟨m3, hm3, hr3⟩ hsil
    exact (downwardICPProtocol_local_inv GoodMsg sc₀ m3 m3 hm3 hr3).2.1 hsil r c3
  have h3_out : ∀ {s3 m}, Inv3 s3 →
      ((P3.comapInput f3).mapOutput fun p : Option Msg × Option Msg ↦ optMax p.2 p.1).output s3 =
        some m → GoodMsg m := by
    rintro s3 m ⟨m3, hm3, hr3⟩ hm
    rw [RadioProtocol.mapOutput_output, RadioProtocol.comapInput_output] at hm
    have h3 := downwardICPProtocol_local_inv GoodMsg sc₀ m3 m3 hm3 hr3
    rcases optMax_some_mem hm with hL | hR
    · rw [h3.2.2.2] at hL; exact hm3 m hL
    · exact h3.2.2.1 m hR
  have hinv_st : Inv st := by
    refine RadioProtocol.localReachableWhen_invariant Inv ?_ ?_ hr
    · rw [icpProtocol, RadioProtocol.seq_init, RadioProtocol.seq_init,
        RadioProtocol.comapInput_init]
      exact RadioProtocol.LocalReachableWhen.zero
    · intro r s c h hs hm
      rw [icpProtocol, RadioProtocol.seq_recv]
      split_ifs with hlt2
      · cases s with
        | inr s3 => exact hs
        | inl s12 =>
          cases c with
          | inr _ => exact hs
          | inl c12 =>
            dsimp only
            rw [RadioProtocol.seq_recv]
            split_ifs with hlt1
            · cases s12 with
              | inr s2 => exact hs
              | inl s1 =>
                cases c12 with
                | inr _ => exact hs
                | inl c1 =>
                  dsimp only
                  rw [RadioProtocol.comapInput_recv]
                  refine RadioProtocol.LocalReachableWhen.succ hs fun m1 hm1 ↦ ?_
                  rcases h with _ | (w12 | _) <;> [cases hm1; rcases w12 with w1 | _; cases hm1]
                  · exact (Option.some.inj hm1) ▸ hm (Sum.inl (Sum.inl w1)) rfl
                  · cases hm1
            · cases s12 with
              | inl s1 =>
                dsimp only
                rw [RadioProtocol.comapInput_init, RadioProtocol.comapInput_output]
                cases c12 with
                | inl _ => exact h1_to_2 s1 hs
                | inr c2 =>
                  dsimp only; rw [RadioProtocol.comapInput_recv]
                  refine h2_step (h1_to_2 s1 hs) fun m' hm' ↦ ?_
                  rcases h with _ | ((_ | w2) | _)
                  · cases hm'
                  · cases hm'
                  · exact (Option.some.inj hm') ▸ hm (Sum.inl (Sum.inr w2)) rfl
                  · cases hm'
              | inr s2 =>
                dsimp only
                cases c12 with
                | inl _ => exact hs
                | inr c2 =>
                  dsimp only; rw [RadioProtocol.comapInput_recv]
                  refine h2_step hs fun m' hm' ↦ ?_
                  rcases h with _ | ((_ | w2) | _)
                  · cases hm'
                  · cases hm'
                  · exact (Option.some.inj hm') ▸ hm (Sum.inl (Sum.inr w2)) rfl
                  · cases hm'
      · cases s with
        | inl s12 =>
          dsimp only
          rw [RadioProtocol.mapOutput_init, RadioProtocol.comapInput_init]
          cases c with
          | inl _ => exact h12_to_3 s12 hs
          | inr c3 =>
            dsimp only; rw [RadioProtocol.mapOutput_recv, RadioProtocol.comapInput_recv]
            refine h3_step (h12_to_3 s12 hs) fun m' hm' ↦ ?_
            rcases h with _ | (_ | w3)
            · cases hm'
            · cases hm'
            · exact (Option.some.inj hm') ▸ hm (Sum.inr w3) rfl
        | inr s3 =>
          dsimp only
          cases c with
          | inl _ => exact hs
          | inr c3 =>
            dsimp only; rw [RadioProtocol.mapOutput_recv, RadioProtocol.comapInput_recv]
            refine h3_step hs fun m' hm' ↦ ?_
            rcases h with _ | (_ | w3)
            · cases hm'
            · cases hm'
            · exact (Option.some.inj hm') ▸ hm (Sum.inr w3) rfl
  refine ⟨fun r c w hw ↦ ?_, fun hsil r c ↦ ?_, fun m hm ↦ ?_⟩
  · rw [icpProtocol, RadioProtocol.seq_send] at hw
    split_ifs at hw with hlt2
    · cases st with
      | inr _ => cases hw
      | inl s12 =>
        cases c with
        | inr _ => cases hw
        | inl c12 =>
          dsimp only at hw; rw [RadioProtocol.seq_send] at hw
          split_ifs at hw with hlt1
          · cases s12 with
            | inr _ => cases hw
            | inl s1 =>
              cases c12 with
              | inr _ => cases hw
              | inl c1 =>
                dsimp only at hw; rw [RadioProtocol.comapInput_send] at hw
                cases hs1 : P1.send r s1 c1 with
                | none => rw [hs1] at hw; cases hw
                | some w1 =>
                  rw [hs1, Option.map_some, Option.map_some] at hw; rw [← Option.some.inj hw]
                  exact (downwardICPProtocol_local_inv GoodMsg sc₀ m₀ (sc₀, m₀) hm₀ hinv_st).1
                    r c1 w1 hs1
          · cases c12 with
            | inl _ => cases hw
            | inr c2 =>
              cases s12 with
              | inl s1 =>
                dsimp only at hw
                rw [RadioProtocol.comapInput_init, RadioProtocol.comapInput_output,
                  RadioProtocol.comapInput_send] at hw
                exact h2_send (h1_to_2 s1 hinv_st) hw
              | inr s2 =>
                dsimp only at hw; rw [RadioProtocol.comapInput_send] at hw
                exact h2_send hinv_st hw
    · cases c with
      | inl _ => cases hw
      | inr c3 =>
        cases st with
        | inl s12 =>
          dsimp only at hw
          rw [RadioProtocol.mapOutput_init, RadioProtocol.comapInput_init,
            RadioProtocol.mapOutput_send, RadioProtocol.comapInput_send] at hw
          exact h3_send (h12_to_3 s12 hinv_st) hw
        | inr s3 =>
          dsimp only at hw; rw [RadioProtocol.mapOutput_send, RadioProtocol.comapInput_send] at hw
          exact h3_send hinv_st hw
  · rw [icpProtocol, RadioProtocol.seq_send]
    split_ifs with hlt2
    · cases st with
      | inr s3 => rfl
      | inl s12 =>
        cases c with
        | inr _ => rfl
        | inl c12 =>
          dsimp only
          rw [RadioProtocol.seq_send]
          split_ifs with hlt1
          · cases s12 with
            | inr s2 => rfl
            | inl s1 =>
              cases c12 with
              | inr _ => rfl
              | inl c1 =>
                dsimp only
                rw [RadioProtocol.comapInput_send,
                  (downwardICPProtocol_local_inv GoodMsg sc₀ m₀ (sc₀, m₀) hm₀ hinv_st).2.1
                    hsil r c1]
                rfl
          · cases c12 with
            | inl _ => rfl
            | inr c2 =>
              cases s12 with
              | inl s1 =>
                dsimp only
                rw [RadioProtocol.comapInput_init, RadioProtocol.comapInput_output,
                  RadioProtocol.comapInput_send, h2_sil (h1_to_2 s1 hinv_st) hsil]; rfl
              | inr s2 =>
                dsimp only; rw [RadioProtocol.comapInput_send, h2_sil hinv_st hsil]; rfl
    · cases c with
      | inl _ => rfl
      | inr c3 =>
        cases st with
        | inl s12 =>
          dsimp only
          rw [RadioProtocol.mapOutput_init, RadioProtocol.comapInput_init,
            RadioProtocol.mapOutput_send, RadioProtocol.comapInput_send,
            h3_sil (h12_to_3 s12 hinv_st) hsil]; rfl
        | inr s3 =>
          dsimp only
          rw [RadioProtocol.mapOutput_send, RadioProtocol.comapInput_send,
            h3_sil hinv_st hsil]; rfl
  · rw [icpProtocol, RadioProtocol.seq_output] at hm
    cases st with
    | inl s12 =>
      dsimp only at hm
      rw [RadioProtocol.mapOutput_init, RadioProtocol.comapInput_init] at hm
      exact h3_out (h12_to_3 s12 hinv_st) hm
    | inr s3 =>
      dsimp only at hm
      exact h3_out hinv_st hm

end FullICPAndBackground

end Papers.arxiv_2303_16832
