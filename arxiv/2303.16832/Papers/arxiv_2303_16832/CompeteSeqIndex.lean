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

public import Papers.arxiv_2303_16832.CompeteCombinators
public import Papers.arxiv_2303_16832.CompeteParams

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Indexed Protocol Combinator & Partition-Schedule Unit for `Compete(S)`

This module provides:
1. `radioSeqIndex` and `radioSeqIndex_run`: sequential execution of `K` dependent-type radio
   protocols with exact `pmfPi` product-distribution semantics (without requiring `Finite O`).
2. `partAndSchedProtocol`: combined distributed `Partition(β, M)` + `buildScheduleProtocol` +
   truncation widening cast to `ScheduleNodeInfo TMax B`, together with its round-count and w.h.p.
   error bounds under `LargeDiamRegime`.
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Set
open scoped ENNReal

section RadioSeqIndexCombinator

/-- State record for `radioSeqIndex`: runs `K` dependent-type protocols `P i` sequentially on
static input `x` and stores each phase's output in `tbl : Fin K → O`. -/
structure SeqIndexState (I O : Type*) {K : ℕ} (S : Fin K → Type*) where
  /-- Static local input passed to every phase `P i`. -/
  inp : I
  /-- Collected output table populated as phases complete. -/
  tbl : Fin K → O
  /-- Local round counter within the currently active phase. -/
  step : ℕ
  /-- Currently active phase index and sub-protocol state (`none` after all `K` phases finish). -/
  sub : Option (Σ i : Fin K, S i)

/-- Prefix sum of durations `∑_{j < k} T j` for `radioSeqIndex`. -/
def seqIndexPrefix {K : ℕ} (T : Fin K → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin K, if i.1 < k then T i else 0

theorem seqIndexPrefix_zero {K : ℕ} (T : Fin K → ℕ) : seqIndexPrefix T 0 = 0 := by
  simp [seqIndexPrefix]

theorem seqIndexPrefix_succ {K : ℕ} (T : Fin K → ℕ) {k : ℕ} (hk : k < K) :
    seqIndexPrefix T (k + 1) = seqIndexPrefix T k + T ⟨k, hk⟩ := by
  classical
  unfold seqIndexPrefix
  have hpt : ∀ i : Fin K, (if i.1 < k + 1 then T i else 0) =
      (if i.1 < k then T i else 0) + (if i = ⟨k, hk⟩ then T i else 0) := fun i ↦ by
    by_cases hlt : i.1 < k
    · have h1 : i.1 < k + 1 := by omega
      have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      simp [hlt, h1, hne]
    · by_cases heq : i = ⟨k, hk⟩
      · subst heq; simp
      · have hne : i.1 ≠ k := fun h ↦ heq (Fin.ext h)
        have h1 : ¬ i.1 < k + 1 := by omega
        simp [hlt, h1, heq]
  simp_rw [hpt, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem seqIndexPrefix_self {K : ℕ} (T : Fin K → ℕ) :
    seqIndexPrefix T K = ∑ i : Fin K, T i := by
  unfold seqIndexPrefix
  refine Finset.sum_congr rfl fun i _ ↦ by simp [i.2]

/-- Sequentially execute `K` protocols `P : (i : Fin K) → RadioProtocol I (S i) (R i) (M i) O`
with potentially varying state/coin/message types and durations `T : Fin K → ℕ` on static input
`x`, collecting all `K` outputs into `Fin K → O` in `∑ i, T i` rounds. -/
noncomputable def radioSeqIndex {I O : Type*} {K : ℕ} {S R M : Fin K → Type*}
    (P : (i : Fin K) → RadioProtocol I (S i) (R i) (M i) O) (T : Fin K → ℕ) (dflt : O) :
    RadioProtocol I (SeqIndexState I O S) (Option (Σ i : Fin K, R i)) (Σ i : Fin K, M i)
      (Fin K → O) where
  init x :=
    { inp := x
      tbl := fun _ ↦ dflt
      step := 0
      sub := if h : 0 < K then some ⟨⟨0, h⟩, (P ⟨0, h⟩).init x⟩ else none }
  coin _ st :=
    match st.sub with
    | some ⟨i, s⟩ => ((P i).coin st.step s).map fun c ↦ some ⟨i, c⟩
    | none => PMF.pure none
  send _ st c :=
    match st.sub, c with
    | some ⟨i, s⟩, some ⟨i', c'⟩ =>
      if h : i' = i then
        ((P i).send st.step s (h ▸ c')).map fun m ↦ ⟨i, m⟩
      else none
    | _, _ => none
  recv _ st c h :=
    match st.sub, c with
    | some ⟨i, s⟩, some ⟨i', c'⟩ =>
      if heq : i' = i then
        let hi : Option (M i) :=
          match h with
          | some ⟨j, m⟩ => if hj : j = i then some (hj ▸ m) else none
          | none => none
        let s' := (P i).recv st.step s (heq ▸ c') hi
        if st.step + 1 = T i then
          let tbl' := fun j ↦ if j = i then (P i).output s' else st.tbl j
          let sub' :=
            if hnext : i.1 + 1 < K then
              some ⟨⟨i.1 + 1, hnext⟩, (P ⟨i.1 + 1, hnext⟩).init st.inp⟩
            else none
          { inp := st.inp, tbl := tbl', step := 0, sub := sub' }
        else
          { st with step := st.step + 1, sub := some ⟨i, s'⟩ }
      else st
    | _, _ => st
  output st := st.tbl

/-- Exact `pmfPi` characterization of `radioSeqIndex`: running `K` dependent-type protocols
`P i` sequentially for `∑ i, T i` rounds yields independent outputs distributed as `pmfPi`
(for arbitrary output type `O`, without requiring `Finite O`). -/
theorem radioSeqIndex_run {V I O : Type*} {K : ℕ} {S R M : Fin K → Type*}
    [Fintype V] [∀ i, Finite (R i)]
    (P : (i : Fin K) → RadioProtocol I (S i) (R i) (M i) O) (T : Fin K → ℕ)
    (hT : ∀ i, 0 < T i) (dflt : O) (G : SimpleGraph V) (x : V → I) :
    (radioSeqIndex P T dflt).run G x (∑ i : Fin K, T i) =
      (pmfPi fun i : Fin K ↦ (P i).run G x (T i)).map (fun tbl v i ↦ tbl i v) := by
  classical
  let Q := radioSeqIndex P T dflt
  have hdecode : ∀ (i₀ : Fin K) (tx : V → Option (M i₀)) (v : V),
      (match radioDeliver G (fun w ↦ (tx w).map fun m ↦ (⟨i₀, m⟩ : Σ i : Fin K, M i)) v with
       | some ⟨j, m⟩ => if hj : j = i₀ then some (hj ▸ m) else none
       | none => none) = radioDeliver G tx v := by
    intro i₀ tx v
    rw [radioDeliver_map]
    cases radioDeliver G tx v <;> simp
  have hphase : ∀ (k : ℕ) (hk : k < K) (r₀ : ℕ) (tbl : V → Fin K → O),
      Q.runStateFrom G r₀
        (fun v ↦ { inp := x v, tbl := tbl v, step := 0,
                   sub := some ⟨⟨k, hk⟩, (P ⟨k, hk⟩).init (x v)⟩ })
        (T ⟨k, hk⟩) =
      ((P ⟨k, hk⟩).run G x (T ⟨k, hk⟩)).map (fun out v ↦
        { inp := x v
          tbl := fun j ↦ if j = ⟨k, hk⟩ then out v else tbl v j
          step := 0
          sub := if hnext : k + 1 < K then
            some ⟨⟨k + 1, hnext⟩, (P ⟨k + 1, hnext⟩).init (x v)⟩ else none }) := by
    intro k hk r₀ tbl
    let i₀ : Fin K := ⟨k, hk⟩
    have hpre : ∀ m < T i₀,
        Q.runStateFrom G r₀
          (fun v ↦ { inp := x v, tbl := tbl v, step := 0,
                     sub := some ⟨i₀, (P i₀).init (x v)⟩ }) m =
        ((P i₀).runState G x m).map (fun sub v ↦
          { inp := x v, tbl := tbl v, step := m, sub := some ⟨i₀, sub v⟩ }) := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [RadioProtocol.runStateFrom_zero, RadioProtocol.runState_zero, PMF.pure_map]
      | succ m ih =>
        intro hm
        have ihm := ih (by omega)
        rw [RadioProtocol.runStateFrom_succ, RadioProtocol.runState_succ, ihm, PMF.bind_map,
          PMF.map_bind]
        congr 1; funext sub
        dsimp only [Function.comp_apply]
        rw [RadioProtocol.step_eq_map_pi, RadioProtocol.step_eq_map_pi]
        have hcoin : (Cslib.Probability.PMF.pi fun v ↦
              Q.coin (r₀ + m) { inp := x v, tbl := tbl v, step := m, sub := some ⟨i₀, sub v⟩ }) =
            (Cslib.Probability.PMF.pi fun v ↦ (P i₀).coin m (sub v)).map
              (fun coins v ↦ some (⟨i₀, coins v⟩ : Σ i : Fin K, R i)) := by
          rw [← pmfPi_eq_pi, ← pmfPi_eq_pi]
          exact pmfPi_map (fun v ↦ (P i₀).coin m (sub v))
            (fun _ c ↦ some (⟨i₀, c⟩ : Σ i : Fin K, R i))
        rw [hcoin, PMF.map_comp, PMF.map_comp]
        congr 1; funext coins; funext v
        have hne : m + 1 ≠ T i₀ := by omega
        dsimp only [Function.comp_apply, Q, radioSeqIndex]
        simp only [↓reduceDIte, hne, ↓reduceIte]
        rw [hdecode i₀ (fun w ↦ (P i₀).send m (sub w) (coins w)) v]
    have hTi : 0 < T i₀ := hT i₀
    have hTm : (T i₀ - 1) + 1 = T i₀ := by omega
    have hstepQ := RadioProtocol.runStateFrom_succ Q G r₀
      (fun v ↦ { inp := x v, tbl := tbl v, step := 0, sub := some ⟨i₀, (P i₀).init (x v)⟩ })
      (T i₀ - 1)
    rw [hTm] at hstepQ
    have hstepP := RadioProtocol.runState_succ (P i₀) G x (T i₀ - 1)
    rw [hTm] at hstepP
    rw [hstepQ, hpre (T i₀ - 1) (by omega), PMF.bind_map, RadioProtocol.run_eq_map_runState,
      hstepP, PMF.map_comp, PMF.map_bind]
    congr 1; funext sub
    dsimp only [Function.comp_apply]
    rw [RadioProtocol.step_eq_map_pi, RadioProtocol.step_eq_map_pi]
    have hcoin : (Cslib.Probability.PMF.pi fun v ↦
          Q.coin (r₀ + (T i₀ - 1))
            { inp := x v, tbl := tbl v, step := T i₀ - 1, sub := some ⟨i₀, sub v⟩ }) =
        (Cslib.Probability.PMF.pi fun v ↦ (P i₀).coin (T i₀ - 1) (sub v)).map
          (fun coins v ↦ some (⟨i₀, coins v⟩ : Σ i : Fin K, R i)) := by
      rw [← pmfPi_eq_pi, ← pmfPi_eq_pi]
      exact pmfPi_map (fun v ↦ (P i₀).coin (T i₀ - 1) (sub v))
        (fun _ c ↦ some (⟨i₀, c⟩ : Σ i : Fin K, R i))
    rw [hcoin, PMF.map_comp, PMF.map_comp]
    congr 1; funext coins; funext v
    dsimp only [Function.comp_apply, Q, radioSeqIndex]
    simp only [↓reduceDIte, hTm, ↓reduceIte]
    rw [hdecode i₀ (fun w ↦ (P i₀).send (T i₀ - 1) (sub w) (coins w)) v]
  have hind : ∀ k, (hk : k ≤ K) →
      Q.runState G x (seqIndexPrefix T k) =
        (pmfPi fun j : Fin k ↦ (P ⟨j.1, by omega⟩).run G x (T ⟨j.1, by omega⟩)).map
          (fun tbl v ↦
            { inp := x v
              tbl := fun i : Fin K ↦ if hi : i.1 < k then tbl ⟨i.1, hi⟩ v else dflt
              step := 0
              sub := if hk' : k < K then
                some ⟨⟨k, hk'⟩, (P ⟨k, hk'⟩).init (x v)⟩ else none }) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [seqIndexPrefix_zero, RadioProtocol.runState_zero]
      have hpi0 : (pmfPi fun j : Fin 0 ↦ (P ⟨j.1, by omega⟩).run G x (T ⟨j.1, by omega⟩)) =
          PMF.pure Fin.elim0 := by
        ext f
        have hf : f = Fin.elim0 := funext fun j ↦ Fin.elim0 j
        subst hf; simp [pmfPi_apply]
      rw [hpi0, PMF.pure_map]; rfl
    | succ k ih =>
      intro hk
      have hkl : k < K := by omega
      have ihk := ih (by omega)
      rw [seqIndexPrefix_succ T hkl, RadioProtocol.runState_add, ihk, PMF.bind_map]
      have hbind_eq :
          (pmfPi fun j : Fin k ↦ (P ⟨j.1, by omega⟩).run G x (T ⟨j.1, by omega⟩)).bind
            (fun tbl ↦ Q.runStateFrom G (seqIndexPrefix T k)
              (fun v ↦
                { inp := x v
                  tbl := fun i : Fin K ↦ if hi : i.1 < k then tbl ⟨i.1, hi⟩ v else dflt
                  step := 0
                  sub := if hk' : k < K then
                    some ⟨⟨k, hk'⟩, (P ⟨k, hk'⟩).init (x v)⟩ else none })
              (T ⟨k, hkl⟩)) =
          (pmfPi fun j : Fin k ↦ (P ⟨j.1, by omega⟩).run G x (T ⟨j.1, by omega⟩)).bind
            (fun tbl ↦ ((P ⟨k, hkl⟩).run G x (T ⟨k, hkl⟩)).map fun out v ↦
              { inp := x v
                tbl := fun i : Fin K ↦ if hi : i.1 < k + 1 then
                  (if hlt : i.1 < k then tbl ⟨i.1, hlt⟩ v else out v) else dflt
                step := 0
                sub := if hnext : k + 1 < K then
                  some ⟨⟨k + 1, hnext⟩, (P ⟨k + 1, hnext⟩).init (x v)⟩ else none }) := by
        congr 1; funext tbl
        simp only [hkl, ↓reduceDIte]
        rw [hphase k hkl (seqIndexPrefix T k) _]
        congr 1; funext out; funext v
        congr 1
        funext i
        by_cases hik : i = ⟨k, hkl⟩
        · subst hik; simp
        · have hne : i.1 ≠ k := fun h ↦ hik (Fin.ext h)
          by_cases hlt : i.1 < k
          · have h1 : i.1 < k + 1 := by omega
            simp [hik, hlt, h1]
          · have h1 : ¬ i.1 < k + 1 := by omega
            simp [hik, hlt, h1]
      change (pmfPi fun j : Fin k ↦ (P ⟨j.1, by omega⟩).run G x (T ⟨j.1, by omega⟩)).bind
          (fun tbl ↦ Q.runStateFrom G (seqIndexPrefix T k)
            (fun v ↦
              { inp := x v
                tbl := fun i : Fin K ↦ if hi : i.1 < k then tbl ⟨i.1, hi⟩ v else dflt
                step := 0
                sub := if hk' : k < K then
                  some ⟨⟨k, hk'⟩, (P ⟨k, hk'⟩).init (x v)⟩ else none })
            (T ⟨k, hkl⟩)) = _
      rw [hbind_eq]
      let snoc (tbl : Fin k → V → O) (out : V → O) : Fin (k + 1) → V → O :=
        fun j ↦ if hj : j.1 < k then tbl ⟨j.1, hj⟩ else out
      have hpi_succ :
          (pmfPi fun j : Fin (k + 1) ↦ (P ⟨j.1, by omega⟩).run G x (T ⟨j.1, by omega⟩)) =
          (pmfPi fun j : Fin k ↦ (P ⟨j.1, by omega⟩).run G x (T ⟨j.1, by omega⟩)).bind
            (fun tbl ↦ ((P ⟨k, hkl⟩).run G x (T ⟨k, hkl⟩)).map (snoc tbl)) := by
        ext f
        rw [pmfPi_apply, PMF.bind_apply]
        have hterm : ∀ tbl : Fin k → V → O,
            (pmfPi fun j : Fin k ↦ (P ⟨j.1, by omega⟩).run G x (T ⟨j.1, by omega⟩)) tbl *
              (((P ⟨k, hkl⟩).run G x (T ⟨k, hkl⟩)).map (snoc tbl)) f =
            if tbl = (fun j : Fin k ↦ f j.castSucc) then
              (∏ j : Fin k, (P ⟨j.1, by omega⟩).run G x (T ⟨j.1, by omega⟩) (f j.castSucc)) *
                (P ⟨k, hkl⟩).run G x (T ⟨k, hkl⟩) (f (Fin.last k))
            else 0 := by
          intro tbl
          by_cases htbl : tbl = fun j : Fin k ↦ f j.castSucc
          · subst htbl
            simp only [↓reduceIte, pmfPi_apply]
            congr 1
            rw [PMF.map_apply, tsum_eq_single (f (Fin.last k))]
            · have heq : f = snoc (fun j : Fin k ↦ f j.castSucc) (f (Fin.last k)) := by
                funext j
                by_cases hj : j.1 < k
                · simp [snoc, hj]
                · have hlast : j = Fin.last k :=
                    Fin.ext (by simp only [Fin.val_last]; have := j.2; omega)
                  subst hlast; simp [snoc]
              rw [ite_eq_left heq]
            · intro out hout
              have hne : f ≠ snoc (fun j : Fin k ↦ f j.castSucc) out := fun h ↦ by
                have h1 := congrFun h (Fin.last k)
                simp [snoc] at h1
                exact hout h1.symm
              simp [hne]
          · simp only [htbl, ↓reduceIte]
            have h0 : (((P ⟨k, hkl⟩).run G x (T ⟨k, hkl⟩)).map (snoc tbl)) f = 0 := by
              rw [PMF.map_apply]
              refine tsum_eq_zero_iff.mpr fun out ↦ ?_
              have hne : f ≠ snoc tbl out := fun h ↦ by
                apply htbl
                funext j
                have h1 := congrFun h j.castSucc
                simp [snoc, j.2] at h1
                exact h1.symm
              simp [hne]
            rw [h0, mul_zero]
        simp_rw [hterm, tsum_ite_eq]
        exact Fin.prod_univ_castSucc (fun j : Fin (k + 1) ↦
          (P ⟨j.1, by omega⟩).run G x (T ⟨j.1, by omega⟩) (f j))
      rw [hpi_succ, PMF.map_bind]
      congr 1; funext tbl
      rw [PMF.map_comp]
      congr 1; funext out; funext v
      congr 1
      funext i
      dsimp only [Function.comp_apply, snoc]
      by_cases hi : i.1 < k + 1
      · by_cases hlt : i.1 < k
        · simp only [hi, hlt, ↓reduceDIte]
        · simp only [hi, hlt, ↓reduceDIte]
      · simp only [hi, ↓reduceDIte]
  rw [← seqIndexPrefix_self T, RadioProtocol.run_eq_map_runState, hind K le_rfl, PMF.map_comp]
  congr 1; funext tbl; funext v; funext i
  simp [radioSeqIndex]

end RadioSeqIndexCombinator

section PartAndSchedUnit

/-- Default placeholder `ScheduleNodeInfo` used to initialize unpopulated table slots in
`radioRepeatCollect` and `radioSeqIndex`. -/
def dfltScheduleNodeInfo (TMax B : ℕ) : ScheduleNodeInfo TMax B where
  cluster :=
    { inM := false
      shift := ⟨0, Nat.zero_lt_succ TMax⟩
      selfId := fun _ ↦ false
      centerId := fun _ ↦ false
      dist := 0
      isBoundary := true
      interiorLvl := none }
  rk := 0
  locked := false
  parentId := none
  isFastChild := false
  isFastParent := false

/-- Total rounds for one combined `Partition(β, M)` + `buildScheduleProtocol` execution. -/
def partAndSchedRounds (T B L R K_peel : ℕ) : ℕ :=
  partitionWithInteriorRounds T B L R + buildScheduleRounds T B L R K_peel

theorem partAndSchedRounds_pos (T B L R K_peel : ℕ) :
    0 < partAndSchedRounds T B L R K_peel := by
  rw [partAndSchedRounds, partitionWithInteriorRounds_eq]
  omega

/-- Combined distributed clustering + gathering-tree schedule builder, widened to common
truncation bound `TMax` (`hT : T ≤ TMax`). -/
noncomputable def partAndSchedProtocol (β : ℝ) (T TMax B L R K_peel : ℕ)
    (hB : 0 < B) (hT : T ≤ TMax) :=
  ((partitionWithInteriorProtocol β T B L R).seq (partitionWithInteriorRounds T B L R)
    (buildScheduleProtocol T B L R K_peel hB)).mapOutput (castScheduleNodeInfo hT)

theorem partAndSchedProtocol_run {V : Type*} [Fintype V]
    (G : SimpleGraph V) (inM : V → Bool) (β : ℝ) (T TMax B L R K_peel : ℕ)
    (hB : 0 < B) (hT : T ≤ TMax) :
    (partAndSchedProtocol β T TMax B L R K_peel hB hT).run G inM
      (partAndSchedRounds T B L R K_peel) =
    ((partitionWithInteriorProtocol β T B L R).run G inM
        (partitionWithInteriorRounds T B L R)).bind
      (fun info ↦
        ((buildScheduleProtocol T B L R K_peel hB).run G info
          (buildScheduleRounds T B L R K_peel)).map
          (fun sched v ↦ castScheduleNodeInfo hT (sched v))) := by
  rw [partAndSchedProtocol, partAndSchedRounds, RadioProtocol.mapOutput_run,
    RadioProtocol.seq_run, PMF.map_bind]

/-- Under `LargeDiamRegime`, one `partAndSchedProtocol` call takes at most
`D ^ 0.04 * (T + 1)` radio rounds. -/
theorem partAndSchedRounds_le {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound) (T : ℕ) :
    let p := mkCompeteParams n D α c sBound
    (partAndSchedRounds T p.B p.L p.R p.K_peel : ℝ) ≤
      (D : ℝ) ^ (0.04 : ℝ) * ((T + 1 : ℕ) : ℝ) := by
  intro p
  have hu16 : (uBase n c : ℝ) ^ 16 ≤ (D : ℝ) ^ (0.04 : ℝ) := by
    simpa [show (16 : ℝ) / 400 = (0.04 : ℝ) by norm_num] using uBase_pow_le_rpow h 16
  have hu6000 : (6000 : ℝ) ≤ (uBase n c : ℝ) := by exact_mod_cast uBase_ge_6000 n c
  have hpL_eq : p.L = Nat.clog 2 n + 2 := mkCompeteParams_L n D α c sBound
  have hpcIn_eq : p.cIn = c + 12 := mkCompeteParams_cIn n D α c sBound
  have hpR_eq : p.R = 16 * (c + 12 + 2) * (Nat.clog 2 n + 2) := mkCompeteParams_R n D α c sBound
  have hpB_eq : p.B = 3 * (c + 12 + 2) * (Nat.clog 2 n + 2) := mkCompeteParams_B n D α c sBound
  have hpK_eq : p.K_peel = 32 * (c + 12 + 2) * (Nat.clog 2 n + 2) :=
    mkCompeteParams_K_peel n D α c sBound
  have hL_u : 200 * ((p.cIn : ℝ) + 3) * (p.L : ℝ) = (uBase n c : ℝ) := by
    rw [hpcIn_eq, hpL_eq, uBase_eq]; push_cast; ring
  have hpL : (2 : ℝ) ≤ (p.L : ℝ) := by rw [hpL_eq]; exact_mod_cast Nat.le_add_left 2 (Nat.clog 2 n)
  have hpcIn : (12 : ℝ) ≤ (p.cIn : ℝ) := by rw [hpcIn_eq]; exact_mod_cast (by omega : 12 ≤ c + 12)
  have hL_le : (p.L : ℝ) + 1 ≤ (uBase n c : ℝ) := by nlinarith only [hL_u, hpL, hpcIn]
  have hR_le : (p.R : ℝ) ≤ (uBase n c : ℝ) := by
    have hpR : (p.R : ℝ) = 16 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) := by
      rw [hpR_eq, hpcIn_eq, hpL_eq]; push_cast; ring
    nlinarith only [hpR, hL_u, hpL, hpcIn]
  have hB_le : (p.B : ℝ) ≤ (uBase n c : ℝ) := by
    have hpB : (p.B : ℝ) = 3 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) := by
      rw [hpB_eq, hpcIn_eq, hpL_eq]; push_cast; ring
    nlinarith only [hpB, hL_u, hpL, hpcIn]
  have hK_le : (p.K_peel : ℝ) ≤ (uBase n c : ℝ) := by
    have hpK : (p.K_peel : ℝ) = 32 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) := by
      rw [hpK_eq, hpcIn_eq, hpL_eq]; push_cast; ring
    nlinarith only [hpK, hL_u, hpL, hpcIn]
  have hRL_le : (p.R : ℝ) * (p.L : ℝ) ≤ (uBase n c : ℝ) ^ 2 := by
    have hL0 : (0 : ℝ) ≤ (p.L : ℝ) := Nat.cast_nonneg _
    have hR0 : (0 : ℝ) ≤ (p.R : ℝ) := Nat.cast_nonneg _
    nlinarith only [hR_le, hL_le, hL0, hR0]
  have hpeel : (peelEpochRounds p.B p.L p.R : ℝ) ≤ (uBase n c : ℝ) ^ 4 := by
    have hdef : (peelEpochRounds p.B p.L p.R : ℝ) =
        (6 * (p.B : ℝ) + 1) * ((p.R : ℝ) * (p.L : ℝ)) + 1 := by
      rw [peelEpochRounds_eq]; push_cast; ring
    rw [hdef]
    have h6B : 6 * (p.B : ℝ) + 1 ≤ 7 * (uBase n c : ℝ) := by linarith only [hB_le, hu6000]
    have hRL0 : 0 ≤ (p.R : ℝ) * (p.L : ℝ) := by positivity
    have hprod : (6 * (p.B : ℝ) + 1) * ((p.R : ℝ) * (p.L : ℝ)) ≤ 7 * (uBase n c : ℝ) ^ 3 := by
      calc (6 * (p.B : ℝ) + 1) * ((p.R : ℝ) * (p.L : ℝ))
          ≤ (7 * (uBase n c : ℝ)) * (uBase n c : ℝ) ^ 2 :=
            mul_le_mul h6B hRL_le hRL0 (by positivity)
        _ = 7 * (uBase n c : ℝ) ^ 3 := by ring
    have hu3 : 8 * (uBase n c : ℝ) ^ 3 ≤ (uBase n c : ℝ) ^ 4 := by
      have : (uBase n c : ℝ) ^ 4 = (uBase n c : ℝ) * (uBase n c : ℝ) ^ 3 := by ring
      nlinarith only [this, hu6000, show (0 : ℝ) ≤ (uBase n c : ℝ) ^ 3 by positivity]
    have h1 : (1 : ℝ) ≤ (uBase n c : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (uBase n c : ℝ) := by linarith only [hu6000]
      exact one_le_pow₀ this
    linarith only [hprod, hu3, h1]
  have hslr : (schedLayerRankRounds p.B p.L p.R p.K_peel : ℝ) ≤ (uBase n c : ℝ) ^ 7 := by
    have hdef : (schedLayerRankRounds p.B p.L p.R p.K_peel : ℝ) =
        2 * ((p.R : ℝ) * (p.L : ℝ)) +
          ((p.L : ℝ) + 1) * (p.K_peel : ℝ) * (peelEpochRounds p.B p.L p.R : ℝ) + 1 := by
      rw [schedLayerRankRounds_eq]; push_cast; ring
    rw [hdef]
    have hprod1 : ((p.L : ℝ) + 1) * (p.K_peel : ℝ) ≤ (uBase n c : ℝ) ^ 2 := by
      have hK0 : 0 ≤ (p.K_peel : ℝ) := Nat.cast_nonneg _
      have hL10 : 0 ≤ (p.L : ℝ) + 1 := by positivity
      calc ((p.L : ℝ) + 1) * (p.K_peel : ℝ) ≤ (uBase n c : ℝ) * (uBase n c : ℝ) :=
            mul_le_mul hL_le hK_le hK0 (by positivity)
        _ = (uBase n c : ℝ) ^ 2 := by ring
    have hprod2 : ((p.L : ℝ) + 1) * (p.K_peel : ℝ) * (peelEpochRounds p.B p.L p.R : ℝ) ≤
        (uBase n c : ℝ) ^ 6 := by
      calc ((p.L : ℝ) + 1) * (p.K_peel : ℝ) * (peelEpochRounds p.B p.L p.R : ℝ)
          ≤ (uBase n c : ℝ) ^ 2 * (uBase n c : ℝ) ^ 4 :=
            mul_le_mul hprod1 hpeel (Nat.cast_nonneg _) (by positivity)
        _ = (uBase n c : ℝ) ^ 6 := by ring
    have hu1 : (1 : ℝ) ≤ (uBase n c : ℝ) := by linarith only [hu6000]
    have hu26 : (uBase n c : ℝ) ^ 2 ≤ (uBase n c : ℝ) ^ 6 := pow_le_pow_right₀ hu1 (by omega)
    have h16 : (1 : ℝ) ≤ (uBase n c : ℝ) ^ 6 := one_le_pow₀ hu1
    have hu67 : 4 * (uBase n c : ℝ) ^ 6 ≤ (uBase n c : ℝ) ^ 7 := by
      have : (uBase n c : ℝ) ^ 7 = (uBase n c : ℝ) * (uBase n c : ℝ) ^ 6 := by ring
      nlinarith only [this, hu6000, show (0 : ℝ) ≤ (uBase n c : ℝ) ^ 6 by positivity]
    linarith only [hRL_le, hprod2, hu26, h16, hu67]
  have hbuild : (buildScheduleRounds T p.B p.L p.R p.K_peel : ℝ) ≤
      (uBase n c : ℝ) ^ 8 * ((T + 1 : ℕ) : ℝ) := by
    have hdef : (buildScheduleRounds T p.B p.L p.R p.K_peel : ℝ) =
        ((p.L : ℝ) + 1) * (schedLayerRankRounds p.B p.L p.R p.K_peel : ℝ) *
          ((T + 1 : ℕ) : ℝ) := by
      rw [buildScheduleRounds_eq]; push_cast; ring
    rw [hdef]
    have hprod : ((p.L : ℝ) + 1) * (schedLayerRankRounds p.B p.L p.R p.K_peel : ℝ) ≤
        (uBase n c : ℝ) ^ 8 := by
      calc ((p.L : ℝ) + 1) * (schedLayerRankRounds p.B p.L p.R p.K_peel : ℝ)
          ≤ (uBase n c : ℝ) * (uBase n c : ℝ) ^ 7 :=
            mul_le_mul hL_le hslr (Nat.cast_nonneg _) (by positivity)
        _ = (uBase n c : ℝ) ^ 8 := by ring
    exact mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _)
  have hpart : (partitionWithInteriorRounds T p.B p.L p.R : ℝ) ≤
      (uBase n c : ℝ) ^ 8 * ((T + 1 : ℕ) : ℝ) := by
    have hdef : (partitionWithInteriorRounds T p.B p.L p.R : ℝ) =
        1 + (2 * ((T + 1 : ℕ) : ℝ) + 2 * (p.B : ℝ) + 1) * ((p.R : ℝ) * (p.L : ℝ)) := by
      rw [partitionWithInteriorRounds_eq]; push_cast; ring
    rw [hdef]
    have hT1 : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos T
    have hfac : 2 * ((T + 1 : ℕ) : ℝ) + 2 * (p.B : ℝ) + 1 ≤
        (3 * (uBase n c : ℝ)) * ((T + 1 : ℕ) : ℝ) := by
      have hB1 : 2 * (p.B : ℝ) + 1 ≤ 2 * (uBase n c : ℝ) + 1 := by linarith only [hB_le]
      nlinarith only [hB1, hT1, hu6000]
    have hRL0 : 0 ≤ (p.R : ℝ) * (p.L : ℝ) := by positivity
    have hprod : (2 * ((T + 1 : ℕ) : ℝ) + 2 * (p.B : ℝ) + 1) * ((p.R : ℝ) * (p.L : ℝ)) ≤
        3 * (uBase n c : ℝ) ^ 3 * ((T + 1 : ℕ) : ℝ) := by
      calc (2 * ((T + 1 : ℕ) : ℝ) + 2 * (p.B : ℝ) + 1) * ((p.R : ℝ) * (p.L : ℝ))
          ≤ ((3 * (uBase n c : ℝ)) * ((T + 1 : ℕ) : ℝ)) * (uBase n c : ℝ) ^ 2 :=
            mul_le_mul hfac hRL_le hRL0 (by positivity)
        _ = 3 * (uBase n c : ℝ) ^ 3 * ((T + 1 : ℕ) : ℝ) := by ring
    have hu1 : (1 : ℝ) ≤ (uBase n c : ℝ) := by linarith only [hu6000]
    have h13 : (1 : ℝ) ≤ (uBase n c : ℝ) ^ 3 * ((T + 1 : ℕ) : ℝ) := by
      have h1u : (1 : ℝ) ≤ (uBase n c : ℝ) ^ 3 := one_le_pow₀ hu1
      nlinarith only [h1u, hT1]
    have hu38 : 4 * (uBase n c : ℝ) ^ 3 ≤ (uBase n c : ℝ) ^ 8 := by
      have h37 : (uBase n c : ℝ) ^ 3 ≤ (uBase n c : ℝ) ^ 7 := pow_le_pow_right₀ hu1 (by omega)
      have h78 : 4 * (uBase n c : ℝ) ^ 7 ≤ (uBase n c : ℝ) ^ 8 := by
        have : (uBase n c : ℝ) ^ 8 = (uBase n c : ℝ) * (uBase n c : ℝ) ^ 7 := by ring
        nlinarith only [this, hu6000, show (0 : ℝ) ≤ (uBase n c : ℝ) ^ 7 by positivity]
      linarith only [h37, h78]
    have hT0 : (0 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hprod, h13, hu38, hT0]
  have htot : (partAndSchedRounds T p.B p.L p.R p.K_peel : ℝ) ≤
      2 * (uBase n c : ℝ) ^ 8 * ((T + 1 : ℕ) : ℝ) := by
    unfold partAndSchedRounds; rw [Nat.cast_add]; linarith only [hpart, hbuild]
  have hu1 : (1 : ℝ) ≤ (uBase n c : ℝ) := by linarith only [hu6000]
  have hu816 : 2 * (uBase n c : ℝ) ^ 8 ≤ (uBase n c : ℝ) ^ 16 := by
    have h815 : (uBase n c : ℝ) ^ 8 ≤ (uBase n c : ℝ) ^ 15 := pow_le_pow_right₀ hu1 (by omega)
    have h1516 : 2 * (uBase n c : ℝ) ^ 15 ≤ (uBase n c : ℝ) ^ 16 := by
      have : (uBase n c : ℝ) ^ 16 = (uBase n c : ℝ) * (uBase n c : ℝ) ^ 15 := by ring
      nlinarith only [this, hu6000, show (0 : ℝ) ≤ (uBase n c : ℝ) ^ 15 by positivity]
    linarith only [h815, h1516]
  have hT0 : (0 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  exact htot.trans (mul_le_mul_of_nonneg_right (hu816.trans hu16) hT0)

/-- Under `LargeDiamRegime`, `partitionWithInteriorProtocol` fails `PartitionGood` with
probability at most `n ^ (-(c + 9))` for every truncation depth `T ≤ p.TCoarse`. -/
theorem partAndSched_partition_err_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {M : Finset V} (hM : Maximal G.IsIndepSet (M : Set V))
    (inM : V → Bool) (hinM : ∀ v, inM v = true ↔ v ∈ M)
    {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound)
    (hcardV : Fintype.card V =
      n) (β : ℝ) {T : ℕ} (hT : T ≤ (mkCompeteParams n D α c sBound).TCoarse) :
    let p := mkCompeteParams n D α c sBound
    (((partitionWithInteriorProtocol β T p.B p.L p.R).run G inM
      (partitionWithInteriorRounds T p.B p.L p.R)).toOuterMeasure
      {out | ¬ PartitionGood G M T p.B out}).toReal ≤
      (n : ℝ) ^ (-((c : ℝ) + 9)) := by
  intro p
  have hn := h.hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hD1024 := largeDiam_D_ge_1024 h
  have hD_le_n : (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.hD_le
  have hpL_eq : p.L = Nat.clog 2 n + 2 := mkCompeteParams_L n D α c sBound
  have hpcIn_eq : p.cIn = c + 12 := mkCompeteParams_cIn n D α c sBound
  have hpR_eq : p.R = 16 * (c + 12 + 2) * (Nat.clog 2 n + 2) := mkCompeteParams_R n D α c sBound
  have hpB_eq : p.B = 3 * (c + 12 + 2) * (Nat.clog 2 n + 2) := mkCompeteParams_B n D α c sBound
  have hL_ge2 : 2 ≤ p.L := by rw [hpL_eq]; exact Nat.le_add_left 2 (Nat.clog 2 n)
  have hR_pos : 0 < p.R := by rw [hpR_eq]; positivity
  have hcard_pow : Fintype.card V ≤ 2 ^ p.L := by
    rw [hcardV, hpL_eq]
    exact (Nat.le_pow_clog (by norm_num : 1 < 2) n).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ 2))
  have hR_cond : 16 * ((p.cIn : ℝ) + 1) * Real.log (Fintype.card V) ≤ (p.R : ℝ) := by
    rw [hcardV]
    have hlog := real_log_le_L n hn
    have hRdef : (p.R : ℝ) = 16 * ((p.cIn : ℝ) + 2) * ((Nat.clog 2 n + 2 : ℕ) : ℝ) := by
      rw [hpR_eq, hpcIn_eq]; push_cast; ring
    rw [hRdef]
    have h1 : 0 ≤ 16 * ((p.cIn : ℝ) + 1) := by positivity
    have h2 : (0 : ℝ) ≤ ((Nat.clog 2 n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hlog, h1, h2]
  have hwhp := partitionWithInteriorProtocol_correct_whp hconn (by omega) hM inM hinM
    β p.cIn T p.B p.L p.R (by omega) hR_pos hcard_pow hR_cond
  rw [hcardV] at hwhp
  -- Term 1: `n ^ 2 * 2 ^ (-B) ≤ (1 / 2) * n ^ (-(c + 9))`
  have hterm1 : (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(p.B : ℝ)) ≤
    (1 / 2 : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 9)) := by
    have h2L : (n : ℝ) ≤ (2 : ℝ) ^ p.L := by exact_mod_cast hcardV ▸ hcard_pow
    have hB_eq : p.B = (3 * (p.cIn + 2)) * p.L := by rw [hpB_eq, hpcIn_eq, hpL_eq]
    have hpow_le : (n : ℝ) ^ (3 * (p.cIn + 2)) ≤ (2 : ℝ) ^ p.B := by
      rw [hB_eq, show (3 * (p.cIn + 2)) * p.L = p.L * (3 * (p.cIn + 2)) by ring,
        pow_mul (2 : ℝ) p.L (3 * (p.cIn + 2))]
      exact pow_le_pow_left₀ (by positivity) h2L _
    have hinv : (2 : ℝ) ^ (-(p.B : ℝ)) ≤ (n : ℝ) ^ (-((3 * (p.cIn + 2) : ℕ) : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast,
        Real.rpow_neg (le_of_lt hn_pos), Real.rpow_natCast]
      exact inv_anti₀ (by positivity) hpow_le
    have hn2 : (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hprod : (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(p.B : ℝ)) ≤
        (n : ℝ) ^ ((2 : ℝ) + -((3 * (p.cIn + 2) : ℕ) : ℝ)) := by
      calc (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(p.B : ℝ))
          ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-((3 * (p.cIn + 2) : ℕ) : ℝ)) := by
            rw [hn2]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (n : ℝ) ^ ((2 : ℝ) + -((3 * (p.cIn + 2) : ℕ) : ℝ)) := (Real.rpow_add hn_pos _ _).symm
    have hexp_le : (n : ℝ) ^ ((2 : ℝ) + -((3 * (p.cIn + 2) : ℕ) : ℝ)) ≤
        (n : ℝ) ^ (-((c : ℝ) + 10)) := by
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      have hcIn : (p.cIn : ℝ) = (c : ℝ) + 12 := by rw [hpcIn_eq]; push_cast; ring
      push_cast; linarith only [hcIn]
    have hhalf : (n : ℝ) ^ (-((c : ℝ) + 10)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 9)) := by
      have hsplit : (n : ℝ) ^ (-((c : ℝ) + 10)) =
          (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-((c : ℝ) + 9)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [hsplit]
      have hinv2 : (n : ℝ) ^ (-(1 : ℝ)) ≤ 1 / 2 := by
        rw [Real.rpow_neg_one, one_div]
        exact inv_anti₀ (by norm_num) (by exact_mod_cast hn)
      exact mul_le_mul_of_nonneg_right hinv2 (by positivity)
    exact hprod.trans (hexp_le.trans hhalf)
  -- Term 2: `(2 * T + 2 * B + 3) * n ^ (-cIn) ≤ (1 / 2) * n ^ (-(c + 9))`
  have hterm2 : ((2 * T + 2 * p.B + 3 : ℕ) : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ)) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 9)) := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
    have hTC : (p.TCoarse : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) := (largeDiam_TCoarse_le (α := α) h).1
    have hTR : (T : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) := (by exact_mod_cast hT : (T : ℝ) ≤ _).trans hTC
    have hu4 : (uBase n c : ℝ) ^ 4 ≤ (D : ℝ) ^ (0.01 : ℝ) := by
      simpa [show (4 : ℝ) / 400 = (0.01 : ℝ) by norm_num] using uBase_pow_le_rpow h 4
    have hu6000 : (6000 : ℝ) ≤ (uBase n c : ℝ) := by exact_mod_cast uBase_ge_6000 n c
    have hL_u : 200 * ((p.cIn : ℝ) + 3) * (p.L : ℝ) = (uBase n c : ℝ) := by
      rw [hpcIn_eq, hpL_eq, uBase_eq]; push_cast; ring
    have hB_le : (p.B : ℝ) ≤ (uBase n c : ℝ) := by
      have hpB : (p.B : ℝ) = 3 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) := by
        rw [hpB_eq, hpcIn_eq, hpL_eq]; push_cast; ring
      have hpL : (2 : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast hL_ge2
      have hc0 : (0 : ℝ) ≤ (p.cIn : ℝ) := Nat.cast_nonneg _
      nlinarith only [hpB, hL_u, hpL, hc0]
    have hB_D : (p.B : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) := by
      have hu14 : (uBase n c : ℝ) ≤ (uBase n c : ℝ) ^ 4 :=
        le_self_pow₀ (by linarith only [hu6000]) (by omega)
      have h01 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      exact (hB_le.trans hu14).trans (hu4.trans h01)
    have hD505 : 5 * (D : ℝ) ^ (0.505 : ℝ) ≤ (D : ℝ) := by
      have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
      have hmul : (D : ℝ) ^ (0.505 : ℝ) * (D : ℝ) ^ (0.495 : ℝ) = (D : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      have h5 : (5 : ℝ) ≤ (D : ℝ) ^ (0.495 : ℝ) := by
        have h1 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.495 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        have h10 : (10 : ℝ) ≤ (uBase n c : ℝ) ^ 4 := by
          have : (uBase n c : ℝ) ≤ (uBase n c : ℝ) ^ 4 :=
            le_self_pow₀ (by linarith only [hu6000]) (by omega)
          linarith only [hu6000, this]
        linarith only [h10, hu4, h1]
      nlinarith only [hmul, h5, Real.rpow_pos_of_pos hDpos (0.505 : ℝ)]
    have h3_le : (3 : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) := by
      have h1 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      have hu14 : (uBase n c : ℝ) ≤ (uBase n c : ℝ) ^ 4 :=
        le_self_pow₀ (by linarith only [hu6000]) (by omega)
      linarith only [hu6000, hu14, hu4, h1]
    have hlin : ((2 * T + 2 * p.B + 3 : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast; linarith only [hTR, hB_D, h3_le, hD505, hD_le_n]
    have hprod : ((2 * T + 2 * p.B + 3 : ℕ) : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ)) ≤
        (n : ℝ) ^ (-((c : ℝ) + 11)) := by
      calc ((2 * T + 2 * p.B + 3 : ℕ) : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ))
          ≤ (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ)) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hlin (by positivity)
        _ = (n : ℝ) ^ ((1 : ℝ) + -(p.cIn : ℝ)) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ (-((c : ℝ) + 11)) := by
            congr 1; rw [hpcIn_eq]; push_cast; ring
    have hhalf : (n : ℝ) ^ (-((c : ℝ) + 11)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 9)) := by
      have hsplit : (n : ℝ) ^ (-((c : ℝ) + 11)) =
          (n : ℝ) ^ (-(2 : ℝ)) * (n : ℝ) ^ (-((c : ℝ) + 9)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [hsplit]
      have hinv2 : (n : ℝ) ^ (-(2 : ℝ)) ≤ 1 / 2 := by
        have h1 : (n : ℝ) ^ (-(2 : ℝ)) ≤ (n : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        have h2 : (n : ℝ) ^ (-(1 : ℝ)) ≤ 1 / 2 := by
          rw [Real.rpow_neg_one, one_div]
          exact inv_anti₀ (by norm_num) (by exact_mod_cast hn)
        exact h1.trans h2
      exact mul_le_mul_of_nonneg_right hinv2 (by positivity)
    exact hprod.trans hhalf
  linarith only [hwhp, hterm1, hterm2]

/-- Under `LargeDiamRegime`, `buildScheduleProtocol` fails `ScheduleGood` with probability at most
`n ^ (-(c + 8))` for every `T ≤ p.TCoarse` and `PartitionGood` input `info`. -/
theorem partAndSched_schedule_err_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : Finset V} {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound)
    (hcardV : Fintype.card V = n) {T : ℕ}
    (hT : T ≤ (mkCompeteParams n D α c sBound).TCoarse)
    (hB : 0 < (mkCompeteParams n D α c sBound).B)
    {info : V → ClusterNodeInfo T (mkCompeteParams n D α c sBound).B}
    (hpart : PartitionGood G M T (mkCompeteParams n D α c sBound).B info) :
    let p := mkCompeteParams n D α c sBound
    (((buildScheduleProtocol T p.B p.L p.R p.K_peel hB).run G info
      (buildScheduleRounds T p.B p.L p.R p.K_peel)).toOuterMeasure
      {sched | ¬ ScheduleGood G M T p.B p.L info sched}).toReal ≤
      (n : ℝ) ^ (-((c : ℝ) + 8)) := by
  intro p
  have hn := h.hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hD1024 := largeDiam_D_ge_1024 h
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hD_le_n : (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.hD_le
  have hpL_eq : p.L = Nat.clog 2 n + 2 := mkCompeteParams_L n D α c sBound
  have hpcIn_eq : p.cIn = c + 12 := mkCompeteParams_cIn n D α c sBound
  have hpR_eq : p.R = 16 * (c + 12 + 2) * (Nat.clog 2 n + 2) := mkCompeteParams_R n D α c sBound
  have hpB_eq : p.B = 3 * (c + 12 + 2) * (Nat.clog 2 n + 2) := mkCompeteParams_B n D α c sBound
  have hpK_eq : p.K_peel = 32 * (c + 12 + 2) * (Nat.clog 2 n + 2) :=
    mkCompeteParams_K_peel n D α c sBound
  have hL_ge2 : 2 ≤ p.L := by rw [hpL_eq]; exact Nat.le_add_left 2 (Nat.clog 2 n)
  have hR_pos : 0 < p.R := by rw [hpR_eq]; positivity
  have hK_pos : 0 < p.K_peel := by rw [hpK_eq]; positivity
  have hcard_pow : Fintype.card V ≤ 2 ^ p.L := by
    rw [hcardV, hpL_eq]
    exact (Nat.le_pow_clog (by norm_num : 1 < 2) n).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ 2))
  have hR_cond : 16 * ((p.cIn : ℝ) + 1) * Real.log (Fintype.card V) ≤ (p.R : ℝ) := by
    rw [hcardV]
    have hlog := real_log_le_L n hn
    have hRdef : (p.R : ℝ) = 16 * ((p.cIn : ℝ) + 2) * ((Nat.clog 2 n + 2 : ℕ) : ℝ) := by
      rw [hpR_eq, hpcIn_eq]; push_cast; ring
    rw [hRdef]
    have h1 : 0 ≤ 16 * ((p.cIn : ℝ) + 1) := by positivity
    have h2 : (0 : ℝ) ≤ ((Nat.clog 2 n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hlog, h1, h2]
  have hwhp := buildScheduleProtocol_correct_whp (by omega) hB (by omega) hR_pos hK_pos
    hcard_pow hR_cond hpart
  rw [hcardV] at hwhp
  have hu4 : (uBase n c : ℝ) ^ 4 ≤ (D : ℝ) ^ (0.01 : ℝ) := by
    simpa [show (4 : ℝ) / 400 = (0.01 : ℝ) by norm_num] using uBase_pow_le_rpow h 4
  have hu6000 : (6000 : ℝ) ≤ (uBase n c : ℝ) := by exact_mod_cast uBase_ge_6000 n c
  have hu1 : (1 : ℝ) ≤ (uBase n c : ℝ) := by linarith only [hu6000]
  have hL_u : 200 * ((p.cIn : ℝ) + 3) * (p.L : ℝ) = (uBase n c : ℝ) := by
    rw [hpcIn_eq, hpL_eq, uBase_eq]; push_cast; ring
  have hpL : (2 : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast hL_ge2
  have hpcIn : (12 : ℝ) ≤ (p.cIn : ℝ) := by rw [hpcIn_eq]; exact_mod_cast (by omega : 12 ≤ c + 12)
  have hL1_le : (p.L : ℝ) + 1 ≤ (uBase n c : ℝ) := by nlinarith only [hL_u, hpL, hpcIn]
  have hB_le : (p.B : ℝ) ≤ (uBase n c : ℝ) := by
    have hpB : (p.B : ℝ) = 3 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) := by
      rw [hpB_eq, hpcIn_eq, hpL_eq]; push_cast; ring
    nlinarith only [hpB, hL_u, hpL, hpcIn]
  have hK_le : (p.K_peel : ℝ) ≤ (uBase n c : ℝ) := by
    have hpK : (p.K_peel : ℝ) = 32 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) := by
      rw [hpK_eq, hpcIn_eq, hpL_eq]; push_cast; ring
    nlinarith only [hpK, hL_u, hpL, hpcIn]
  -- Bound `(31 / 32) ^ K_peel * n ≤ n ^ (-(cIn + 1))`
  have hpeel_dec : (31 / 32 : ℝ) ^ p.K_peel * (n : ℝ) ≤ (n : ℝ) ^ (-((p.cIn : ℝ) + 1)) := by
    have hbase : (31 / 32 : ℝ) ≤ Real.exp (-(1 / 32 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 32 : ℝ)); linarith
    have hpow : (31 / 32 : ℝ) ^ p.K_peel ≤ Real.exp (-((p.K_peel : ℝ) / 32)) := by
      calc (31 / 32 : ℝ) ^ p.K_peel
          ≤ (Real.exp (-(1 / 32 : ℝ))) ^ p.K_peel := pow_le_pow_left₀ (by norm_num) hbase _
        _ = Real.exp (-((p.K_peel : ℝ) / 32)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hKdiv : -((p.K_peel : ℝ) / 32) = -((p.cIn : ℝ) + 2) * ((Nat.clog 2 n + 2 : ℕ) : ℝ) := by
      rw [hpK_eq, hpcIn_eq]; push_cast; ring
    have hexp : Real.exp (-((p.K_peel : ℝ) / 32)) ≤ (n : ℝ) ^ (-((p.cIn : ℝ) + 2)) := by
      rw [hKdiv]
      exact exp_neg_mul_L_le_rpow hn (k := (p.cIn : ℝ) + 2) (by positivity)
    calc (31 / 32 : ℝ) ^ p.K_peel * (n : ℝ)
        ≤ (n : ℝ) ^ (-((p.cIn : ℝ) + 2)) * (n : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right (hpow.trans hexp) (by positivity)
      _ = (n : ℝ) ^ (-((p.cIn : ℝ) + 2) + 1) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ (-((p.cIn : ℝ) + 1)) := by congr 1; ring
  -- Bound the δ-multiplier `(K_peel + n * K_peel + n * K_peel ^ 2) * (6 * B + 1) ≤ n * D ^ 0.01`
  have hmult : ((p.K_peel : ℝ) + (n : ℝ) * (p.K_peel : ℝ) + (n : ℝ) * (p.K_peel : ℝ) ^ 2) *
      ((6 * p.B + 1 : ℕ) : ℝ) ≤ (n : ℝ) * (D : ℝ) ^ (0.01 : ℝ) := by
    have h1 : (p.K_peel : ℝ) + (n : ℝ) * (p.K_peel : ℝ) + (n : ℝ) * (p.K_peel : ℝ) ^ 2 ≤
        3 * (n : ℝ) * (uBase n c : ℝ) ^ 2 := by
      have hK1 : (1 : ℝ) ≤ (p.K_peel : ℝ) := by exact_mod_cast hK_pos
      have hKsq : (p.K_peel : ℝ) ^ 2 ≤ (uBase n c : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le 2
      have hK_u2 : (p.K_peel : ℝ) ≤ (uBase n c : ℝ) ^ 2 := by nlinarith only [hK1, hKsq]
      nlinarith only [hn1, hK_u2, hKsq, show (0 : ℝ) ≤ (uBase n c : ℝ) ^ 2 by positivity]
    have h6B : ((6 * p.B + 1 : ℕ) : ℝ) ≤ 7 * (uBase n c : ℝ) := by
      push_cast; linarith only [hB_le, hu6000]
    have h21 : 21 * (uBase n c : ℝ) ^ 3 ≤ (uBase n c : ℝ) ^ 4 := by
      have : (uBase n c : ℝ) ^ 4 = (uBase n c : ℝ) * (uBase n c : ℝ) ^ 3 := by ring
      nlinarith only [this, hu6000, show (0 : ℝ) ≤ (uBase n c : ℝ) ^ 3 by positivity]
    calc ((p.K_peel : ℝ) + (n : ℝ) * (p.K_peel : ℝ) + (n : ℝ) * (p.K_peel : ℝ) ^ 2) *
            ((6 * p.B + 1 : ℕ) : ℝ)
        ≤ (3 * (n : ℝ) * (uBase n c : ℝ) ^ 2) * (7 * (uBase n c : ℝ)) :=
          mul_le_mul h1 h6B (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) * (21 * (uBase n c : ℝ) ^ 3) := by ring
      _ ≤ (n : ℝ) * (D : ℝ) ^ (0.01 : ℝ) :=
          mul_le_mul_of_nonneg_left (h21.trans hu4) (by positivity)
  -- Put `errPhase ≤ 2 * n * D ^ 0.01 * n ^ (-cIn)` together:
  have hdec_le : (n : ℝ) ^ (-((p.cIn : ℝ) + 1)) ≤
      (n : ℝ) * (D : ℝ) ^ (0.01 : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ)) := by
    have h1 : (n : ℝ) ^ (-((p.cIn : ℝ) + 1)) ≤ (n : ℝ) ^ (-(p.cIn : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h2 : (1 : ℝ) ≤ (n : ℝ) * (D : ℝ) ^ (0.01 : ℝ) := by
      have hD01 : (1 : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
      nlinarith only [hn1, hD01]
    nlinarith only [h1, h2, show (0 : ℝ) ≤ (n : ℝ) ^ (-(p.cIn : ℝ)) by positivity]
  have herr_le :
      ((31 / 32 : ℝ) ^ p.K_peel * (n : ℝ) +
        ((p.K_peel : ℝ) + (n : ℝ) * (p.K_peel : ℝ) + (n : ℝ) * (p.K_peel : ℝ) ^ 2) *
          (((6 * p.B + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ)))) ≤
      2 * (n : ℝ) * (D : ℝ) ^ (0.01 : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ)) := by
    have hrew : ((p.K_peel : ℝ) + (n : ℝ) * (p.K_peel : ℝ) + (n : ℝ) * (p.K_peel : ℝ) ^ 2) *
        (((6 * p.B + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ))) =
      (((p.K_peel : ℝ) + (n : ℝ) * (p.K_peel : ℝ) + (n : ℝ) * (p.K_peel : ℝ) ^ 2) *
        ((6 * p.B + 1 : ℕ) : ℝ)) * (n : ℝ) ^ (-(p.cIn : ℝ)) := by ring
    rw [hrew]
    have h2 := mul_le_mul_of_nonneg_right hmult (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (-(p.cIn : ℝ)))
    linarith only [hpeel_dec, hdec_le, h2]
  -- Bound outer factor `((T + 1) * (L + 1)) * (L + 1) * 3 * n * D ^ 0.01 ≤ n ^ 4`:
  have hTC : (p.TCoarse : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) := (largeDiam_TCoarse_le (α := α) h).1
  have hT1_le : ((T + 1 : ℕ) : ℝ) ≤ 2 * (D : ℝ) ^ (0.505 : ℝ) := by
    have hTR : (T : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) := (by exact_mod_cast hT : (T : ℝ) ≤ _).trans hTC
    have h1 : (1 : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
    push_cast; linarith only [hTR, h1]
  have hL1_D : ((p.L + 1 : ℕ) : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) := by
    have hu14 : (uBase n c : ℝ) ≤ (uBase n c : ℝ) ^ 4 := le_self_pow₀ hu1 (by omega)
    push_cast; exact (hL1_le.trans hu14).trans hu4
  have hinner : ((p.L + 1 : ℕ) : ℝ) *
      (2 * (n : ℝ) * (D : ℝ) ^ (0.01 : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ))) +
      2 * (n : ℝ) ^ (-(p.cIn : ℝ)) ≤
      4 * (n : ℝ) * (D : ℝ) ^ (0.02 : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ)) := by
    have hmul : (D : ℝ) ^ (0.01 : ℝ) * (D : ℝ) ^ (0.01 : ℝ) = (D : ℝ) ^ (0.02 : ℝ) := by
      rw [← Real.rpow_add hDpos]; norm_num
    have h1 : ((p.L + 1 : ℕ) : ℝ) * (2 * (n : ℝ) * (D : ℝ) ^ (0.01 : ℝ)) ≤
        2 * (n : ℝ) * (D : ℝ) ^ (0.02 : ℝ) := by
      calc ((p.L + 1 : ℕ) : ℝ) * (2 * (n : ℝ) * (D : ℝ) ^ (0.01 : ℝ))
          ≤ (D : ℝ) ^ (0.01 : ℝ) * (2 * (n : ℝ) * (D : ℝ) ^ (0.01 : ℝ)) :=
            mul_le_mul_of_nonneg_right hL1_D (by positivity)
        _ = 2 * (n : ℝ) * ((D : ℝ) ^ (0.01 : ℝ) * (D : ℝ) ^ (0.01 : ℝ)) := by ring
        _ = 2 * (n : ℝ) * (D : ℝ) ^ (0.02 : ℝ) := by rw [hmul]
    have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) * (D : ℝ) ^ (0.02 : ℝ) := by
      have hD02 : (1 : ℝ) ≤ (D : ℝ) ^ (0.02 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
      nlinarith only [hn1, hD02]
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (-(p.cIn : ℝ)) := by positivity
    nlinarith only [h1, h2, hnn]
  have houter : (((T + 1) * (p.L + 1) : ℕ) : ℝ) * (4 * (n : ℝ) * (D : ℝ) ^ (0.02 : ℝ)) ≤
      (n : ℝ) ^ (4 : ℝ) := by
    have hcast : (((T + 1) * (p.L + 1) : ℕ) : ℝ) = ((T + 1 : ℕ) : ℝ) * ((p.L + 1 : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast]
    have hDmul : (D : ℝ) ^ (0.505 : ℝ) * (D : ℝ) ^ (0.01 : ℝ) * (D : ℝ) ^ (0.02 : ℝ) =
        (D : ℝ) ^ (0.535 : ℝ) := by
      rw [← Real.rpow_add hDpos, ← Real.rpow_add hDpos]; norm_num
    have h8D : 8 * (D : ℝ) ^ (0.535 : ℝ) ≤ (D : ℝ) := by
      have hmul : (D : ℝ) ^ (0.535 : ℝ) * (D : ℝ) ^ (0.465 : ℝ) = (D : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      have h8 : (8 : ℝ) ≤ (D : ℝ) ^ (0.465 : ℝ) := by
        have h1 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.465 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        have hu14 : (uBase n c : ℝ) ≤ (uBase n c : ℝ) ^ 4 := le_self_pow₀ hu1 (by omega)
        linarith only [hu6000, hu14, hu4, h1]
      nlinarith only [hmul, h8, Real.rpow_pos_of_pos hDpos (0.535 : ℝ)]
    have hprod1 : ((T + 1 : ℕ) : ℝ) * ((p.L + 1 : ℕ) : ℝ) ≤
        2 * (D : ℝ) ^ (0.505 : ℝ) * (D : ℝ) ^ (0.01 : ℝ) := by
      calc ((T + 1 : ℕ) : ℝ) * ((p.L + 1 : ℕ) : ℝ)
          ≤ (2 * (D : ℝ) ^ (0.505 : ℝ)) * (D : ℝ) ^ (0.01 : ℝ) :=
            mul_le_mul hT1_le hL1_D (Nat.cast_nonneg _) (by positivity)
        _ = 2 * (D : ℝ) ^ (0.505 : ℝ) * (D : ℝ) ^ (0.01 : ℝ) := by ring
    have hprod2 : (((T + 1 : ℕ) : ℝ) * ((p.L + 1 : ℕ) : ℝ)) *
        (4 * (n : ℝ) * (D : ℝ) ^ (0.02 : ℝ)) ≤ (n : ℝ) ^ (2 : ℕ) := by
      calc (((T + 1 : ℕ) : ℝ) * ((p.L + 1 : ℕ) : ℝ)) * (4 * (n : ℝ) * (D : ℝ) ^ (0.02 : ℝ))
          ≤ (2 * (D : ℝ) ^ (0.505 : ℝ) * (D : ℝ) ^ (0.01 : ℝ)) *
              (4 * (n : ℝ) * (D : ℝ) ^ (0.02 : ℝ)) :=
            mul_le_mul_of_nonneg_right hprod1 (by positivity)
        _ = (n : ℝ) * (8 * ((D : ℝ) ^ (0.505 : ℝ) * (D : ℝ) ^ (0.01 : ℝ) *
              (D : ℝ) ^ (0.02 : ℝ))) := by ring
        _ = (n : ℝ) * (8 * (D : ℝ) ^ (0.535 : ℝ)) := by rw [hDmul]
        _ ≤ (n : ℝ) * (D : ℝ) := mul_le_mul_of_nonneg_left h8D (by positivity)
        _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hD_le_n (by positivity)
        _ = (n : ℝ) ^ (2 : ℕ) := by ring
    have h24 : (n : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_right₀ hn1 (by omega)
    exact hprod2.trans h24
  have hfinal : (((T + 1) * (p.L + 1) : ℕ) : ℝ) *
      (((p.L + 1 : ℕ) : ℝ) *
        ((31 / 32 : ℝ) ^ p.K_peel * (n : ℝ) +
          ((p.K_peel : ℝ) + (n : ℝ) * (p.K_peel : ℝ) + (n : ℝ) * (p.K_peel : ℝ) ^ 2) *
            (((6 * p.B + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ)))) +
        2 * (n : ℝ) ^ (-(p.cIn : ℝ))) ≤ (n : ℝ) ^ (-((c : ℝ) + 8)) := by
    calc (((T + 1) * (p.L + 1) : ℕ) : ℝ) *
          (((p.L + 1 : ℕ) : ℝ) *
            ((31 / 32 : ℝ) ^ p.K_peel * (n : ℝ) +
              ((p.K_peel : ℝ) + (n : ℝ) * (p.K_peel : ℝ) + (n : ℝ) * (p.K_peel : ℝ) ^ 2) *
                (((6 * p.B + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ)))) +
            2 * (n : ℝ) ^ (-(p.cIn : ℝ)))
        ≤ (((T + 1) * (p.L + 1) : ℕ) : ℝ) *
            (((p.L + 1 : ℕ) : ℝ) *
              (2 * (n : ℝ) * (D : ℝ) ^ (0.01 : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ))) +
              2 * (n : ℝ) ^ (-(p.cIn : ℝ))) := by
          gcongr
      _ ≤ (((T + 1) * (p.L + 1) : ℕ) : ℝ) *
            (4 * (n : ℝ) * (D : ℝ) ^ (0.02 : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ))) := by
          gcongr
      _ = ((((T + 1) * (p.L + 1) : ℕ) : ℝ) * (4 * (n : ℝ) * (D : ℝ) ^ (0.02 : ℝ))) *
            (n : ℝ) ^ (-(p.cIn : ℝ)) := by ring
      _ ≤ (n : ℝ) ^ (4 : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ)) :=
          mul_le_mul_of_nonneg_right houter (by positivity)
      _ = (n : ℝ) ^ ((4 : ℝ) + -(p.cIn : ℝ)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ (-((c : ℝ) + 8)) := by
          congr 1; rw [hpcIn_eq]; push_cast; ring
  exact hwhp.trans hfinal

end PartAndSchedUnit

end Papers.arxiv_2303_16832
