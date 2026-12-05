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

public import Papers.arxiv_2303_16832.CompetePrecomp

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplexed Main + Background ICP Loop for Large-Diameter `Compete(S)`

This module implements Step 8 of **Algorithm `alg:CC`** interleaved with Step 3 of
**Algorithm `alg:C-B`** (`arXiv:2303.16832`):

* `RadioProtocol.runTrace`: generic trace-valued execution PMF of any `RadioProtocol`, with
  exact marginal projections (`runTrace_map_last`, `runTrace_map_pair`) and support lemmas.
* `competeLoopProtocol`: runs for `p.TLoop = 2 * p.THalf` synchronous radio rounds:
  - **Even rounds (`r % 2 = 0`)**: execute the node's disseminated coarse-cluster fine sequence
    `precomp.coarseSeq` sequentially, calling `icpProtocol` with cutoff `ℓFine j`.
  - **Odd rounds (`r % 2 = 1`)**: cycle round-robin through the `K_bg` background clusterings,
    calling `icpProtocol` with cutoff `TBg + 1`.
* `AllICPOk` and `competeLoop_trace_correct_whp`: proves via `radio_causal_isolation_stutter2`,
  `icpProtocol_local_sound_silent`, and `icpProtocol_correct_whp` that on the trace PMF of
  `competeLoopProtocol`, EVERY fine ICP step inside an `RInner`-gapped coarse cluster and EVERY
  background ICP step succeeds simultaneously with failure probability at most `n ^ (-(c + 5))`.
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Set
open scoped ENNReal

section TraceExecution

/-- Append one state snapshot to a length-`(T + 1)` execution trace. -/
def traceSnoc {T : ℕ} {α : Type*} (tr : Fin (T + 1) → α) (a : α) : Fin (T + 2) → α :=
  fun i ↦ if h : i.1 ≤ T then tr ⟨i.1, Nat.lt_succ_of_le h⟩ else a

theorem traceSnoc_last {T : ℕ} {α : Type*} (tr : Fin (T + 1) → α) (a : α) :
    traceSnoc tr a (Fin.last (T + 1)) = a := by
  simp [traceSnoc, Fin.last]

theorem traceSnoc_of_le {T : ℕ} {α : Type*} (tr : Fin (T + 1) → α) (a : α)
    {r : ℕ} (hr : r ≤ T) :
    traceSnoc tr a ⟨r, by omega⟩ = tr ⟨r, Nat.lt_succ_of_le hr⟩ := by
  simp [traceSnoc, hr]

/-- Trace-valued execution PMF of a `RadioProtocol` over `T` synchronous rounds, returning the
full sequence of state configurations `Fin (T + 1) → V → S`. -/
noncomputable def RadioProtocol.runTrace {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (x : V → I) :
    (T : ℕ) → PMF (Fin (T + 1) → V → S)
  | 0 => PMF.pure (fun _ v ↦ P.init (x v))
  | T + 1 =>
    (P.runTrace G x T).bind fun tr ↦
      (P.step G T (tr (Fin.last T))).map fun s' ↦ traceSnoc tr s'

theorem RadioProtocol.runTrace_map_last {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (x : V → I) (T : ℕ) :
    (P.runTrace G x T).map (fun tr ↦ tr (Fin.last T)) = P.runState G x T := by
  induction T with
  | zero =>
    rw [RadioProtocol.runTrace, RadioProtocol.runState_zero, PMF.pure_map]
  | succ T ih =>
    rw [RadioProtocol.runTrace, RadioProtocol.runState_succ, ← ih, PMF.map_bind, PMF.bind_map]
    dsimp only [Function.comp_def]
    congr 1; funext tr
    rw [PMF.map_comp]
    have hfun : ((fun tr' : Fin (T + 2) → V → S ↦ tr' (Fin.last (T + 1))) ∘ traceSnoc tr) = id := by
      funext s'; exact traceSnoc_last tr s'
    rw [hfun, PMF.map_id]

theorem RadioProtocol.runTrace_map_output {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (x : V → I) (T : ℕ) :
    (P.runTrace G x T).map (fun tr v ↦ P.output (tr (Fin.last T) v)) = P.run G x T := by
  rw [RadioProtocol.run_eq_map_runState, ← P.runTrace_map_last G x T, PMF.map_comp]
  rfl

private theorem pmf_map_const {α β : Type*} (μ : PMF α) (b : β) :
    μ.map (fun _ ↦ b) = PMF.pure b := by
  ext y
  rw [PMF.map_apply, PMF.pure_apply]
  by_cases hy : y = b
  · subst hy; simp only [↓reduceIte]; exact μ.tsum_coe
  · simp [hy]

/-- Exact two-time joint marginal of `P.runTrace G x T` at `(r₀, r₀ + d)`: equals running `P`
to `r₀` and continuing with `P.runStateFrom G r₀ cfg d`. -/
theorem RadioProtocol.runTrace_map_pair {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (x : V → I)
    {T r₀ d : ℕ} (h : r₀ + d ≤ T) :
    (P.runTrace G x T).map (fun tr ↦ (tr ⟨r₀, by omega⟩, tr ⟨r₀ + d, by omega⟩)) =
      (P.runState G x r₀).bind fun cfg ↦
        (P.runStateFrom G r₀ cfg d).map fun cfg' ↦ (cfg, cfg') := by
  induction T generalizing r₀ d with
  | zero =>
    have hr0 : r₀ = 0 := by omega
    have hd0 : d = 0 := by omega
    subst hr0; subst hd0
    simp [RadioProtocol.runTrace, RadioProtocol.runState_zero, RadioProtocol.runStateFrom_zero]
  | succ T ih =>
    by_cases hle : r₀ + d ≤ T
    · rw [RadioProtocol.runTrace, PMF.map_bind]
      have hdrop : (fun tr : Fin (T + 1) → V → S ↦
          ((P.step G T (tr (Fin.last T))).map fun s' ↦ traceSnoc tr s').map
            (fun tr' ↦ (tr' ⟨r₀, by omega⟩, tr' ⟨r₀ + d, by omega⟩))) =
          PMF.pure ∘ fun tr ↦ (tr ⟨r₀, by omega⟩, tr ⟨r₀ + d, by omega⟩) := by
        funext tr
        rw [PMF.map_comp]
        have hconst : ((fun tr' : Fin (T + 2) → V → S ↦
              (tr' ⟨r₀, by omega⟩, tr' ⟨r₀ + d, by omega⟩)) ∘ traceSnoc tr) =
            fun _ ↦ (tr ⟨r₀, by omega⟩, tr ⟨r₀ + d, by omega⟩) := by
          funext s'
          simp only [Function.comp_apply, traceSnoc_of_le tr s' (by omega : r₀ ≤ T),
            traceSnoc_of_le tr s' hle]
        rw [hconst, pmf_map_const]; rfl
      rw [hdrop, PMF.bind_pure_comp]
      exact ih hle
    · have heq : r₀ + d = T + 1 := by omega
      cases d with
      | zero =>
        have hr : r₀ = T + 1 := by omega
        subst hr
        have hlast : (fun tr : Fin (T + 2) → V → S ↦
            (tr ⟨T + 1, by omega⟩, tr ⟨T + 1 + 0, by omega⟩)) =
            (fun s : V → S ↦ (s, s)) ∘ (fun tr ↦ tr (Fin.last (T + 1))) := by
          funext tr; rfl
        rw [hlast, ← PMF.map_comp, P.runTrace_map_last]
        simp_rw [RadioProtocol.runStateFrom_zero, PMF.pure_map]
        rw [← PMF.bind_pure_comp]; rfl
      | succ d' =>
        have hprev : r₀ + d' = T := by omega
        rw [RadioProtocol.runTrace, PMF.map_bind]
        have hstep_eq : (fun tr : Fin (T + 1) → V → S ↦
            ((P.step G T (tr (Fin.last T))).map fun s' ↦ traceSnoc tr s').map
              (fun tr' ↦ (tr' ⟨r₀, by omega⟩, tr' ⟨r₀ + (d' + 1), by omega⟩))) =
            fun tr ↦ (P.step G T (tr (Fin.last T))).map fun s' ↦
              (tr ⟨r₀, by omega⟩, s') := by
          funext tr
          rw [PMF.map_comp]
          congr 1; funext s'
          simp only [Function.comp_apply, traceSnoc_of_le tr s' (by omega : r₀ ≤ T)]
          have hfin : (⟨r₀ + (d' + 1), by omega⟩ : Fin (T + 2)) = Fin.last (T + 1) := by
            apply Fin.ext; simp [Fin.last]; omega
          rw [hfin, traceSnoc_last]
        rw [hstep_eq]
        have hfac : (P.runTrace G x T).bind (fun tr ↦
            (P.step G T (tr (Fin.last T))).map fun s' ↦ (tr ⟨r₀, by omega⟩, s')) =
            ((P.runTrace G x T).map (fun tr ↦ (tr ⟨r₀, by omega⟩, tr ⟨r₀ + d', by omega⟩))).bind
              fun pair ↦ (P.step G T pair.2).map fun s' ↦ (pair.1, s') := by
          rw [PMF.bind_map]
          dsimp only [Function.comp_def]
          congr 1; funext tr
          have hlast : (⟨r₀ + d', by omega⟩ : Fin (T + 1)) = Fin.last T := by
            apply Fin.ext; simp [Fin.last, hprev]
          rw [hlast]
        rw [hfac, ih (by omega), PMF.bind_bind]
        congr 1; funext cfg
        rw [PMF.bind_map, RadioProtocol.runStateFrom_succ, PMF.map_bind]
        dsimp only [Function.comp_def]
        congr 1; funext cfg'
        rw [hprev]

theorem RadioProtocol.runTrace_support {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (x : V → I) (T : ℕ)
    {tr : Fin (T + 1) → V → S} (htr : tr ∈ (P.runTrace G x T).support) :
    (tr ⟨0, Nat.zero_lt_succ T⟩ = fun v ↦ P.init (x v)) ∧
    (∀ r (hr : r < T), tr ⟨r + 1, by omega⟩ ∈ (P.step G r (tr ⟨r, by omega⟩)).support) ∧
    (∀ r (hr : r ≤ T), tr ⟨r, by omega⟩ ∈ (P.runState G x r).support) := by
  induction T with
  | zero =>
    rw [RadioProtocol.runTrace, PMF.mem_support_pure_iff] at htr
    subst htr
    refine ⟨rfl, fun r hr ↦ by omega, fun r hr ↦ ?_⟩
    have hr0 : r = 0 := by omega
    subst hr0; rw [RadioProtocol.runState_zero, PMF.mem_support_pure_iff]
  | succ T ih =>
    rw [RadioProtocol.runTrace, PMF.mem_support_bind_iff] at htr
    rcases htr with ⟨tr₀, htr₀, hmap⟩
    rw [PMF.mem_support_map_iff] at hmap
    rcases hmap with ⟨s', hs', rfl⟩
    rcases ih htr₀ with ⟨h0, hstep, hst⟩
    refine ⟨?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rw [traceSnoc_of_le tr₀ s' (Nat.zero_le T)]; exact h0
    · by_cases hlt : r < T
      · rw [traceSnoc_of_le tr₀ s' (by omega), traceSnoc_of_le tr₀ s' (by omega)]
        exact hstep r hlt
      · have hrT : r = T := by omega
        subst hrT
        rw [traceSnoc_of_le tr₀ s' le_rfl]
        have hfin : (⟨r + 1, by omega⟩ : Fin (r + 2)) = Fin.last (r + 1) := rfl
        rw [hfin, traceSnoc_last]
        exact hs'
    · by_cases hle : r ≤ T
      · rw [traceSnoc_of_le tr₀ s' hle]; exact hst r hle
      · have hrT : r = T + 1 := by omega
        subst hrT
        have hfin : (⟨T + 1, by omega⟩ : Fin (T + 2)) = Fin.last (T + 1) := rfl
        rw [hfin, traceSnoc_last, RadioProtocol.runState_succ, PMF.mem_support_bind_iff]
        exact ⟨tr₀ (Fin.last T), hst T le_rfl, hs'⟩

end TraceExecution

section CompeteLoopProtocol

/-- State type of one downward ICP pass. -/
abbrev IcpDownS (T B : ℕ) (Msg Carry : Type*) :=
  (DownICPState T B Msg Carry × DecayState ((Fin B → Bool) × Msg)) ⊕ DownICPState T B Msg Carry

/-- State type of one upward ICP pass. -/
abbrev IcpUpS (T B : ℕ) (Msg Carry : Type*) :=
  (UpICPState T B Msg Carry × DecayState ((Fin B → Bool) × Msg)) ⊕ UpICPState T B Msg Carry

/-- Uniform state type of `icpProtocol T B L R ℓ Msg` (independent of `ℓ`). -/
abbrev IcpS (T B : ℕ) (Msg : Type*) :=
  (IcpDownS T B Msg (ScheduleNodeInfo T B × Option Msg) ⊕
    IcpUpS T B Msg (ScheduleNodeInfo T B × Option Msg)) ⊕
  IcpDownS T B Msg (Option Msg)

/-- Uniform coin type of `icpProtocol T B L R ℓ Msg` (independent of `ℓ`). -/
abbrev IcpR := ((Unit ⊕ Bool) ⊕ (Unit ⊕ Bool)) ⊕ (Unit ⊕ Bool)

/-- Uniform wire-message type of `icpProtocol T B L R ℓ Msg` (independent of `ℓ`). -/
abbrev IcpM (B : ℕ) (Msg : Type*) :=
  ((((Fin B → Bool) × Msg ⊕ (Fin B → Bool) × Msg) ⊕
    (Option (Fin B → Bool) × Msg ⊕ (Fin B → Bool) × Msg)) ⊕
   ((Fin B → Bool) × Msg ⊕ (Fin B → Bool) × Msg))

/-- Local node state during the multiplexed main + background ICP loop of `Compete(S)`. -/
structure CompeteLoopState (p : CompeteParams) (Msg : Type*) where
  /-- Immutable precomputation record produced by Stages 1–4. -/
  precomp : PrecompNodeInfo p
  /-- Best (maximum) message learned by this node so far. -/
  bestMsg : Option Msg
  /-- Index `0, 1, ..., p.QSeq` of the current main-process fine ICP step. -/
  mainIdx : ℕ
  /-- Local round counter inside the current main-process fine ICP call. -/
  mainLocal : ℕ
  /-- Active ICP state of the main (even-round) channel. -/
  mainSt : IcpS p.TMax p.B Msg
  /-- Index `0, 1, ...` of the current background ICP step. -/
  bgIdx : ℕ
  /-- Local round counter inside the current background ICP call. -/
  bgLocal : ℕ
  /-- Active ICP state of the background (odd-round) channel. -/
  bgSt : IcpS p.TMax p.B Msg

/-- Cumulative even-subround start time of step `q` along a fine-clustering sequence `seq`. -/
noncomputable def mainStepStart (p : CompeteParams)
    (seq : Fin p.QSeq → scaleRange p.D × Fin p.K_fine) : ℕ → ℕ
  | 0 => 0
  | q + 1 =>
    if hq : q < p.QSeq then mainStepStart p seq q + p.tFine (seq ⟨q, hq⟩).1.1
    else mainStepStart p seq q

theorem mainStepStart_zero (p : CompeteParams)
    (seq : Fin p.QSeq → scaleRange p.D × Fin p.K_fine) :
    mainStepStart p seq 0 = 0 := by
  rfl

theorem mainStepStart_succ_lt (p : CompeteParams)
    (seq : Fin p.QSeq → scaleRange p.D × Fin p.K_fine) {q : ℕ} (hq : q < p.QSeq) :
    mainStepStart p seq (q + 1) = mainStepStart p seq q + p.tFine (seq ⟨q, hq⟩).1.1 := by
  simp [mainStepStart, hq]

/-- Deterministic `(mainIdx, mainLocal)` counter after `t` even sub-rounds. -/
noncomputable def mainCounter (p : CompeteParams)
    (seq : Fin p.QSeq → scaleRange p.D × Fin p.K_fine) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 =>
    let cur := mainCounter p seq t
    if h : cur.1 < p.QSeq then
      if cur.2 + 1 = p.tFine (seq ⟨cur.1, h⟩).1.1 then (cur.1 + 1, 0) else (cur.1, cur.2 + 1)
    else cur

theorem mainCounter_at_start (p : CompeteParams)
    (seq : Fin p.QSeq → scaleRange p.D × Fin p.K_fine)
    (htpos : ∀ j, 0 < p.tFine j) :
    ∀ q ≤ p.QSeq, mainCounter p seq (mainStepStart p seq q) = (q, 0) := by
  intro q
  induction q with
  | zero => intro _; rfl
  | succ q ih =>
    intro hq
    have hq_lt : q < p.QSeq := by omega
    rw [mainStepStart_succ_lt p seq hq_lt]
    have hstep : ∀ m ≤ p.tFine (seq ⟨q, hq_lt⟩).1.1,
        mainCounter p seq (mainStepStart p seq q + m) =
          if m < p.tFine (seq ⟨q, hq_lt⟩).1.1 then (q, m) else (q + 1, 0) := by
      intro m
      induction m with
      | zero =>
        intro _
        have hpos := htpos (seq ⟨q, hq_lt⟩).1.1
        simp only [Nat.add_zero, hpos, ↓reduceIte]
        exact ih (by omega)
      | succ m ihm =>
        intro hm
        have hm_lt : m < p.tFine (seq ⟨q, hq_lt⟩).1.1 := by omega
        rw [← Nat.add_assoc, mainCounter, ihm (by omega)]
        simp only [hm_lt, ↓reduceIte, hq_lt, ↓reduceDIte]
        by_cases hlt : m + 1 < p.tFine (seq ⟨q, hq_lt⟩).1.1
        · have hne : m + 1 ≠ p.tFine (seq ⟨q, hq_lt⟩).1.1 := by omega
          simp [hlt, hne]
        · have heq : m + 1 = p.tFine (seq ⟨q, hq_lt⟩).1.1 := by omega
          simp [heq]
    simpa using hstep _ le_rfl

theorem mainCounter_in_step (p : CompeteParams)
    (seq : Fin p.QSeq → scaleRange p.D × Fin p.K_fine)
    (htpos : ∀ j, 0 < p.tFine j)
    {q : ℕ} (hq : q < p.QSeq) {m : ℕ} (hm : m < p.tFine (seq ⟨q, hq⟩).1.1) :
    mainCounter p seq (mainStepStart p seq q + m) = (q, m) := by
  induction m with
  | zero =>
    simpa using mainCounter_at_start p seq htpos q (by omega)
  | succ m ih =>
    rw [← Nat.add_assoc, mainCounter, ih (by omega)]
    have hne : m + 1 ≠ p.tFine (seq ⟨q, hq⟩).1.1 := by omega
    simp [hq, hne]

/-- **Multiplexed Main + Background ICP Loop Protocol** (Step 8 of `alg:CC` + Step 3 of `alg:C-B`):
even rounds advance the node's coarse-cluster fine ICP sequence `coarseSeq`; odd rounds advance
round-robin background ICP over `Fin p.K_bg`. Both channels merge completed ICP outputs into
`bestMsg` via `optMax`. -/
noncomputable def competeLoopProtocol (p : CompeteParams) (hKbg : 0 < p.K_bg)
    (Msg : Type*) [LinearOrder Msg] :
    RadioProtocol (PrecompNodeInfo p × Option Msg) (CompeteLoopState p Msg)
      IcpR (IcpM p.B Msg) (Option Msg) where
  init inp :=
    let dummy := (icpProtocol p.TMax p.B p.L p.R 0 Msg).init
      (inp.1.cl.bgSched ⟨0, hKbg⟩, inp.2)
    { precomp := inp.1
      bestMsg := inp.2
      mainIdx := 0
      mainLocal := 0
      mainSt := dummy
      bgIdx := 0
      bgLocal := 0
      bgSt := dummy }
  coin r st :=
    if r % 2 = 0 then
      if h : st.mainIdx < p.QSeq then
        let jk := st.precomp.coarseSeq ⟨st.mainIdx, h⟩
        let P := icpProtocol p.TMax p.B p.L p.R (p.ℓFine jk.1.1) Msg
        let cur := if st.mainLocal = 0 then P.init (st.precomp.cl.fineSched jk.1 jk.2, st.bestMsg)
          else st.mainSt
        P.coin st.mainLocal cur
      else PMF.pure (Sum.inr (Sum.inl ()))
    else
      let kbg : Fin p.K_bg := ⟨st.bgIdx % p.K_bg, Nat.mod_lt _ hKbg⟩
      let Pbg := icpProtocol p.TMax p.B p.L p.R (p.TBg + 1) Msg
      let cur := if st.bgLocal = 0 then Pbg.init (st.precomp.cl.bgSched kbg, st.bestMsg)
        else st.bgSt
      Pbg.coin st.bgLocal cur
  send r st c :=
    if r % 2 = 0 then
      if h : st.mainIdx < p.QSeq then
        let jk := st.precomp.coarseSeq ⟨st.mainIdx, h⟩
        let P := icpProtocol p.TMax p.B p.L p.R (p.ℓFine jk.1.1) Msg
        let cur := if st.mainLocal = 0 then P.init (st.precomp.cl.fineSched jk.1 jk.2, st.bestMsg)
          else st.mainSt
        P.send st.mainLocal cur c
      else none
    else
      let kbg : Fin p.K_bg := ⟨st.bgIdx % p.K_bg, Nat.mod_lt _ hKbg⟩
      let Pbg := icpProtocol p.TMax p.B p.L p.R (p.TBg + 1) Msg
      let cur := if st.bgLocal = 0 then Pbg.init (st.precomp.cl.bgSched kbg, st.bestMsg)
        else st.bgSt
      Pbg.send st.bgLocal cur c
  recv r st c heard :=
    if r % 2 = 0 then
      if h : st.mainIdx < p.QSeq then
        let jk := st.precomp.coarseSeq ⟨st.mainIdx, h⟩
        let P := icpProtocol p.TMax p.B p.L p.R (p.ℓFine jk.1.1) Msg
        let cur := if st.mainLocal = 0 then P.init (st.precomp.cl.fineSched jk.1 jk.2, st.bestMsg)
          else st.mainSt
        let st' := P.recv st.mainLocal cur c heard
        if st.mainLocal + 1 = p.tFine jk.1.1 then
          { st with
            bestMsg := optMax st.bestMsg (P.output st')
            mainIdx := st.mainIdx + 1
            mainLocal := 0
            mainSt := st' }
        else
          { st with
            mainLocal := st.mainLocal + 1
            mainSt := st' }
      else st
    else
      let kbg : Fin p.K_bg := ⟨st.bgIdx % p.K_bg, Nat.mod_lt _ hKbg⟩
      let Pbg := icpProtocol p.TMax p.B p.L p.R (p.TBg + 1) Msg
      let cur := if st.bgLocal = 0 then Pbg.init (st.precomp.cl.bgSched kbg, st.bestMsg)
        else st.bgSt
      let st' := Pbg.recv st.bgLocal cur c heard
      if st.bgLocal + 1 = p.tBg then
        { st with
          bestMsg := optMax st.bestMsg (Pbg.output st')
          bgIdx := st.bgIdx + 1
          bgLocal := 0
          bgSt := st' }
      else
        { st with
          bgLocal := st.bgLocal + 1
          bgSt := st' }
  output st := st.bestMsg

theorem competeLoopProtocol_coin (p : CompeteParams) (hKbg : 0 < p.K_bg)
    (Msg : Type*) [LinearOrder Msg] (r : ℕ) (st : CompeteLoopState p Msg) :
    (competeLoopProtocol p hKbg Msg).coin r st =
      if r % 2 = 0 then
        if h : st.mainIdx < p.QSeq then
          let jk := st.precomp.coarseSeq ⟨st.mainIdx, h⟩
          let P := icpProtocol p.TMax p.B p.L p.R (p.ℓFine jk.1.1) Msg
          let cur := if st.mainLocal = 0 then P.init (st.precomp.cl.fineSched jk.1 jk.2, st.bestMsg)
            else st.mainSt
          P.coin st.mainLocal cur
        else PMF.pure (Sum.inr (Sum.inl ()))
      else
        let kbg : Fin p.K_bg := ⟨st.bgIdx % p.K_bg, Nat.mod_lt _ hKbg⟩
        let Pbg := icpProtocol p.TMax p.B p.L p.R (p.TBg + 1) Msg
        let cur := if st.bgLocal = 0 then Pbg.init (st.precomp.cl.bgSched kbg, st.bestMsg)
          else st.bgSt
        Pbg.coin st.bgLocal cur := by rfl

theorem competeLoopProtocol_send (p : CompeteParams) (hKbg : 0 < p.K_bg)
    (Msg : Type*) [LinearOrder Msg] (r : ℕ) (st : CompeteLoopState p Msg) (c : IcpR) :
    (competeLoopProtocol p hKbg Msg).send r st c =
      if r % 2 = 0 then
        if h : st.mainIdx < p.QSeq then
          let jk := st.precomp.coarseSeq ⟨st.mainIdx, h⟩
          let P := icpProtocol p.TMax p.B p.L p.R (p.ℓFine jk.1.1) Msg
          let cur := if st.mainLocal = 0 then P.init (st.precomp.cl.fineSched jk.1 jk.2, st.bestMsg)
            else st.mainSt
          P.send st.mainLocal cur c
        else none
      else
        let kbg : Fin p.K_bg := ⟨st.bgIdx % p.K_bg, Nat.mod_lt _ hKbg⟩
        let Pbg := icpProtocol p.TMax p.B p.L p.R (p.TBg + 1) Msg
        let cur := if st.bgLocal = 0 then Pbg.init (st.precomp.cl.bgSched kbg, st.bestMsg)
          else st.bgSt
        Pbg.send st.bgLocal cur c := by rfl

theorem competeLoopProtocol_recv (p : CompeteParams) (hKbg : 0 < p.K_bg)
    (Msg : Type*) [LinearOrder Msg] (r : ℕ) (st : CompeteLoopState p Msg)
    (c : IcpR) (heard : Option (IcpM p.B Msg)) :
    (competeLoopProtocol p hKbg Msg).recv r st c heard =
      if r % 2 = 0 then
        if h : st.mainIdx < p.QSeq then
          let jk := st.precomp.coarseSeq ⟨st.mainIdx, h⟩
          let P := icpProtocol p.TMax p.B p.L p.R (p.ℓFine jk.1.1) Msg
          let cur := if st.mainLocal = 0 then P.init (st.precomp.cl.fineSched jk.1 jk.2, st.bestMsg)
            else st.mainSt
          let st' := P.recv st.mainLocal cur c heard
          if st.mainLocal + 1 = p.tFine jk.1.1 then
            { st with
              bestMsg := optMax st.bestMsg (P.output st')
              mainIdx := st.mainIdx + 1
              mainLocal := 0
              mainSt := st' }
          else
            { st with
              mainLocal := st.mainLocal + 1
              mainSt := st' }
        else st
      else
        let kbg : Fin p.K_bg := ⟨st.bgIdx % p.K_bg, Nat.mod_lt _ hKbg⟩
        let Pbg := icpProtocol p.TMax p.B p.L p.R (p.TBg + 1) Msg
        let cur := if st.bgLocal = 0 then Pbg.init (st.precomp.cl.bgSched kbg, st.bestMsg)
          else st.bgSt
        let st' := Pbg.recv st.bgLocal cur c heard
        if st.bgLocal + 1 = p.tBg then
          { st with
            bestMsg := optMax st.bestMsg (Pbg.output st')
            bgIdx := st.bgIdx + 1
            bgLocal := 0
            bgSt := st' }
        else
          { st with
            bgLocal := st.bgLocal + 1
            bgSt := st' } := by rfl

theorem competeLoopProtocol_output (p : CompeteParams) (hKbg : 0 < p.K_bg)
    (Msg : Type*) [LinearOrder Msg] (st : CompeteLoopState p Msg) :
    (competeLoopProtocol p hKbg Msg).output st = st.bestMsg := by rfl

/-- Proof-time projection of a `CompeteLoopState` onto the main-channel ICP state during step `q`
with clustering `(j, k)`. -/
noncomputable def projMainAt (p : CompeteParams) {Msg : Type*} [LinearOrder Msg]
    (q : ℕ) (j : scaleRange p.D) (k : Fin p.K_fine)
    (st : CompeteLoopState p Msg) : IcpS p.TMax p.B Msg :=
  if st.mainIdx = q ∧ st.mainLocal = 0 then
    (icpProtocol p.TMax p.B p.L p.R (p.ℓFine j.1) Msg).init
      (st.precomp.cl.fineSched j k, st.bestMsg)
  else st.mainSt

theorem projMainAt_apply (p : CompeteParams) {Msg : Type*} [LinearOrder Msg]
    (q : ℕ) (j : scaleRange p.D) (k : Fin p.K_fine) (st : CompeteLoopState p Msg) :
    projMainAt p q j k st =
      if st.mainIdx = q ∧ st.mainLocal = 0 then
        (icpProtocol p.TMax p.B p.L p.R (p.ℓFine j.1) Msg).init
          (st.precomp.cl.fineSched j k, st.bestMsg)
      else st.mainSt := by rfl

/-- Proof-time projection of a `CompeteLoopState` onto the background-channel ICP state during
background step `qbg`. -/
noncomputable def projBgAt (p : CompeteParams) (hKbg : 0 < p.K_bg) {Msg : Type*} [LinearOrder Msg]
    (qbg : ℕ) (st : CompeteLoopState p Msg) : IcpS p.TMax p.B Msg :=
  if st.bgIdx = qbg ∧ st.bgLocal = 0 then
    let kbg : Fin p.K_bg := ⟨qbg % p.K_bg, Nat.mod_lt _ hKbg⟩
    (icpProtocol p.TMax p.B p.L p.R (p.TBg + 1) Msg).init
      (st.precomp.cl.bgSched kbg, st.bestMsg)
  else st.bgSt

theorem projBgAt_apply (p : CompeteParams) (hKbg : 0 < p.K_bg) {Msg : Type*} [LinearOrder Msg]
    (qbg : ℕ) (st : CompeteLoopState p Msg) :
    projBgAt p hKbg qbg st =
      if st.bgIdx = qbg ∧ st.bgLocal = 0 then
        let kbg : Fin p.K_bg := ⟨qbg % p.K_bg, Nat.mod_lt _ hKbg⟩
        (icpProtocol p.TMax p.B p.L p.R (p.TBg + 1) Msg).init
          (st.precomp.cl.bgSched kbg, st.bestMsg)
      else st.bgSt := by rfl

/-- One-step deterministic monotonicity and metadata preservation of `competeLoopProtocol`. -/
private theorem competeLoop_recv_basic (p : CompeteParams) (hKbg : 0 < p.K_bg)
    {Msg : Type*} [LinearOrder Msg] (r : ℕ) (st : CompeteLoopState p Msg)
    (c : IcpR) (h : Option (IcpM p.B Msg)) :
    let st' := (competeLoopProtocol p hKbg Msg).recv r st c h
    st'.precomp = st.precomp ∧
    optLe st.bestMsg st'.bestMsg := by
  intro st'
  dsimp only [st', competeLoopProtocol]
  by_cases hev : r % 2 = 0
  · simp only [hev, ↓reduceIte]
    by_cases hidx : st.mainIdx < p.QSeq
    · simp only [hidx, ↓reduceDIte]
      by_cases hdone : st.mainLocal + 1 = p.tFine (st.precomp.coarseSeq ⟨st.mainIdx, hidx⟩).1.1
      · simp only [hdone, ↓reduceIte]; exact ⟨trivial, optLe_optMax_left _ _⟩
      · simp only [hdone, ↓reduceIte]; exact ⟨trivial, optLe_refl _⟩
    · simp only [hidx, ↓reduceDIte]; exact ⟨trivial, optLe_refl _⟩
  · simp only [hev, ↓reduceIte]
    by_cases hbgdone : st.bgLocal + 1 = p.tBg
    · simp only [hbgdone, ↓reduceIte]; exact ⟨trivial, optLe_optMax_left _ _⟩
    · simp only [hbgdone, ↓reduceIte]; exact ⟨trivial, optLe_refl _⟩

/-- One-step local soundness and ICP reachability preservation of `competeLoopProtocol.recv`. -/
private theorem competeLoop_recv_local_inv (p : CompeteParams) (hKbg : 0 < p.K_bg)
    {Msg : Type*} [LinearOrder Msg] (GoodMsg : Msg → Prop)
    (r : ℕ) (pc₀ : PrecompNodeInfo p) (st : CompeteLoopState p Msg)
    (c : IcpR) (heard : Option (IcpM p.B Msg))
    (hpre : st.precomp = pc₀)
    (hsnd : ∀ m, st.bestMsg = some m → GoodMsg m)
    (hhg : ∀ w, heard = some w → GoodMsg (icpWireMsg w))
    (hmreach : ∀ hidx : st.mainIdx < p.QSeq, st.mainLocal ≠ 0 →
      let jk := pc₀.coarseSeq ⟨st.mainIdx, hidx⟩
      ∃ m₀, (∀ m, m₀ = some m → GoodMsg m) ∧
        (icpProtocol p.TMax p.B p.L p.R (p.ℓFine jk.1.1) Msg).LocalReachableWhen
          (fun w ↦ GoodMsg (icpWireMsg w)) (pc₀.cl.fineSched jk.1 jk.2, m₀) st.mainSt)
    (hbreach : st.bgLocal ≠ 0 →
      let kbg : Fin p.K_bg := ⟨st.bgIdx % p.K_bg, Nat.mod_lt _ hKbg⟩
      ∃ m₀, (∀ m, m₀ = some m → GoodMsg m) ∧
        (icpProtocol p.TMax p.B p.L p.R (p.TBg + 1) Msg).LocalReachableWhen
          (fun w ↦ GoodMsg (icpWireMsg w)) (pc₀.cl.bgSched kbg, m₀) st.bgSt) :
    let st' := (competeLoopProtocol p hKbg Msg).recv r st c heard
    (∀ m, st'.bestMsg = some m → GoodMsg m) ∧
    (∀ hidx : st'.mainIdx < p.QSeq, st'.mainLocal ≠ 0 →
      let jk := pc₀.coarseSeq ⟨st'.mainIdx, hidx⟩
      ∃ m₀, (∀ m, m₀ = some m → GoodMsg m) ∧
        (icpProtocol p.TMax p.B p.L p.R (p.ℓFine jk.1.1) Msg).LocalReachableWhen
          (fun w ↦ GoodMsg (icpWireMsg w)) (pc₀.cl.fineSched jk.1 jk.2, m₀) st'.mainSt) ∧
    (st'.bgLocal ≠ 0 →
      let kbg : Fin p.K_bg := ⟨st'.bgIdx % p.K_bg, Nat.mod_lt _ hKbg⟩
      ∃ m₀, (∀ m, m₀ = some m → GoodMsg m) ∧
        (icpProtocol p.TMax p.B p.L p.R (p.TBg + 1) Msg).LocalReachableWhen
          (fun w ↦ GoodMsg (icpWireMsg w)) (pc₀.cl.bgSched kbg, m₀) st'.bgSt) := by
  subst hpre
  intro st'
  dsimp only [st', competeLoopProtocol]
  by_cases hev : r % 2 = 0
  · simp only [hev, ↓reduceIte]
    by_cases hci : st.mainIdx < p.QSeq
    · simp only [hci, ↓reduceDIte]
      by_cases hdone : st.mainLocal + 1 = p.tFine (st.precomp.coarseSeq ⟨st.mainIdx, hci⟩).1.1
      · simp only [hdone, ↓reduceIte]
        let jk := st.precomp.coarseSeq ⟨st.mainIdx, hci⟩
        refine ⟨fun m hm ↦ ?_, fun _ hloc ↦ absurd rfl hloc, hbreach⟩
        rcases optMax_some_mem hm with hL | hR
        · exact hsnd m hL
        · by_cases hloc : st.mainLocal = 0
          · simp only [hloc, ↓reduceIte] at hR
            have hr1 := RadioProtocol.LocalReachableWhen.succ (r := 0) (c := c)
              (RadioProtocol.LocalReachableWhen.zero
                (P := icpProtocol p.TMax p.B p.L p.R (p.ℓFine jk.1.1) Msg)
                (Pmsg := fun w ↦ GoodMsg (icpWireMsg w))
                (x₀ := (st.precomp.cl.fineSched jk.1 jk.2, st.bestMsg))) hhg
            exact (icpProtocol_local_sound_silent GoodMsg _ _ hsnd hr1).2.2 m hR
          · simp only [hloc, ↓reduceIte] at hR
            rcases hmreach hci hloc with ⟨m₀, hm₀, hreach⟩
            have hr1 := RadioProtocol.LocalReachableWhen.succ
              (r := st.mainLocal) (c := c) hreach hhg
            exact (icpProtocol_local_sound_silent GoodMsg _ _ hm₀ hr1).2.2 m hR
      · simp only [hdone, ↓reduceIte]
        refine ⟨hsnd, fun _ _ ↦ ?_, hbreach⟩
        by_cases hloc : st.mainLocal = 0
        · simp only [hloc, ↓reduceIte]
          exact ⟨st.bestMsg, hsnd, RadioProtocol.LocalReachableWhen.succ
            RadioProtocol.LocalReachableWhen.zero hhg⟩
        · simp only [hloc, ↓reduceIte]
          rcases hmreach hci hloc with ⟨m₀, hm₀, hreach⟩
          exact ⟨m₀, hm₀, RadioProtocol.LocalReachableWhen.succ hreach hhg⟩
    · simp only [hci, ↓reduceDIte]
      exact ⟨hsnd, fun h ↦ h.elim, hbreach⟩
  · simp only [hev, ↓reduceIte]
    let kbg : Fin p.K_bg := ⟨st.bgIdx % p.K_bg, Nat.mod_lt _ hKbg⟩
    by_cases hbgdone : st.bgLocal + 1 = p.tBg
    · simp only [hbgdone, ↓reduceIte]
      refine ⟨fun m hm ↦ ?_, hmreach, fun hloc ↦ absurd rfl hloc⟩
      rcases optMax_some_mem hm with hL | hR
      · exact hsnd m hL
      · by_cases hloc : st.bgLocal = 0
        · simp only [hloc, ↓reduceIte] at hR
          have hr1 := RadioProtocol.LocalReachableWhen.succ (r := 0) (c := c)
            (RadioProtocol.LocalReachableWhen.zero
              (P := icpProtocol p.TMax p.B p.L p.R (p.TBg + 1) Msg)
              (Pmsg := fun w ↦ GoodMsg (icpWireMsg w))
              (x₀ := (st.precomp.cl.bgSched kbg, st.bestMsg))) hhg
          exact (icpProtocol_local_sound_silent GoodMsg _ _ hsnd hr1).2.2 m hR
        · simp only [hloc, ↓reduceIte] at hR
          rcases hbreach hloc with ⟨m₀, hm₀, hreach⟩
          have hr1 := RadioProtocol.LocalReachableWhen.succ
            (r := st.bgLocal) (c := c) hreach hhg
          exact (icpProtocol_local_sound_silent GoodMsg _ _ hm₀ hr1).2.2 m hR
    · simp only [hbgdone, ↓reduceIte]
      refine ⟨hsnd, hmreach, fun _ ↦ ?_⟩
      by_cases hloc : st.bgLocal = 0
      · simp only [hloc, ↓reduceIte]
        exact ⟨st.bestMsg, hsnd, RadioProtocol.LocalReachableWhen.succ
          RadioProtocol.LocalReachableWhen.zero hhg⟩
      · simp only [hloc, ↓reduceIte]
        rcases hbreach hloc with ⟨m₀, hm₀, hreach⟩
        exact ⟨m₀, hm₀, RadioProtocol.LocalReachableWhen.succ hreach hhg⟩

/-- Deterministic state invariants holding on EVERY configuration in the support of
`(competeLoopProtocol p hKbg Msg).runState G init r`:
1. `precomp` is preserved identically;
2. `(mainIdx, mainLocal) = mainCounter p (init v).1.coarseSeq ((r + 1) / 2)`;
3. `(bgIdx, bgLocal) = (r / 2 / p.tBg, r / 2 % p.tBg)`;
4. Every stored `bestMsg` originated from some node's initial message `init z`;
5. Active `mainSt` / `bgSt` are locally reachable in their respective `icpProtocol` instances under
   genuine initial messages. -/
theorem competeLoop_state_invariants {V Msg : Type*} [Fintype V] [LinearOrder Msg]
    (G : SimpleGraph V) (p : CompeteParams) (hKbg : 0 < p.K_bg) (htBg : 0 < p.tBg)
    (init : V → PrecompNodeInfo p × Option Msg) (r : ℕ) :
    ∀ cfg ∈ ((competeLoopProtocol p hKbg Msg).runState G init r).support,
      (∀ v, (cfg v).precomp = (init v).1) ∧
      (∀ v, ((cfg v).mainIdx, (cfg v).mainLocal) =
        mainCounter p (init v).1.coarseSeq ((r + 1) / 2)) ∧
      (∀ v, (cfg v).bgIdx = (r / 2) / p.tBg ∧ (cfg v).bgLocal = (r / 2) % p.tBg) ∧
      (∀ v m, (cfg v).bestMsg = some m → ∃ z, (init z).2 = some m) ∧
      (∀ v (hidx : (cfg v).mainIdx < p.QSeq), (cfg v).mainLocal ≠ 0 →
        let jk := (init v).1.coarseSeq ⟨(cfg v).mainIdx, hidx⟩
        ∃ m₀, (∀ m, m₀ = some m → ∃ z, (init z).2 = some m) ∧
          (icpProtocol p.TMax p.B p.L p.R (p.ℓFine jk.1.1) Msg).LocalReachableWhen
            (fun w ↦ ∃ z, (init z).2 = some (icpWireMsg w))
            ((init v).1.cl.fineSched jk.1 jk.2, m₀) (cfg v).mainSt) ∧
      (∀ v, (cfg v).bgLocal ≠ 0 →
        let kbg : Fin p.K_bg := ⟨(cfg v).bgIdx % p.K_bg, Nat.mod_lt _ hKbg⟩
        ∃ m₀, (∀ m, m₀ = some m → ∃ z, (init z).2 = some m) ∧
          (icpProtocol p.TMax p.B p.L p.R (p.TBg + 1) Msg).LocalReachableWhen
            (fun w ↦ ∃ z, (init z).2 = some (icpWireMsg w))
            ((init v).1.cl.bgSched kbg, m₀) (cfg v).bgSt) := by
  let GoodMsg (m : Msg) : Prop := ∃ z, (init z).2 = some m
  induction r with
  | zero =>
    intro cfg hcfg
    rw [RadioProtocol.runState_zero, PMF.mem_support_pure_iff] at hcfg
    subst hcfg
    refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ ⟨(Nat.zero_div _).symm, (Nat.zero_mod _).symm⟩,
      fun v m hm ↦ ⟨v, hm⟩, fun _ _ hne ↦ absurd rfl hne, fun _ hne ↦ absurd rfl hne⟩
  | succ r ih =>
    intro cfg' hcfg'
    rw [RadioProtocol.runState_succ, PMF.mem_support_bind_iff] at hcfg'
    rcases hcfg' with ⟨cfg, hcfg, hstep⟩
    rcases ih cfg hcfg with ⟨hpre, hmc, hbg, hsnd, hmreach, hbreach⟩
    rw [RadioProtocol.step_eq_map_pi, PMF.mem_support_map_iff] at hstep
    rcases hstep with ⟨coins, _, rfl⟩
    -- Every wire message sent at round `r` satisfies `GoodMsg (icpWireMsg w)`:
    have hsend_good : ∀ u w,
        (competeLoopProtocol p hKbg Msg).send r (cfg u) (coins u) = some w →
        GoodMsg (icpWireMsg w) := by
      intro u w hw
      dsimp only [competeLoopProtocol] at hw
      by_cases hev : r % 2 = 0
      · simp only [hev, ↓reduceIte] at hw
        by_cases hidx : (cfg u).mainIdx < p.QSeq
        · simp only [hidx, ↓reduceDIte] at hw
          let jk := (cfg u).precomp.coarseSeq ⟨(cfg u).mainIdx, hidx⟩
          by_cases hloc : (cfg u).mainLocal = 0
          · simp only [hloc, ↓reduceIte] at hw
            have hloc_r := RadioProtocol.LocalReachableWhen.zero
              (P := icpProtocol p.TMax p.B p.L p.R (p.ℓFine jk.1.1) Msg)
              (Pmsg := fun w ↦ GoodMsg (icpWireMsg w))
              (x₀ := ((cfg u).precomp.cl.fineSched jk.1 jk.2, (cfg u).bestMsg))
            exact (icpProtocol_local_sound_silent GoodMsg _ _ (hsnd u) hloc_r).1 _ _ _ hw
          · simp only [hloc, ↓reduceIte] at hw
            rcases hmreach u hidx hloc with ⟨m₀, hm₀, hreach⟩
            have hreach' : (icpProtocol p.TMax p.B p.L p.R (p.ℓFine jk.1.1) Msg).LocalReachableWhen
                (fun w ↦ GoodMsg (icpWireMsg w))
                ((cfg u).precomp.cl.fineSched jk.1 jk.2, m₀) (cfg u).mainSt := by
              dsimp only [jk]
              generalize hpc : (cfg u).precomp = pc
              rw [hpre u] at hpc; subst hpc; exact hreach
            exact (icpProtocol_local_sound_silent GoodMsg _ _ hm₀ hreach').1 _ _ _ hw
        · simp only [hidx, ↓reduceDIte] at hw; cases hw
      · simp only [hev, ↓reduceIte] at hw
        let kbg : Fin p.K_bg := ⟨(cfg u).bgIdx % p.K_bg, Nat.mod_lt _ hKbg⟩
        by_cases hloc : (cfg u).bgLocal = 0
        · simp only [hloc, ↓reduceIte] at hw
          have hloc_r := RadioProtocol.LocalReachableWhen.zero
            (P := icpProtocol p.TMax p.B p.L p.R (p.TBg + 1) Msg)
            (Pmsg := fun w ↦ GoodMsg (icpWireMsg w))
            (x₀ := ((cfg u).precomp.cl.bgSched kbg, (cfg u).bestMsg))
          exact (icpProtocol_local_sound_silent GoodMsg _ _ (hsnd u) hloc_r).1 _ _ _ hw
        · simp only [hloc, ↓reduceIte] at hw
          rcases hbreach u hloc with ⟨m₀, hm₀, hreach⟩
          have hreach' : (icpProtocol p.TMax p.B p.L p.R (p.TBg + 1) Msg).LocalReachableWhen
              (fun w ↦ GoodMsg (icpWireMsg w))
              ((cfg u).precomp.cl.bgSched kbg, m₀) (cfg u).bgSt := by
            rw [hpre u]; exact hreach
          exact (icpProtocol_local_sound_silent GoodMsg _ _ hm₀ hreach').1 _ _ _ hw
    have hheard_good : ∀ v w,
        radioDeliver G (fun u ↦ (competeLoopProtocol p hKbg Msg).send r (cfg u) (coins u)) v =
          some w →
        GoodMsg (icpWireMsg w) := by
      intro v w hw
      rcases (radioDeliver_eq_some_iff ..).mp hw with ⟨_, u, _, htxu, _⟩
      exact hsend_good u w htxu
    refine ⟨fun v ↦ (competeLoop_recv_basic p hKbg r (cfg v) (coins v) _).1.trans (hpre v),
      fun v ↦ ?_, fun v ↦ ?_, fun v m hm ↦ ?_, fun v hidx hloc ↦ ?_, fun v hloc ↦ ?_⟩
    · -- `mainCounter` step:
      by_cases hev : r % 2 = 0
      · have hdiv : (r + 1 + 1) / 2 = (r + 1) / 2 + 1 := by omega
        rw [hdiv, mainCounter, ← hmc v]
        dsimp only [competeLoopProtocol]
        simp only [hev, ↓reduceIte, hpre v]
        split_ifs <;> rfl
      · have hdiv : (r + 1 + 1) / 2 = (r + 1) / 2 := by omega
        rw [hdiv, ← hmc v]
        dsimp only [competeLoopProtocol]
        simp only [hev, ↓reduceIte]
        split_ifs <;> rfl
    · -- `bgIdx, bgLocal` step:
      by_cases hev : r % 2 = 0
      · have hdiv : (r + 1) / 2 = r / 2 := by omega
        rw [hdiv]
        dsimp only [competeLoopProtocol]
        simp only [hev, ↓reduceIte]
        split_ifs <;> exact hbg v
      · have hdiv : (r + 1) / 2 = r / 2 + 1 := by omega
        rw [hdiv]
        dsimp only [competeLoopProtocol]
        simp only [hev, ↓reduceIte]
        rcases hbg v with ⟨hbi, hbl⟩
        have hlt_mod : (r / 2) % p.tBg < p.tBg := Nat.mod_lt _ htBg
        have hdm := Nat.div_add_mod (r / 2) p.tBg
        by_cases hdone : (cfg v).bgLocal + 1 = p.tBg
        · simp only [hdone, ↓reduceIte]
          rw [hbl] at hdone
          rw [hbi]
          have hmul_eq : r / 2 + 1 = ((r / 2) / p.tBg + 1) * p.tBg := by
            rw [Nat.add_one_mul]; linarith
          rw [hmul_eq, Nat.mul_div_cancel _ htBg, Nat.mul_mod_left]
          exact ⟨rfl, rfl⟩
        · simp only [hdone, ↓reduceIte]
          rw [hbl] at hdone
          rw [hbi, hbl]
          have hlt2 : (r / 2) % p.tBg + 1 < p.tBg := by omega
          have hadd_eq : r / 2 + 1 = (r / 2) % p.tBg + 1 + p.tBg * ((r / 2) / p.tBg) := by omega
          rw [hadd_eq, Nat.add_mul_div_left _ _ htBg, Nat.div_eq_of_lt hlt2, zero_add,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]
          exact ⟨rfl, rfl⟩
    · -- Soundness of `bestMsg`:
      exact (competeLoop_recv_local_inv p hKbg GoodMsg r (init v).1 (cfg v) (coins v) _
        (hpre v) (hsnd v) (hheard_good v) (hmreach v) (hbreach v)).1 m hm
    · -- `mainSt` local reachability when `mainLocal ≠ 0`:
      exact (competeLoop_recv_local_inv p hKbg GoodMsg r (init v).1 (cfg v) (coins v) _
        (hpre v) (hsnd v) (hheard_good v) (hmreach v) (hbreach v)).2.1 hidx hloc
    · -- `bgSt` local reachability when `bgLocal ≠ 0`:
      exact (competeLoop_recv_local_inv p hKbg GoodMsg r (init v).1 (cfg v) (coins v) _
        (hpre v) (hsnd v) (hheard_good v) (hmreach v) (hbreach v)).2.2 hloc

/-- Soundness and monotonicity on every trace in `(competeLoopProtocol.runTrace ...).support`. -/
theorem competeLoop_trace_sound_mono {V Msg : Type*} [Fintype V] [LinearOrder Msg]
    (G : SimpleGraph V) (p : CompeteParams) (hKbg : 0 < p.K_bg) (htBg : 0 < p.tBg)
    (init : V → PrecompNodeInfo p × Option Msg) (T : ℕ)
    {tr : Fin (T + 1) → V → CompeteLoopState p Msg}
    (htr : tr ∈ ((competeLoopProtocol p hKbg Msg).runTrace G init T).support) :
    (∀ v, (tr ⟨0, Nat.zero_lt_succ T⟩ v).bestMsg = (init v).2) ∧
    (∀ r₁ r₂ (hr₁ : r₁ ≤ r₂) (hr₂ : r₂ ≤ T) v,
      optLe (tr ⟨r₁, by omega⟩ v).bestMsg (tr ⟨r₂, by omega⟩ v).bestMsg) ∧
    (∀ r (hr : r ≤ T) v m, (tr ⟨r, by omega⟩ v).bestMsg = some m → ∃ z, (init z).2 = some m) := by
  rcases RadioProtocol.runTrace_support _ G init T htr with ⟨h0, hstep, hst⟩
  refine ⟨fun v ↦ by rw [h0]; rfl, ?_, fun r hr v m hm ↦
    (competeLoop_state_invariants G p hKbg htBg init r _ (hst r hr)).2.2.2.1 v m hm⟩
  intro r₁ r₂ hr₁ hr₂ v
  have h1 : ∀ k (hk : r₁ + k ≤ T),
      optLe (tr ⟨r₁, by omega⟩ v).bestMsg (tr ⟨r₁ + k, by omega⟩ v).bestMsg := by
    intro k
    induction k with
    | zero => intro _; exact optLe_refl _
    | succ k ih =>
      intro hk
      have hs := hstep (r₁ + k) (by omega)
      rw [RadioProtocol.step_eq_map_pi, PMF.mem_support_map_iff] at hs
      rcases hs with ⟨coins, _, heq⟩
      have hv : tr ⟨r₁ + k + 1, by omega⟩ v =
          (competeLoopProtocol p hKbg Msg).recv (r₁ + k) (tr ⟨r₁ + k, by omega⟩ v) (coins v)
            (radioDeliver G (fun w ↦ (competeLoopProtocol p hKbg Msg).send (r₁ + k)
              (tr ⟨r₁ + k, by omega⟩ w) (coins w)) v) :=
        congrFun heq.symm v
      have hinc := (competeLoop_recv_basic p hKbg (r₁ + k) (tr ⟨r₁ + k, by omega⟩ v)
        (coins v) (radioDeliver G (fun w ↦ (competeLoopProtocol p hKbg Msg).send (r₁ + k)
          (tr ⟨r₁ + k, by omega⟩ w) (coins w)) v)).2
      rw [← hv] at hinc
      exact optLe_trans (ih (by omega)) hinc
  have hk_eq : r₁ + (r₂ - r₁) = r₂ := by omega
  simpa [hk_eq] using h1 (r₂ - r₁) (by omega)

end CompeteLoopProtocol

section AllICPOkAndProof

/-- Distance of any interior node `v` at layer `iv` in cluster `w` is at most `iv`. -/
theorem dist_le_interiorLvl {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {M : Finset V} {T B : ℕ} {info : V → ClusterNodeInfo T B}
    (hpart : PartitionGood G M T B info) {w : V} (hw : (info w).interiorLvl = some 0) :
    ∀ iv v, (info v).interiorLvl = some iv → (info v).centerId = (info w).selfId →
      G.dist v w ≤ iv := by
  intro iv
  induction iv with
  | zero =>
    intro v hv hcid
    have hvc : (info v).centerId = (info v).selfId := partition_layer_zero_centerId hconn hpart hv
    have hvw : v = w := hpart.ids_injective (hvc.symm.trans hcid)
    subst hvw; simp
  | succ iv ih =>
    intro v hv hcid
    rcases hpart.interior_pred v iv hv with ⟨u, hvu, hu, huc⟩
    have hdu : G.dist u w ≤ iv := ih u hu (huc.trans hcid)
    have hdv : G.dist v u ≤ 1 :=
      SimpleGraph.dist_le (SimpleGraph.Walk.cons hvu SimpleGraph.Walk.nil)
    have htri : G.dist v w ≤ G.dist v u + G.dist u w := hconn.dist_triangle
    omega

/-- Cluster-local ICP success specification on a single cluster `w` at cutoff `ℓ`, comparing
messages at start round `t₀` and finish round `t₁`. -/
structure ClusterICPStepOk {V Msg : Type*} [LinearOrder Msg] {T B : ℕ}
    (info : V → ClusterNodeInfo T B) (ℓ : ℕ) (w : V)
    (initMsg msg0 msg1 : V → Option Msg) : Prop where
  /-- Every interior node of cluster `w` at depth `≤ ℓ` ends with a message `≥ msg0 w`. -/
  down : ∀ v iv, (info v).interiorLvl = some iv → iv ≤ ℓ →
    (info v).centerId = (info w).selfId → optLe (msg0 w) (msg1 v)
  /-- If any interior node of cluster `w` at depth `≤ ℓ` holds a message strictly greater than
  `msg0 w`, then all such interior nodes end with some genuine initial message `m' > msg0 w`. -/
  up : (∃ u iu, (info u).interiorLvl = some iu ∧ iu ≤ ℓ ∧
      (info u).centerId = (info w).selfId ∧ optGt (msg0 u) (msg0 w) = true) →
    ∃ m', (∃ z, initMsg z = some m') ∧ optGt (some m') (msg0 w) = true ∧
      ∀ v iv, (info v).interiorLvl = some iv → iv ≤ ℓ →
        (info v).centerId = (info w).selfId → optLe (some m') (msg1 v)

/-- Simultaneous high-probability correctness predicate `AllICPOk` for a message evolution
`msgAt : ℕ → V → Option Msg` of `competeLoopProtocol` on precomputation `(cl, rawSeq)`. -/
structure AllICPOk {V Msg : Type*} [Fintype V] [LinearOrder Msg]
    (G : SimpleGraph V) (p : CompeteParams) (hKbg : 0 < p.K_bg)
    (cl : V → PrecompClusterings p)
    (rawSeq : V → Fin p.QSeq → scaleRange p.D × Fin p.K_fine)
    (initMsg : V → Option Msg) (msgAt : ℕ → V → Option Msg) : Prop where
  /-- Round `0` agrees with `initMsg`. -/
  init_eq : ∀ v, msgAt 0 v = initMsg v
  /-- Messages at every vertex are monotonically non-decreasing in time. -/
  mono : ∀ r₁ r₂, r₁ ≤ r₂ → ∀ v, optLe (msgAt r₁ v) (msgAt r₂ v)
  /-- Every message held at any round originated in `initMsg`. -/
  sound : ∀ r v m, msgAt r v = some m → ∃ z, initMsg z = some m
  /-- Every fine ICP step `q` of every coarse cluster `w_c` succeeds on every fine cluster `w_f`
  touching an `RInner`-gapped vertex of `w_c`. -/
  fine_ok : ∀ (w_c : V), (cl w_c).coarseSched.cluster.interiorLvl = some 0 →
    ∀ (q : Fin p.QSeq),
      let jk := rawSeq w_c q
      let t₀ := 2 * mainStepStart p (rawSeq w_c) q.1
      let t₁ := t₀ + 2 * p.tFine jk.1.1
      t₁ ≤ p.TLoop →
      ∀ (w_f : V), ((cl w_f).fineSched jk.1 jk.2).cluster.interiorLvl = some 0 →
        (∃ v₀ iv₀, ((cl v₀).fineSched jk.1 jk.2).cluster.interiorLvl = some iv₀ ∧
          iv₀ ≤ p.ℓFine jk.1.1 ∧
          ((cl v₀).fineSched jk.1 jk.2).cluster.centerId =
            ((cl w_f).fineSched jk.1 jk.2).cluster.selfId ∧
          HasClusterGap G (precompMIS cl)
            (fun w ↦ (cl w.1).coarseSched.cluster.shift.1) v₀ p.RInner ∧
          (cl v₀).coarseSched.cluster.centerId = (cl w_c).coarseSched.cluster.selfId) →
        ClusterICPStepOk (fun v ↦ ((cl v).fineSched jk.1 jk.2).cluster)
          (p.ℓFine jk.1.1) w_f initMsg (msgAt t₀) (msgAt t₁)
  /-- Every background ICP step `qbg` completing within `p.TLoop` succeeds on every background
  cluster `w_b`. -/
  bg_ok : ∀ (qbg : ℕ),
    let t₀ := 2 * qbg * p.tBg + 1
    let t₁ := t₀ + 2 * p.tBg
    t₁ ≤ p.TLoop →
    let kbg : Fin p.K_bg := ⟨qbg % p.K_bg, Nat.mod_lt _ hKbg⟩
    ∀ (w_b : V), ((cl w_b).bgSched kbg).cluster.interiorLvl = some 0 →
      ClusterICPStepOk (fun v ↦ ((cl v).bgSched kbg).cluster)
        (p.TBg + 1) w_b initMsg (msgAt t₀) (msgAt t₁)

/-- Extract the padded round-indexed message trace `ℕ → V → Option Msg` from a finite trace
`Fin (T + 1) → V → CompeteLoopState p Msg`. -/
def traceToMsgAt {V Msg : Type*} {p : CompeteParams} {T : ℕ}
    (tr : Fin (T + 1) → V → CompeteLoopState p Msg) (r : ℕ) (v : V) : Option Msg :=
  (tr ⟨min r T, Nat.lt_succ_of_le (min_le_right r T)⟩ v).bestMsg

theorem traceToMsgAt_apply {V Msg : Type*} {p : CompeteParams} {T : ℕ}
    (tr : Fin (T + 1) → V → CompeteLoopState p Msg) (r : ℕ) (v : V) :
    traceToMsgAt tr r v = (tr ⟨min r T, Nat.lt_succ_of_le (min_le_right r T)⟩ v).bestMsg := by
  rfl

theorem icp_runStateFrom_local_reachable {V Msg : Type*} [Fintype V] [LinearOrder Msg]
    (G : SimpleGraph V) (T B L R ℓ : ℕ) (sched : V → ScheduleNodeInfo T B)
    (curMsg : V → Option Msg) (k : ℕ) :
    ∀ s₂ ∈ ((icpProtocol T B L R ℓ Msg).runStateFrom G 0
        (fun v ↦ (icpProtocol T B L R ℓ Msg).init (sched v, curMsg v)) k).support,
      ∀ u, (icpProtocol T B L R ℓ Msg).LocalReachableWhen (fun _ ↦ True)
        (sched u, curMsg u) (s₂ u) := by
  induction k with
  | zero =>
    intro s₂ hs₂ u
    rw [RadioProtocol.runStateFrom_zero, PMF.mem_support_pure_iff] at hs₂
    subst hs₂
    exact RadioProtocol.LocalReachableWhen.zero
  | succ k ih =>
    intro s₂' hs₂' u
    rw [RadioProtocol.runStateFrom_succ, PMF.mem_support_bind_iff] at hs₂'
    rcases hs₂' with ⟨s₂, hs₂, hstep⟩
    rw [RadioProtocol.step_eq_map_pi, PMF.mem_support_map_iff] at hstep
    rcases hstep with ⟨coins, _, rfl⟩
    exact RadioProtocol.LocalReachableWhen.succ (ih s₂ hs₂ u) (fun _ _ ↦ trivial)


end AllICPOkAndProof

end Papers.arxiv_2303_16832
