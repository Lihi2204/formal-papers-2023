module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, "Faster
   Streaming and Scalable Algorithms for Finding Directed Dense Subgraphs in Large Graphs",
   arXiv:2311.10924, https://arxiv.org/abs/2311.10924. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.PoissonBinomial
public import Papers.arxiv_2311_10924.Defs
public import Papers.arxiv_2311_10924.MPCCoupling
public import Papers.arxiv_2311_10924.MPCModel
public import Papers.arxiv_2311_10924.MPCPhase
public import Papers.arxiv_2311_10924.MPCStep
public import Papers.arxiv_2311_10924.Sampling
public import Papers.arxiv_2311_10924.SinglePassLemmas

/-!
# MPC Trace Coupling and Deterministic Extraction

Augments the distributed MPC phase machine (`MPCPhase.lean`) and coupled local Markov chain
(`MPCCoupling.lean`) with ghost peeling histories (`MPCTrace`, `MPCLocalTrace`), establishes exact
projection back to `mpcRunPMF` via `mpcLocalStream_eq_coupled`, and proves deterministic density
extraction (`goodMPCTrace_implies_bounds`) via `peeling_trace_approx`.

## Main definitions

* `Papers.arxiv_2311_10924.MPCTrace`, `MPCLocalTrace`: trace-augmented phase and local states.
* `Papers.arxiv_2311_10924.mpcLocalTraceStepPMF`, `mpcLocalTraceRunPMF`,
  `mpcPhaseTraceStepPMF`, `mpcTraceRunPMF`: trace-augmented MPC Markov chains.
* `Papers.arxiv_2311_10924.GoodMPCTrace`, `GoodMPCLocalTrace`: unified phase and local
  good-trace invariants for Theorems 5.1 and 5.2.

## Main results

* `Papers.arxiv_2311_10924.mpcTraceRunPMF_map_toState`: exact projection of `mpcTraceRunPMF`
  onto `mpcRunPMF`.
* `Papers.arxiv_2311_10924.goodMPCTrace_implies_bounds`: deterministic approximation, memory,
  and round guarantees extracted from `GoodMPCTrace`.
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal unitInterval

section MPCTraceDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Trace-augmented distributed MPC state across phases, carrying ghost peeling history
`(histLen, histS, histT)` and step counters `(localPeelCount, randSteps, phaseCount)`. -/
@[ext]
structure MPCTrace (V : Type*) where
  /-- Current source vertex subset `S`. -/
  S : Finset V
  /-- Current target vertex subset `T`. -/
  T : Finset V
  /-- Best source subset found so far. -/
  bestS : Finset V
  /-- Best target subset found so far. -/
  bestT : Finset V
  /-- Lower-bound density estimate for `(bestS, bestT)`. -/
  bestEst : ℝ
  /-- Locally stored relevant edges `E'` on Machine 0. -/
  E' : Finset (V × V)
  /-- Remaining relevant distributed edges `E_rel`. -/
  E_rel : Finset (V × V)
  /-- Cumulative synchronous MPC rounds used. -/
  roundsUsed : ℕ
  /-- Peak simultaneous edges stored on Machine 0. -/
  peakLocalEdges : ℕ
  /-- Whether the MPC algorithm has halted. -/
  halted : Bool
  /-- Number of recorded peeling transitions in `(histS, histT)`. -/
  histLen : ℕ
  /-- Recorded source subsets along the peeling history. -/
  histS : ℕ → Finset V
  /-- Recorded target subsets along the peeling history. -/
  histT : ℕ → Finset V
  /-- Cumulative count of local Algorithm 4 peeling steps across phases. -/
  localPeelCount : ℕ
  /-- Cumulative count of active randomized local steps across phases. -/
  randSteps : ℕ
  /-- Number of phases completed so far. -/
  phaseCount : ℕ

/-- Forget ghost trace fields to recover the underlying `MPCState`. -/
@[expose] def MPCTrace.toState (tr : MPCTrace V) : MPCState V where
  S := tr.S
  T := tr.T
  bestS := tr.bestS
  bestT := tr.bestT
  bestEst := tr.bestEst
  E' := tr.E'
  E_rel := tr.E_rel
  roundsUsed := tr.roundsUsed
  peakLocalEdges := tr.peakLocalEdges
  halted := tr.halted

/-- Initial trace state at phase `0` (`S = T = V`, `E' = ∅`, `E_rel = edgeFinset G`). -/
@[expose, simps] noncomputable def mpcTraceInit (G : Digraph V) [DecidableRel G.Adj] :
    MPCTrace V where
  S := Finset.univ
  T := Finset.univ
  bestS := Finset.univ
  bestT := Finset.univ
  bestEst := 0
  E' := ∅
  E_rel := edgeFinset G
  roundsUsed := 0
  peakLocalEdges := 0
  halted := false
  histLen := 0
  histS := fun _ ↦ Finset.univ
  histT := fun _ ↦ Finset.univ
  localPeelCount := 0
  randSteps := 0
  phaseCount := 0

/-- Append one peeling step `(S', T')` to a history `(len, histS, histT)`. -/
@[expose] def appendHist (len : ℕ) (histS histT : ℕ → Finset V) (S' T' : Finset V) :
    (ℕ → Finset V) × (ℕ → Finset V) :=
  (fun t ↦ if t = len + 1 then S' else histS t,
   fun t ↦ if t = len + 1 then T' else histT t)

omit [Fintype V] [DecidableEq V] in
/-- Evaluating the updated source history at `len + 1` returns `S'`. -/
@[simp]
theorem appendHist_fst_self (len : ℕ) (histS histT : ℕ → Finset V) (S' T' : Finset V) :
    (appendHist len histS histT S' T').1 (len + 1) = S' :=
  ite_eq_left rfl

omit [Fintype V] [DecidableEq V] in
/-- Evaluating the updated target history at `len + 1` returns `T'`. -/
@[simp]
theorem appendHist_snd_self (len : ℕ) (histS histT : ℕ → Finset V) (S' T' : Finset V) :
    (appendHist len histS histT S' T').2 (len + 1) = T' :=
  ite_eq_left rfl

omit [Fintype V] [DecidableEq V] in
/-- Evaluating the updated source history at `t ≠ len + 1` returns `histS t`. -/
theorem appendHist_fst_of_ne (len : ℕ) (histS histT : ℕ → Finset V) (S' T' : Finset V)
    {t : ℕ} (ht : t ≠ len + 1) :
    (appendHist len histS histT S' T').1 t = histS t :=
  ite_eq_right ht

omit [Fintype V] [DecidableEq V] in
/-- Evaluating the updated target history at `t ≠ len + 1` returns `histT t`. -/
theorem appendHist_snd_of_ne (len : ℕ) (histS histT : ℕ → Finset V) (S' T' : Finset V)
    {t : ℕ} (ht : t ≠ len + 1) :
    (appendHist len histS histT S' T').2 t = histT t :=
  ite_eq_right ht

omit [Fintype V] [DecidableEq V] in
/-- Appending preserves the index `0` entry of `histS`. -/
@[simp]
theorem appendHist_fst_zero (len : ℕ) (histS histT : ℕ → Finset V) (S' T' : Finset V) :
    (appendHist len histS histT S' T').1 0 = histS 0 :=
  appendHist_fst_of_ne len histS histT S' T' (Nat.zero_ne_add_one len)

omit [Fintype V] [DecidableEq V] in
/-- Appending preserves the index `0` entry of `histT`. -/
@[simp]
theorem appendHist_snd_zero (len : ℕ) (histS histT : ℕ → Finset V) (S' T' : Finset V) :
    (appendHist len histS histT S' T').2 0 = histT 0 :=
  appendHist_snd_of_ne len histS histT S' T' (Nat.zero_ne_add_one len)

/-- Trace-augmented coupled local state inside Machine 0's phase simulation. -/
@[ext]
structure MPCLocalTrace (V : Type*) where
  /-- Underlying coupled Markov state. -/
  cs : MPCCoupledState V
  /-- Number of recorded peeling transitions so far. -/
  histLen : ℕ
  /-- Recorded source subsets. -/
  histS : ℕ → Finset V
  /-- Recorded target subsets. -/
  histT : ℕ → Finset V
  /-- Cumulative local Algorithm 4 peel count. -/
  localPeelCount : ℕ
  /-- Cumulative active randomized local step count. -/
  randSteps : ℕ

/-- One trace-augmented coupled local step mirroring `mpcLocalCoupledStepPMF`. -/
@[expose] noncomputable def mpcLocalTraceStepPMF (c ε : ℝ) (n_cap : ℕ)
    (lt : MPCLocalTrace V) : PMF (MPCLocalTrace V) :=
  let cs := lt.cs
  let n := Fintype.card V
  let ξ := threshold n ε
  let n_A := mpcBatchSize n_cap n ε
  if cs.halted ∨ cs.paused then
    PMF.pure lt
  else if cs.S = ∅ ∨ cs.T = ∅ then
    PMF.pure { lt with cs := { cs with halted := true } }
  else if hbud : cs.remBudget ≤ cs.E_rem.card then
    if hlt : cs.remBudget < n_A then
      (uniformSubsetPMF cs.E_rem cs.remBudget hbud).map fun U ↦
        let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
        { lt with
          cs :=
            { cs with
              E' := cs.E' ∪ E_add
              E_rem := cs.E_rem \ U
              remBudget := 0
              peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
              paused := true }
          randSteps := lt.randSteps + 1 }
    else
      have hnA_le : n_A ≤ cs.E_rem.card := le_trans (le_of_not_gt hlt) hbud
      (uniformSubsetPMF cs.E_rem n_A hnA_le).bind fun E_A ↦
        let E_A_rel := E_A.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
        let E_rem1 := cs.E_rem \ E_A
        let remB1 := cs.remBudget - n_A
        let E'_1 := cs.E' ∪ E_A_rel
        if hrem1 : remB1 ≤ E_rem1.card then
          if (E_A_rel.card : ℝ) < 2 * ξ then
            (uniformSubsetPMF E_rem1 remB1 hrem1).map fun U ↦
              let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
              { lt with
                cs :=
                  { cs with
                    E' := E'_1 ∪ E_add
                    E_rem := E_rem1 \ U
                    remBudget := 0
                    peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                    paused := true }
                randSteps := lt.randSteps + 1 }
          else
            let s_est := (1 - ε) * ((E_A_rel.card : ℝ) / (n_A : ℝ)) * (cs.E_rem.card : ℝ) +
              (cs.E'.card : ℝ)
            let p_raw := (n_cap : ℝ) * ξ / ((1 - ε) * s_est)
            if hp : p_raw < 1 ∧ 0 ≤ p_raw then
              let p : I := ⟨p_raw, hp.2, hp.1.le⟩
              let n_est := Nat.floor (s_est - (E'_1.card : ℝ))
              let est := s_est / Real.sqrt ((cs.S.card : ℝ) * (cs.T.card : ℝ))
              let best := if est > cs.bestEst then (cs.S, cs.T, est)
                else (cs.bestS, cs.bestT, cs.bestEst)
              (bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
                (poissonBinomial (List.replicate n_est p)).bind fun x ↦
                  (uniformStreamPMF E_rem1).map fun s₁ ↦
                    if x ≤ ((s₁.take remB1).filter fun e ↦
                        decide (e ∈ cs.S ×ˢ cs.T)).length then
                      let sp := splitAfterCount (cs.S ×ˢ cs.T) x s₁
                      let H₂ := (sp.1.filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                      let H := H₁ ∪ H₂
                      let next := vsetsUpdate (digraphOfEdges H) c ε cs.S cs.T
                      let hist := appendHist lt.histLen lt.histS lt.histT next.1 next.2
                      { cs :=
                          { S := next.1
                            T := next.2
                            bestS := best.1
                            bestT := best.2.1
                            bestEst := best.2.2
                            E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2
                            E_rem := sp.2.toFinset
                            remBudget := remB1 - sp.1.length
                            peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                            paused := false
                            halted := false }
                        histLen := lt.histLen + 1
                        histS := hist.1
                        histT := hist.2
                        localPeelCount := lt.localPeelCount + 1
                        randSteps := lt.randSteps + 1 }
                    else
                      let E_add := ((s₁.take remB1).filter fun e ↦
                        decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                      { lt with
                        cs :=
                          { cs with
                            E' := E'_1 ∪ E_add
                            E_rem := (s₁.drop remB1).toFinset
                            remBudget := 0
                            peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                            paused := true }
                        randSteps := lt.randSteps + 1 }
            else
              (uniformSubsetPMF E_rem1 remB1 hrem1).map fun U ↦
                let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
                { lt with
                  cs :=
                    { cs with
                      E' := E'_1 ∪ E_add
                      E_rem := E_rem1 \ U
                      remBudget := 0
                      peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                      paused := true }
                  randSteps := lt.randSteps + 1 }
        else PMF.pure lt
  else PMF.pure lt

/-- Branch equation for `mpcLocalTraceStepPMF` when `lt.cs.halted ∨ lt.cs.paused`. -/
theorem mpcLocalTraceStepPMF_of_halted_or_paused (c ε : ℝ) (n_cap : ℕ) {lt : MPCLocalTrace V}
    (hh : lt.cs.halted ∨ lt.cs.paused) :
    mpcLocalTraceStepPMF c ε n_cap lt = PMF.pure lt := by
  unfold mpcLocalTraceStepPMF; rw [ite_eq_left hh]

/-- Branch equation for `mpcLocalTraceStepPMF` when active and `lt.cs.S = ∅ ∨ lt.cs.T = ∅`. -/
theorem mpcLocalTraceStepPMF_of_empty (c ε : ℝ) (n_cap : ℕ) {lt : MPCLocalTrace V}
    (hnh : ¬ (lt.cs.halted ∨ lt.cs.paused)) (hemp : lt.cs.S = ∅ ∨ lt.cs.T = ∅) :
    mpcLocalTraceStepPMF c ε n_cap lt =
      PMF.pure { lt with cs := { lt.cs with halted := true } } := by
  unfold mpcLocalTraceStepPMF; rw [ite_eq_right hnh, ite_eq_left hemp]

/-- Branch equation for `mpcLocalTraceStepPMF` when active with `lt.cs.E_rem.card < remBudget`. -/
theorem mpcLocalTraceStepPMF_of_not_le (c ε : ℝ) (n_cap : ℕ) {lt : MPCLocalTrace V}
    (hnh : ¬ (lt.cs.halted ∨ lt.cs.paused)) (hne : ¬ (lt.cs.S = ∅ ∨ lt.cs.T = ∅))
    (hnb : ¬ lt.cs.remBudget ≤ lt.cs.E_rem.card) :
    mpcLocalTraceStepPMF c ε n_cap lt = PMF.pure lt := by
  unfold mpcLocalTraceStepPMF; rw [ite_eq_right hnh, ite_eq_right hne, dite_eq_right hnb]

/-- Branch equation for `mpcLocalTraceStepPMF` when active with `remBudget < mpcBatchSize`. -/
theorem mpcLocalTraceStepPMF_of_lt_batch (c ε : ℝ) (n_cap : ℕ) {lt : MPCLocalTrace V}
    (hnh : ¬ (lt.cs.halted ∨ lt.cs.paused)) (hne : ¬ (lt.cs.S = ∅ ∨ lt.cs.T = ∅))
    (hbud : lt.cs.remBudget ≤ lt.cs.E_rem.card)
    (hlt : lt.cs.remBudget < mpcBatchSize n_cap (Fintype.card V) ε) :
    let cs := lt.cs
    mpcLocalTraceStepPMF c ε n_cap lt =
      (uniformSubsetPMF cs.E_rem cs.remBudget hbud).map fun U ↦
        let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
        { lt with
          cs :=
            { cs with
              E' := cs.E' ∪ E_add, E_rem := cs.E_rem \ U, remBudget := 0,
              peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
              paused := true }
          randSteps := lt.randSteps + 1 } := by
  unfold mpcLocalTraceStepPMF
  rw [ite_eq_right hnh, ite_eq_right hne, dite_eq_left hbud, dite_eq_left hlt]

/-- Branch equation for `mpcLocalTraceStepPMF` when active with
`mpcBatchSize ≤ remBudget ≤ E_rem.card`. -/
theorem mpcLocalTraceStepPMF_of_ge_batch (c ε : ℝ) (n_cap : ℕ) {lt : MPCLocalTrace V}
    (hnh : ¬ (lt.cs.halted ∨ lt.cs.paused)) (hne : ¬ (lt.cs.S = ∅ ∨ lt.cs.T = ∅))
    (hbud : lt.cs.remBudget ≤ lt.cs.E_rem.card)
    (hge : ¬ lt.cs.remBudget < mpcBatchSize n_cap (Fintype.card V) ε) :
    let cs := lt.cs
    let n := Fintype.card V
    let ξ := threshold n ε
    let n_A := mpcBatchSize n_cap n ε
    let hnA_le : n_A ≤ cs.E_rem.card := le_trans (le_of_not_gt hge) hbud
    mpcLocalTraceStepPMF c ε n_cap lt =
      (uniformSubsetPMF cs.E_rem n_A hnA_le).bind fun E_A ↦
        let E_A_rel := E_A.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
        let E_rem1 := cs.E_rem \ E_A
        let remB1 := cs.remBudget - n_A
        let E'_1 := cs.E' ∪ E_A_rel
        if hrem1 : remB1 ≤ E_rem1.card then
          if (E_A_rel.card : ℝ) < 2 * ξ then
            (uniformSubsetPMF E_rem1 remB1 hrem1).map fun U ↦
              let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
              { lt with
                cs :=
                  { cs with
                    E' := E'_1 ∪ E_add, E_rem := E_rem1 \ U, remBudget := 0,
                    peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                    paused := true }
                randSteps := lt.randSteps + 1 }
          else
            let s_est := (1 - ε) * ((E_A_rel.card : ℝ) / (n_A : ℝ)) * (cs.E_rem.card : ℝ) +
              (cs.E'.card : ℝ)
            let p_raw := (n_cap : ℝ) * ξ / ((1 - ε) * s_est)
            if hp : p_raw < 1 ∧ 0 ≤ p_raw then
              let p : I := ⟨p_raw, hp.2, hp.1.le⟩
              let n_est := Nat.floor (s_est - (E'_1.card : ℝ))
              let est := s_est / Real.sqrt ((cs.S.card : ℝ) * (cs.T.card : ℝ))
              let best := if est > cs.bestEst then (cs.S, cs.T, est)
                else (cs.bestS, cs.bestT, cs.bestEst)
              (bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
                (poissonBinomial (List.replicate n_est p)).bind fun x ↦
                  (uniformStreamPMF E_rem1).map fun s₁ ↦
                    if x ≤ ((s₁.take remB1).filter fun e ↦
                        decide (e ∈ cs.S ×ˢ cs.T)).length then
                      let sp := splitAfterCount (cs.S ×ˢ cs.T) x s₁
                      let H₂ := (sp.1.filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                      let H := H₁ ∪ H₂
                      let next := vsetsUpdate (digraphOfEdges H) c ε cs.S cs.T
                      let hist := appendHist lt.histLen lt.histS lt.histT next.1 next.2
                      { cs :=
                          { S := next.1, T := next.2, bestS := best.1, bestT := best.2.1,
                            bestEst := best.2.2,
                            E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
                            E_rem := sp.2.toFinset, remBudget := remB1 - sp.1.length,
                            peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                            paused := false, halted := false }
                        histLen := lt.histLen + 1, histS := hist.1, histT := hist.2,
                        localPeelCount := lt.localPeelCount + 1, randSteps := lt.randSteps + 1 }
                    else
                      let E_add := ((s₁.take remB1).filter fun e ↦
                        decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                      { lt with
                        cs :=
                          { cs with
                            E' := E'_1 ∪ E_add, E_rem := (s₁.drop remB1).toFinset, remBudget := 0,
                            peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                            paused := true }
                        randSteps := lt.randSteps + 1 }
            else
              (uniformSubsetPMF E_rem1 remB1 hrem1).map fun U ↦
                let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
                { lt with
                  cs :=
                    { cs with
                      E' := E'_1 ∪ E_add, E_rem := E_rem1 \ U, remBudget := 0,
                      peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                      paused := true }
                  randSteps := lt.randSteps + 1 }
        else PMF.pure lt := by
  unfold mpcLocalTraceStepPMF
  rw [ite_eq_right hnh, ite_eq_right hne, dite_eq_left hbud, dite_eq_right hge]

/-- Running `k` trace-augmented coupled local steps. -/
@[expose] noncomputable def mpcLocalTraceRunPMF (c ε : ℝ) (n_cap : ℕ) (lt₀ : MPCLocalTrace V) :
    ℕ → PMF (MPCLocalTrace V)
  | 0 => PMF.pure lt₀
  | k + 1 => (mpcLocalTraceRunPMF c ε n_cap lt₀ k).bind (mpcLocalTraceStepPMF c ε n_cap)

/-- Base step (`k = 0`) of `mpcLocalTraceRunPMF`. -/
@[simp]
theorem mpcLocalTraceRunPMF_zero (c ε : ℝ) (n_cap : ℕ) (lt₀ : MPCLocalTrace V) :
    mpcLocalTraceRunPMF c ε n_cap lt₀ 0 = PMF.pure lt₀ := rfl

/-- Recursive step (`k + 1`) of `mpcLocalTraceRunPMF`. -/
@[simp]
theorem mpcLocalTraceRunPMF_succ (c ε : ℝ) (n_cap : ℕ) (lt₀ : MPCLocalTrace V) (k : ℕ) :
    mpcLocalTraceRunPMF c ε n_cap lt₀ (k + 1) =
      (mpcLocalTraceRunPMF c ε n_cap lt₀ k).bind (mpcLocalTraceStepPMF c ε n_cap) := rfl

private theorem pmf_map_pure' {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  rw [PMF.map, PMF.pure_bind]; rfl

/-- Projecting `mpcLocalTraceStepPMF` to `.cs` recovers `mpcLocalCoupledStepPMF` identically. -/
theorem mpcLocalTraceStepPMF_map_cs (c ε : ℝ) (n_cap : ℕ) (lt : MPCLocalTrace V) :
    (mpcLocalTraceStepPMF c ε n_cap lt).map (·.cs) = mpcLocalCoupledStepPMF c ε n_cap lt.cs := by
  by_cases hh : lt.cs.halted ∨ lt.cs.paused
  · rw [mpcLocalTraceStepPMF_of_halted_or_paused c ε n_cap hh,
      mpcLocalCoupledStepPMF_of_halted_or_paused c ε n_cap hh, pmf_map_pure']
  · by_cases hemp : lt.cs.S = ∅ ∨ lt.cs.T = ∅
    · rw [mpcLocalTraceStepPMF_of_empty c ε n_cap hh hemp,
        mpcLocalCoupledStepPMF_of_empty c ε n_cap hh hemp, pmf_map_pure']
    · by_cases hbud : lt.cs.remBudget ≤ lt.cs.E_rem.card
      · by_cases hlt : lt.cs.remBudget < mpcBatchSize n_cap (Fintype.card V) ε
        · rw [mpcLocalTraceStepPMF_of_lt_batch c ε n_cap hh hemp hbud hlt,
            mpcLocalCoupledStepPMF_of_lt_batch c ε n_cap hh hemp hbud hlt, PMF.map_comp]; rfl
        · rw [mpcLocalTraceStepPMF_of_ge_batch c ε n_cap hh hemp hbud hlt,
            mpcLocalCoupledStepPMF_of_ge_batch c ε n_cap hh hemp hbud hlt, PMF.map_bind]
          congr 1; funext E_A
          by_cases hrem1 : lt.cs.remBudget - mpcBatchSize n_cap (Fintype.card V) ε ≤
              (lt.cs.E_rem \ E_A).card
          · rw [dite_eq_left hrem1, dite_eq_left hrem1]
            by_cases h2xi : ((E_A.filter fun e ↦ e.1 ∈ lt.cs.S ∧ e.2 ∈ lt.cs.T).card : ℝ) <
                2 * threshold (Fintype.card V) ε
            · simp only [h2xi, ↓reduceIte, PMF.map_comp]; rfl
            · simp only [h2xi, ↓reduceIte]
              set E_A_rel := E_A.filter fun e ↦ e.1 ∈ lt.cs.S ∧ e.2 ∈ lt.cs.T
              set s_est := (1 - ε) * ((E_A_rel.card : ℝ) /
                  (mpcBatchSize n_cap (Fintype.card V) ε : ℝ)) * (lt.cs.E_rem.card : ℝ) +
                  (lt.cs.E'.card : ℝ)
              set p_raw := (n_cap : ℝ) * threshold (Fintype.card V) ε / ((1 - ε) * s_est)
              by_cases hp : p_raw < 1 ∧ 0 ≤ p_raw
              · rw [dite_eq_left hp, dite_eq_left hp]
                simp only [PMF.map_bind, PMF.map_comp]
                congr 1; funext H₁; congr 1; funext x; congr 1; funext s₁
                simp only [Function.comp_apply]
                split_ifs <;> rfl
              · rw [dite_eq_right hp, dite_eq_right hp, PMF.map_comp]; rfl
          · rw [dite_eq_right hrem1, dite_eq_right hrem1, pmf_map_pure']
      · rw [mpcLocalTraceStepPMF_of_not_le c ε n_cap hh hemp hbud,
          mpcLocalCoupledStepPMF_of_not_le c ε n_cap hh hemp hbud, pmf_map_pure']

/-- Projecting `mpcLocalTraceRunPMF` to `.cs` recovers `mpcLocalCoupledRunPMF` identically. -/
theorem mpcLocalTraceRunPMF_map_cs (c ε : ℝ) (n_cap : ℕ) (lt₀ : MPCLocalTrace V) (k : ℕ) :
    (mpcLocalTraceRunPMF c ε n_cap lt₀ k).map (·.cs) =
      mpcLocalCoupledRunPMF c ε n_cap lt₀.cs k := by
  induction k with
  | zero => simp only [mpcLocalTraceRunPMF_zero, mpcLocalCoupledRunPMF_zero, pmf_map_pure']
  | succ k ih =>
    rw [mpcLocalTraceRunPMF_succ, mpcLocalCoupledRunPMF_succ, PMF.map_bind, ← ih, PMF.bind_map]
    congr 1; funext lt
    exact mpcLocalTraceStepPMF_map_cs c ε n_cap lt

/-- Intermediate pair `(Sm, Tm)` between `(S, T)` and `mpcTwoSidedExactPeel G c ε S T best`. -/
@[expose] noncomputable def twoSidedMid (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ)
    (S T : Finset V) (best : Finset V × Finset V) : Finset V × Finset V :=
  if h : 0 < c ∧ 0 < ε then
    let hex := (mpcTwoSidedExactPeel_spec G h.1 h.2 S T best).2.2.2.2
    (hex.choose, hex.choose_spec.choose)
  else (S, T)

omit [Fintype V] in
/-- Characterization of `twoSidedMid` when `0 < c` and `0 < ε`. -/
theorem twoSidedMid_eq_of_pos (G : Digraph V) [DecidableRel G.Adj] {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (S T : Finset V) (best : Finset V × Finset V) :
    let hex := (mpcTwoSidedExactPeel_spec G hc hε S T best).2.2.2.2
    twoSidedMid G c ε S T best = (hex.choose, hex.choose_spec.choose) := by
  unfold twoSidedMid; rw [dite_eq_left ⟨hc, hε⟩]

/-- Trace-augmented distributed MPC phase step mirroring `mpcPhaseStepPMF`. -/
@[expose] noncomputable def mpcPhaseTraceStepPMF (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) (c ε : ℝ) (fetchCap : ℕ) (tr : MPCTrace V) : PMF (MPCTrace V) :=
  let n := Fintype.card V
  let phaseRounds : ℕ := if useTwoSided then 13 else 5
  if tr.halted ∨ tr.S = ∅ ∨ tr.T = ∅ then
    PMF.pure { tr with halted := true, phaseCount := tr.phaseCount + 1 }
  else
    let pre := if useTwoSided then
        mpcTwoSidedExactPeel G c ε tr.S tr.T (tr.bestS, tr.bestT)
      else ((tr.S, tr.T), (tr.bestS, tr.bestT))
    let S₀ := pre.1.1
    let T₀ := pre.1.2
    let d_pre := density G pre.2.1 pre.2.2
    let best₀ := if useTwoSided ∧ d_pre > tr.bestEst then (pre.2.1, pre.2.2, d_pre)
      else (tr.bestS, tr.bestT, tr.bestEst)
    let mid := twoSidedMid G c ε tr.S tr.T (tr.bestS, tr.bestT)
    let h1 := appendHist tr.histLen tr.histS tr.histT mid.1 mid.2
    let h2 := appendHist (tr.histLen + 1) h1.1 h1.2 S₀ T₀
    let histLen₀ := if useTwoSided then tr.histLen + 2 else tr.histLen
    let histS₀ := if useTwoSided then h2.1 else tr.histS
    let histT₀ := if useTwoSided then h2.2 else tr.histT
    let E'₀ := tr.E'.filter fun e ↦ e.1 ∈ S₀ ∧ e.2 ∈ T₀
    let E_rel0 := tr.E_rel ∩ edgesBetween G S₀ T₀
    if S₀ = ∅ ∨ T₀ = ∅ then
      PMF.pure
        { S := S₀
          T := T₀
          bestS := best₀.1
          bestT := best₀.2.1
          bestEst := best₀.2.2
          E' := E'₀
          E_rel := E_rel0
          roundsUsed := tr.roundsUsed + (if useTwoSided then 8 else 0)
          peakLocalEdges := max tr.peakLocalEdges E'₀.card
          halted := true
          histLen := histLen₀
          histS := histS₀
          histT := histT₀
          localPeelCount := tr.localPeelCount
          randSteps := tr.randSteps
          phaseCount := tr.phaseCount + 1 }
    else if E_rel0.card ≤ 2 * fetchCap then
      let E'_fin := E'₀ ∪ E_rel0
      let sol := bestSubgraphWithin (digraphOfEdges E'_fin) S₀ T₀
      let d_sol := density (digraphOfEdges E'_fin) sol.1 sol.2
      let bestFin := if d_sol > best₀.2.2 then (sol.1, sol.2, d_sol) else best₀
      PMF.pure
        { S := S₀
          T := T₀
          bestS := bestFin.1
          bestT := bestFin.2.1
          bestEst := bestFin.2.2
          E' := E'_fin
          E_rel := ∅
          roundsUsed := tr.roundsUsed + phaseRounds
          peakLocalEdges := max tr.peakLocalEdges (E'₀.card + E_rel0.card)
          halted := true
          histLen := histLen₀
          histS := histS₀
          histT := histT₀
          localPeelCount := tr.localPeelCount
          randSteps := tr.randSteps
          phaseCount := tr.phaseCount + 1 }
    else
      let n_cap := if useTwoSided then S₀.card + T₀.card else n
      let lt₀ : MPCLocalTrace V :=
        { cs :=
            { S := S₀
              T := T₀
              bestS := best₀.1
              bestT := best₀.2.1
              bestEst := best₀.2.2
              E' := E'₀
              E_rem := E_rel0
              remBudget := fetchCap
              peakLocalEdges := max tr.peakLocalEdges (E'₀.card + fetchCap)
              paused := false
              halted := false }
          histLen := histLen₀
          histS := histS₀
          histT := histT₀
          localPeelCount := tr.localPeelCount
          randSteps := tr.randSteps }
      (mpcLocalTraceRunPMF c ε n_cap lt₀ (maxPeelSteps n ε)).bind fun lt ↦
        (uniformStreamPMF lt.cs.E_rem).map fun s ↦
          { S := lt.cs.S
            T := lt.cs.T
            bestS := lt.cs.bestS
            bestT := lt.cs.bestT
            bestEst := lt.cs.bestEst
            E' := lt.cs.E'
            E_rel := (s.drop lt.cs.remBudget).toFinset ∩ edgesBetween G lt.cs.S lt.cs.T
            roundsUsed := tr.roundsUsed + phaseRounds
            peakLocalEdges := lt.cs.peakLocalEdges
            halted := lt.cs.halted
            histLen := lt.histLen
            histS := lt.histS
            histT := lt.histT
            localPeelCount := lt.localPeelCount
            randSteps := lt.randSteps
            phaseCount := tr.phaseCount + 1 }

/-- Branch equation for `mpcPhaseTraceStepPMF` when `tr.halted ∨ tr.S = ∅ ∨ tr.T = ∅`. -/
theorem mpcPhaseTraceStepPMF_of_halted_or_empty (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) (c ε : ℝ) (fetchCap : ℕ) {tr : MPCTrace V}
    (hh : tr.halted ∨ tr.S = ∅ ∨ tr.T = ∅) :
    mpcPhaseTraceStepPMF G useTwoSided c ε fetchCap tr =
      PMF.pure { tr with halted := true, phaseCount := tr.phaseCount + 1 } := by
  unfold mpcPhaseTraceStepPMF; rw [ite_eq_left hh]

/-- Branch equation for `mpcPhaseTraceStepPMF` when active
(`¬ (tr.halted ∨ tr.S = ∅ ∨ tr.T = ∅)`). -/
theorem mpcPhaseTraceStepPMF_of_active (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) (c ε : ℝ) (fetchCap : ℕ) {tr : MPCTrace V}
    (hnh : ¬ (tr.halted ∨ tr.S = ∅ ∨ tr.T = ∅)) :
    let n := Fintype.card V
    let phaseRounds : ℕ := if useTwoSided then 13 else 5
    let pre := if useTwoSided then
      mpcTwoSidedExactPeel G c ε tr.S tr.T (tr.bestS, tr.bestT)
    else ((tr.S, tr.T), (tr.bestS, tr.bestT))
    let S₀ := pre.1.1
    let T₀ := pre.1.2
    let d_pre := density G pre.2.1 pre.2.2
    let best₀ := if useTwoSided ∧ d_pre > tr.bestEst then (pre.2.1, pre.2.2, d_pre)
      else (tr.bestS, tr.bestT, tr.bestEst)
    let mid := twoSidedMid G c ε tr.S tr.T (tr.bestS, tr.bestT)
    let h1 := appendHist tr.histLen tr.histS tr.histT mid.1 mid.2
    let h2 := appendHist (tr.histLen + 1) h1.1 h1.2 S₀ T₀
    let histLen₀ := if useTwoSided then tr.histLen + 2 else tr.histLen
    let histS₀ := if useTwoSided then h2.1 else tr.histS
    let histT₀ := if useTwoSided then h2.2 else tr.histT
    let E'₀ := tr.E'.filter fun e ↦ e.1 ∈ S₀ ∧ e.2 ∈ T₀
    let E_rel0 := tr.E_rel ∩ edgesBetween G S₀ T₀
    mpcPhaseTraceStepPMF G useTwoSided c ε fetchCap tr =
      if S₀ = ∅ ∨ T₀ = ∅ then
        PMF.pure
          { S := S₀, T := T₀, bestS := best₀.1, bestT := best₀.2.1, bestEst := best₀.2.2,
            E' := E'₀, E_rel := E_rel0,
            roundsUsed := tr.roundsUsed + (if useTwoSided then 8 else 0),
            peakLocalEdges := max tr.peakLocalEdges E'₀.card, halted := true,
            histLen := histLen₀, histS := histS₀, histT := histT₀,
            localPeelCount := tr.localPeelCount, randSteps := tr.randSteps,
            phaseCount := tr.phaseCount + 1 }
      else if E_rel0.card ≤ 2 * fetchCap then
        let E'_fin := E'₀ ∪ E_rel0
        let sol := bestSubgraphWithin (digraphOfEdges E'_fin) S₀ T₀
        let d_sol := density (digraphOfEdges E'_fin) sol.1 sol.2
        let bestFin := if d_sol > best₀.2.2 then (sol.1, sol.2, d_sol) else best₀
        PMF.pure
          { S := S₀, T := T₀, bestS := bestFin.1, bestT := bestFin.2.1, bestEst := bestFin.2.2,
            E' := E'_fin, E_rel := ∅, roundsUsed := tr.roundsUsed + phaseRounds,
            peakLocalEdges := max tr.peakLocalEdges (E'₀.card + E_rel0.card), halted := true,
            histLen := histLen₀, histS := histS₀, histT := histT₀,
            localPeelCount := tr.localPeelCount, randSteps := tr.randSteps,
            phaseCount := tr.phaseCount + 1 }
      else
        let n_cap := if useTwoSided then S₀.card + T₀.card else n
        let lt₀ : MPCLocalTrace V :=
          { cs :=
              { S := S₀, T := T₀, bestS := best₀.1, bestT := best₀.2.1, bestEst := best₀.2.2,
                E' := E'₀, E_rem := E_rel0, remBudget := fetchCap,
                peakLocalEdges := max tr.peakLocalEdges (E'₀.card + fetchCap),
                paused := false, halted := false }
            histLen := histLen₀, histS := histS₀, histT := histT₀,
            localPeelCount := tr.localPeelCount, randSteps := tr.randSteps }
        (mpcLocalTraceRunPMF c ε n_cap lt₀ (maxPeelSteps n ε)).bind fun lt ↦
          (uniformStreamPMF lt.cs.E_rem).map fun s ↦
            { S := lt.cs.S, T := lt.cs.T, bestS := lt.cs.bestS, bestT := lt.cs.bestT,
              bestEst := lt.cs.bestEst, E' := lt.cs.E',
              E_rel := (s.drop lt.cs.remBudget).toFinset ∩ edgesBetween G lt.cs.S lt.cs.T,
              roundsUsed := tr.roundsUsed + phaseRounds,
              peakLocalEdges := lt.cs.peakLocalEdges, halted := lt.cs.halted,
              histLen := lt.histLen, histS := lt.histS, histT := lt.histT,
              localPeelCount := lt.localPeelCount, randSteps := lt.randSteps,
              phaseCount := tr.phaseCount + 1 } := by
  unfold mpcPhaseTraceStepPMF; rw [ite_eq_right hnh]

/-- Running `R` trace-augmented distributed MPC phases from `mpcTraceInit G`. -/
@[expose] noncomputable def mpcTraceRunPMF (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) (c ε : ℝ) (fetchCap : ℕ) : ℕ → PMF (MPCTrace V)
  | 0 => PMF.pure (mpcTraceInit G)
  | R + 1 => (mpcTraceRunPMF G useTwoSided c ε fetchCap R).bind
      (mpcPhaseTraceStepPMF G useTwoSided c ε fetchCap)

/-- Base step (`R = 0`) of `mpcTraceRunPMF`. -/
@[simp]
theorem mpcTraceRunPMF_zero (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) (c ε : ℝ) (fetchCap : ℕ) :
    mpcTraceRunPMF G useTwoSided c ε fetchCap 0 = PMF.pure (mpcTraceInit G) := rfl

/-- Recursive step (`R + 1`) of `mpcTraceRunPMF`. -/
@[simp]
theorem mpcTraceRunPMF_succ (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) (c ε : ℝ) (fetchCap R : ℕ) :
    mpcTraceRunPMF G useTwoSided c ε fetchCap (R + 1) =
      (mpcTraceRunPMF G useTwoSided c ε fetchCap R).bind
        (mpcPhaseTraceStepPMF G useTwoSided c ε fetchCap) := rfl

/-- **Exact Phase Projection**: forgetting ghost trace fields maps `mpcPhaseTraceStepPMF`
identically to `mpcPhaseStepPMF` (via `mpcLocalStream_eq_coupled`). -/
theorem mpcPhaseTraceStepPMF_map_toState (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) (c ε : ℝ) (fetchCap : ℕ) (tr : MPCTrace V) :
    (mpcPhaseTraceStepPMF G useTwoSided c ε fetchCap tr).map (·.toState) =
      mpcPhaseStepPMF G useTwoSided c ε fetchCap tr.toState := by
  dsimp only [MPCTrace.toState]
  by_cases hh : tr.halted ∨ tr.S = ∅ ∨ tr.T = ∅
  · rw [mpcPhaseTraceStepPMF_of_halted_or_empty G useTwoSided c ε fetchCap hh,
      mpcPhaseStepPMF_of_halted_or_empty G useTwoSided c ε fetchCap hh, pmf_map_pure']
  · rw [mpcPhaseTraceStepPMF_of_active G useTwoSided c ε fetchCap hh,
      mpcPhaseStepPMF_of_active G useTwoSided c ε fetchCap hh]
    dsimp only
    set pre := if useTwoSided then mpcTwoSidedExactPeel G c ε tr.S tr.T (tr.bestS, tr.bestT)
      else ((tr.S, tr.T), (tr.bestS, tr.bestT))
    set S₀ := pre.1.1
    set T₀ := pre.1.2
    set E'₀ := tr.E'.filter fun e ↦ e.1 ∈ S₀ ∧ e.2 ∈ T₀
    set E_rel0 := tr.E_rel ∩ edgesBetween G S₀ T₀
    by_cases hemp : S₀ = ∅ ∨ T₀ = ∅
    · rw [ite_eq_left hemp, ite_eq_left hemp, pmf_map_pure']
    · rw [ite_eq_right hemp, ite_eq_right hemp]
      by_cases hsmall : E_rel0.card ≤ 2 * fetchCap
      · rw [ite_eq_left hsmall, dite_eq_left hsmall, pmf_map_pure']
      · rw [ite_eq_right hsmall, dite_eq_right hsmall]
        have hbud : fetchCap ≤ E_rel0.card := by omega
        set n_cap := if useTwoSided then S₀.card + T₀.card else Fintype.card V
        set phaseRounds := if useTwoSided then 13 else 5
        set d_pre := density G pre.2.1 pre.2.2
        set best₀ := if useTwoSided ∧ d_pre > tr.bestEst then (pre.2.1, pre.2.2, d_pre)
          else (tr.bestS, tr.bestT, tr.bestEst)
        set cs₀ : MPCCoupledState V :=
          { S := S₀
            T := T₀
            bestS := best₀.1
            bestT := best₀.2.1
            bestEst := best₀.2.2
            E' := E'₀
            E_rem := E_rel0
            remBudget := fetchCap
            peakLocalEdges := max tr.peakLocalEdges (E'₀.card + fetchCap)
            paused := false
            halted := false }
        let proj : MPCLocalState V × Finset (V × V) → MPCState V := fun p ↦
          { S := p.1.S
            T := p.1.T
            bestS := p.1.bestS
            bestT := p.1.bestT
            bestEst := p.1.bestEst
            E' := p.1.E'
            E_rel := p.2 ∩ edgesBetween G p.1.S p.1.T
            roundsUsed := tr.roundsUsed + phaseRounds
            peakLocalEdges := p.1.peakLocalEdges
            halted := p.1.halted }
        have hcoup := congrArg (PMF.map proj)
          (mpcLocalStream_eq_coupled c ε n_cap cs₀ hbud (maxPeelSteps (Fintype.card V) ε))
        rw [PMF.map_bind] at hcoup
        set lt₀ : MPCLocalTrace V :=
          { cs := cs₀
            histLen := if useTwoSided then tr.histLen + 2 else tr.histLen
            histS := if useTwoSided then (appendHist (tr.histLen + 1)
              (appendHist tr.histLen tr.histS tr.histT
                (twoSidedMid G c ε tr.S tr.T (tr.bestS, tr.bestT)).1
                (twoSidedMid G c ε tr.S tr.T (tr.bestS, tr.bestT)).2).1
              (appendHist tr.histLen tr.histS tr.histT
                (twoSidedMid G c ε tr.S tr.T (tr.bestS, tr.bestT)).1
                (twoSidedMid G c ε tr.S tr.T (tr.bestS, tr.bestT)).2).2 S₀ T₀).1 else tr.histS
            histT := if useTwoSided then (appendHist (tr.histLen + 1)
              (appendHist tr.histLen tr.histS tr.histT
                (twoSidedMid G c ε tr.S tr.T (tr.bestS, tr.bestT)).1
                (twoSidedMid G c ε tr.S tr.T (tr.bestS, tr.bestT)).2).1
              (appendHist tr.histLen tr.histS tr.histT
                (twoSidedMid G c ε tr.S tr.T (tr.bestS, tr.bestT)).1
                (twoSidedMid G c ε tr.S tr.T (tr.bestS, tr.bestT)).2).2 S₀ T₀).2 else tr.histT
            localPeelCount := tr.localPeelCount
            randSteps := tr.randSteps }
        have hlhs : ((mpcLocalTraceRunPMF c ε n_cap lt₀ (maxPeelSteps (Fintype.card V) ε)).bind
            fun lt ↦ (uniformStreamPMF lt.cs.E_rem).map fun s ↦
              ({ S := lt.cs.S
                 T := lt.cs.T
                 bestS := lt.cs.bestS
                 bestT := lt.cs.bestT
                 bestEst := lt.cs.bestEst
                 E' := lt.cs.E'
                 E_rel := (s.drop lt.cs.remBudget).toFinset ∩ edgesBetween G lt.cs.S lt.cs.T
                 roundsUsed := tr.roundsUsed + phaseRounds
                 peakLocalEdges := lt.cs.peakLocalEdges
                 halted := lt.cs.halted
                 histLen := lt.histLen
                 histS := lt.histS
                 histT := lt.histT
                 localPeelCount := lt.localPeelCount
                 randSteps := lt.randSteps
                 phaseCount := tr.phaseCount + 1 } : MPCTrace V)).map MPCTrace.toState =
            (mpcLocalCoupledRunPMF c ε n_cap cs₀ (maxPeelSteps (Fintype.card V) ε)).bind fun cs ↦
              ((uniformStreamPMF cs.E_rem).map fun s ↦
                (cs.toLocal (s.take cs.remBudget), (s.drop cs.remBudget).toFinset)).map proj := by
          have hmap_cs := mpcLocalTraceRunPMF_map_cs c ε n_cap lt₀ (maxPeelSteps (Fintype.card V) ε)
          rw [← hmap_cs, PMF.map_bind, PMF.bind_map]
          congr 1; funext lt
          dsimp only [Function.comp_apply]
          rw [PMF.map_comp, PMF.map_comp]; rfl
        refine hlhs.trans (hcoup.trans ?_)
        rw [PMF.map_bind]
        ext st
        rw [PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun X ↦ ?_
        by_cases hX : X ∈ (uniformSubsetPMF E_rel0 fetchCap hbud).support
        · have hXcard : X.card = fetchCap := ((mem_support_uniformSubsetPMF hbud).1 hX).2
          congr 1
          refine congrFun (congrArg DFunLike.coe ?_) st
          rw [PMF.map_bind]
          congr 1; funext s_X
          rw [PMF.map_comp]
          have hloc_eq : cs₀.toLocal s_X =
              { S := S₀, T := T₀, bestS := best₀.1, bestT := best₀.2.1, bestEst := best₀.2.2,
                E' := E'₀, s_cur := s_X,
                peakLocalEdges := max tr.peakLocalEdges (E'₀.card + X.card),
                paused := false, halted := false } :=
            MPCLocalState.ext rfl rfl rfl rfl rfl rfl rfl
              (by change max tr.peakLocalEdges (E'₀.card + fetchCap) = _; rw [hXcard]) rfl rfl
          rw [hloc_eq]; rfl
        · rw [(PMF.apply_eq_zero_iff _ _).2 hX, zero_mul, zero_mul]

/-- **Exact Run Projection**: projecting `mpcTraceRunPMF` onto `MPCState` yields `mpcRunPMF`. -/
theorem mpcTraceRunPMF_map_toState (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) (c ε : ℝ) (fetchCap R : ℕ) :
    (mpcTraceRunPMF G useTwoSided c ε fetchCap R).map (·.toState) =
      mpcRunPMF G useTwoSided c ε fetchCap R := by
  induction R with
  | zero =>
    rw [mpcTraceRunPMF_zero, mpcRunPMF_zero, pmf_map_pure']; rfl
  | succ R ih =>
    rw [mpcTraceRunPMF_succ, mpcRunPMF_succ, PMF.map_bind, ← ih, PMF.bind_map]
    congr 1; funext tr
    exact mpcPhaseTraceStepPMF_map_toState G useTwoSided c ε fetchCap tr

end MPCTraceDefs

section GoodMPCInvariants

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unified good-trace invariant for the distributed MPC phase algorithm (`main.tex:669-768`)
after `r` phases. -/
@[expose] def GoodMPCTrace (G : Digraph V) [DecidableRel G.Adj] (useTwoSided : Bool)
    (c ε : ℝ) (fetchCap : ℕ) (edgeBound : ℕ → ℝ) (r : ℕ) (tr : MPCTrace V) : Prop :=
  let n := Fintype.card V
  let ξ := threshold n ε
  tr.phaseCount = r ∧
  tr.histS 0 = Finset.univ ∧ tr.histT 0 = Finset.univ ∧
  tr.histS tr.histLen = tr.S ∧ tr.histT tr.histLen = tr.T ∧
  (∀ t < tr.histLen, tr.histS (t + 1) ⊆ tr.histS t ∧ tr.histT (t + 1) ⊆ tr.histT t) ∧
  (tr.localPeelCount = 0 ∨
    ((tr.S.card * tr.T.card : ℕ) : ℝ) < (n : ℝ) ^ 2 / (1 + ε) ^ tr.localPeelCount) ∧
  tr.randSteps ≤ tr.localPeelCount + r ∧
  tr.E' ⊆ edgesBetween G tr.S tr.T ∧
  tr.E_rel ⊆ edgesBetween G tr.S tr.T ∧
  Disjoint tr.E' tr.E_rel ∧
  (tr.halted = false → tr.E' ∪ tr.E_rel = edgesBetween G tr.S tr.T) ∧
  0 ≤ tr.bestEst ∧
  tr.bestEst ≤ density G tr.bestS tr.bestT ∧
  (tr.halted = true → maxDensityWithin G tr.S tr.T ≤ tr.bestEst) ∧
  (∀ t < tr.histLen,
    (tr.histT (t + 1) = tr.histT t ∧
      ∀ u ∈ tr.histS t, u ∉ tr.histS (t + 1) →
        Real.sqrt c * (outDegIn G u (tr.histT t) : ℝ) ≤
          ((1 + ε) ^ 5 / (1 - ε) ^ 3) * tr.bestEst) ∨
    (tr.histS (t + 1) = tr.histS t ∧
      ∀ v ∈ tr.histT t, v ∉ tr.histT (t + 1) →
        (1 / Real.sqrt c) * (inDegIn G (tr.histS t) v : ℝ) ≤
          ((1 + ε) ^ 5 / (1 - ε) ^ 3) * tr.bestEst)) ∧
  (tr.halted = false →
    (tr.E'.card : ℝ) ≤ (tr.randSteps : ℝ) * (12 * (n : ℝ) * ξ / (1 - ε) ^ 2)) ∧
  tr.peakLocalEdges ≤ 3 * fetchCap ∧
  tr.roundsUsed ≤ (if useTwoSided then 13 else 5) * r ∧
  (tr.halted = false → ((tr.E_rel.card : ℝ) ≤ edgeBound r ∨ tr.E_rel.card ≤ 2 * fetchCap)) ∧
  (useTwoSided = true → tr.halted = false →
    ((tr.S.card + tr.T.card : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (1 + ε) ^ r)

/-- Phase-local good-trace invariant during Machine 0's coupled local Algorithm 4 execution at
local step `t` inside phase `r`. -/
@[expose] def GoodMPCLocalTrace (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ)
    (fetchCap n_cap L remOther r : ℕ) (E_rel0 : Finset (V × V)) (targetM : ℝ) (t : ℕ)
    (lt : MPCLocalTrace V) : Prop :=
  let n := Fintype.card V
  let ξ := threshold n ε
  let n_A := mpcBatchSize n_cap n ε
  lt.histS 0 = Finset.univ ∧ lt.histT 0 = Finset.univ ∧
  lt.histS lt.histLen = lt.cs.S ∧ lt.histT lt.histLen = lt.cs.T ∧
  (∀ j < lt.histLen, lt.histS (j + 1) ⊆ lt.histS j ∧ lt.histT (j + 1) ⊆ lt.histT j) ∧
  (lt.localPeelCount = 0 ∨
    ((lt.cs.S.card * lt.cs.T.card : ℕ) : ℝ) < (n : ℝ) ^ 2 / (1 + ε) ^ lt.localPeelCount) ∧
  lt.randSteps ≤ lt.localPeelCount + r + (if lt.cs.paused then 1 else 0) ∧
  lt.cs.remBudget ≤ lt.cs.E_rem.card ∧
  lt.cs.E_rem.card - lt.cs.remBudget = remOther ∧
  lt.cs.E_rem ⊆ E_rel0 ∧
  lt.cs.S.card ≤ n_cap ∧ lt.cs.T.card ≤ n_cap ∧
  lt.cs.E' ⊆ edgesBetween G lt.cs.S lt.cs.T ∧
  Disjoint lt.cs.E' lt.cs.E_rem ∧
  lt.cs.E' ∪ (lt.cs.E_rem ∩ edgesBetween G lt.cs.S lt.cs.T) = edgesBetween G lt.cs.S lt.cs.T ∧
  0 ≤ lt.cs.bestEst ∧
  lt.cs.bestEst ≤ density G lt.cs.bestS lt.cs.bestT ∧
  (lt.cs.halted = true → lt.cs.S = ∅ ∨ lt.cs.T = ∅) ∧
  (lt.cs.paused = true → lt.cs.remBudget = 0) ∧
  (∀ j < lt.histLen,
    (lt.histT (j + 1) = lt.histT j ∧
      ∀ u ∈ lt.histS j, u ∉ lt.histS (j + 1) →
        Real.sqrt c * (outDegIn G u (lt.histT j) : ℝ) ≤
          ((1 + ε) ^ 5 / (1 - ε) ^ 3) * lt.cs.bestEst) ∨
    (lt.histS (j + 1) = lt.histS j ∧
      ∀ v ∈ lt.histT j, v ∉ lt.histT (j + 1) →
        (1 / Real.sqrt c) * (inDegIn G (lt.histS j) v : ℝ) ≤
          ((1 + ε) ^ 5 / (1 - ε) ^ 3) * lt.cs.bestEst)) ∧
  (lt.cs.E'.card : ℝ) ≤ (lt.randSteps : ℝ) * (12 * (n : ℝ) * ξ / (1 - ε) ^ 2) ∧
  lt.cs.peakLocalEdges ≤ 3 * fetchCap ∧
  (((lt.cs.E_rem ∩ edgesBetween G lt.cs.S lt.cs.T).card : ℝ) ≤ targetM ∨
    (lt.cs.paused = false ∧ fetchCap - t * (n_A + L) ≤ lt.cs.remBudget)) ∧
  (lt.cs.paused = false → lt.cs.halted = false → lt.cs.S.Nonempty → lt.cs.T.Nonempty →
    t ≤ lt.localPeelCount)

/-- Initial trace `mpcTraceInit G` satisfies `GoodMPCTrace` at phase `0`. -/
theorem goodMPCTrace_init (G : Digraph V) [DecidableRel G.Adj] (useTwoSided : Bool)
    {c ε : ℝ} {fetchCap : ℕ} {edgeBound : ℕ → ℝ}
    (he0 : ((Fintype.card V : ℕ) : ℝ) ^ 2 ≤ edgeBound 0) :
    GoodMPCTrace G useTwoSided c ε fetchCap edgeBound 0 (mpcTraceInit G) := by
  have hE_eq : edgesBetween G (Finset.univ : Finset V) Finset.univ = edgeFinset G := by
    ext ⟨u, v⟩; simp [mem_edgesBetween, mem_edgeFinset]
  have hcard_le : ((edgeFinset G).card : ℝ) ≤ ((Fintype.card V : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast card_edgeFinset_le_sq G
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ ht ↦ by simp [mpcTraceInit] at ht, Or.inl rfl,
    Nat.zero_le _, Finset.empty_subset _, by dsimp only [mpcTraceInit]; rw [hE_eq],
    Finset.disjoint_empty_left _, fun _ ↦ by simp [mpcTraceInit, hE_eq], le_rfl,
    density_nonneg G _ _, fun h ↦ by simp [mpcTraceInit] at h,
    fun _ ht ↦ by simp [mpcTraceInit] at ht, fun _ ↦ by simp [mpcTraceInit], Nat.zero_le _,
    by simp [mpcTraceInit], fun _ ↦ Or.inl (hcard_le.trans he0), fun _ _ ↦ by
      simp only [mpcTraceInit, Finset.card_univ, pow_zero, div_one, Nat.cast_add]
      linarith⟩

/-- **Deterministic Extraction (`GoodMPCTrace` → Approximation + Memory + Rounds)**:
any halted good trace at phase `R` yields the exact `2 ((1+ε)⁵/(1-ε)³) √δ` density approximation
for every `(St, Tt)` within aspect-ratio factor `δ ≥ 1` of `c`, together with `peakLocalEdges ≤
3 * fetchCap` and `roundsUsed ≤ (if useTwoSided then 13 else 5) * R`. -/
theorem goodMPCTrace_implies_bounds (G : Digraph V) [DecidableRel G.Adj] (useTwoSided : Bool)
    {c ε : ℝ} {fetchCap R : ℕ} {edgeBound : ℕ → ℝ} {tr : MPCTrace V}
    (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hgood : GoodMPCTrace G useTwoSided c ε fetchCap edgeBound R tr)
    (hhalted : tr.halted = true) :
    0 ≤ tr.bestEst ∧
    tr.bestEst ≤ density G tr.bestS tr.bestT ∧
    (∀ {δ : ℝ}, 1 ≤ δ → ∀ St Tt : Finset V, St.Nonempty → Tt.Nonempty →
      c / δ ≤ (St.card : ℝ) / (Tt.card : ℝ) →
      (St.card : ℝ) / (Tt.card : ℝ) ≤ c * δ →
      density G St Tt ≤
        2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt δ * tr.bestEst) ∧
    tr.peakLocalEdges ≤ 3 * fetchCap ∧
    tr.roundsUsed ≤ (if useTwoSided then 13 else 5) * R := by
  rcases hgood with ⟨_, h0S, h0T, hEndS, hEndT, hsub, _, _, _, _, _, _,
    hbest0, hbest_le, hmax_end, hdeg, _, hpeak, hrounds, _, _⟩
  refine ⟨hbest0, hbest_le, ?_, hpeak, hrounds⟩
  intro δ hδ St Tt hSt hTt hc_lo hc_hi
  have h1ε : 0 < 1 - ε := by linarith
  have hγ_ge1 : (1 : ℝ) ≤ (1 + ε) ^ 5 / (1 - ε) ^ 3 := by
    rw [one_le_div (pow_pos h1ε 3)]
    have h1 : (1 - ε) ^ 3 ≤ 1 := pow_le_one₀ h1ε.le (by linarith)
    have h2 : (1 : ℝ) ≤ (1 + ε) ^ 5 := one_le_pow₀ (by linarith)
    linarith
  have hmax_le : maxDensityWithin G (tr.histS tr.histLen) (tr.histT tr.histLen) ≤
      ((1 + ε) ^ 5 / (1 - ε) ^ 3) * tr.bestEst := by
    rw [hEndS, hEndT]
    calc maxDensityWithin G tr.S tr.T ≤ tr.bestEst := hmax_end hhalted
      _ = 1 * tr.bestEst := (one_mul _).symm
      _ ≤ ((1 + ε) ^ 5 / (1 - ε) ^ 3) * tr.bestEst :=
          mul_le_mul_of_nonneg_right hγ_ge1 hbest0
  exact peeling_trace_approx G hc hδ (zero_le_one.trans hγ_ge1) hbest0 tr.histLen tr.histS tr.histT
    h0S h0T (fun t ht ↦ (hsub t ht).1) (fun t ht ↦ (hsub t ht).2)
    hdeg hmax_le hSt hTt hc_lo (hc_hi.trans_eq (mul_comm c δ))

end GoodMPCInvariants

/-- If `maxPeelSteps n ε ≤ k` and `|S| · |T| < n² / (1 + ε)^k`, then `S = ∅ ∨ T = ∅`. -/
theorem empty_of_prod_lt_pow {V : Type*} [Fintype V] {S T : Finset V} {ε : ℝ} {k : ℕ}
    (hε0 : 0 < ε) (hk : maxPeelSteps (Fintype.card V) ε ≤ k)
    (hlt : ((S.card * T.card : ℕ) : ℝ) <
      ((Fintype.card V : ℕ) : ℝ) ^ 2 / (1 + ε) ^ k) :
    S = ∅ ∨ T = ∅ := by
  by_contra hne
  push Not at hne
  have hSne : S.Nonempty := hne.1
  have hTne : T.Nonempty := hne.2
  have hn_pos : 0 < Fintype.card V := hSne.card_pos.trans_le (Finset.card_le_univ S)
  have h1p : (1 : ℝ) < 1 + ε := by linarith
  have h1p_pos : (0 : ℝ) < 1 + ε := by linarith
  have hge1 : (1 : ℝ) ≤ ((S.card * T.card : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hSne.card_pos hTne.card_pos
  have hlog_lt : 2 * Real.logb (1 + ε) (Fintype.card V : ℝ) < (k : ℝ) :=
    (two_mul_logb_lt_maxPeelSteps (Fintype.card V) ε).trans_le (Nat.cast_le.2 hk)
  have hpow : ((Fintype.card V : ℕ) : ℝ) ^ 2 < (1 + ε) ^ k := by
    have h1 : ((Fintype.card V : ℕ) : ℝ) ^ 2 =
        (1 + ε) ^ (2 * Real.logb (1 + ε) (Fintype.card V : ℝ)) := by
      rw [mul_comm, Real.rpow_mul h1p_pos.le,
        Real.rpow_logb h1p_pos h1p.ne' (Nat.cast_pos.2 hn_pos), Real.rpow_two]
    rw [h1, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt h1p hlog_lt
  have hdiv_lt : ((Fintype.card V : ℕ) : ℝ) ^ 2 / (1 + ε) ^ k < 1 :=
    (div_lt_one (pow_pos h1p_pos k)).2 hpow
  linarith

end Papers.arxiv_2311_10924

end
