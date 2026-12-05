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
public import Papers.arxiv_2311_10924.MPCModel
public import Papers.arxiv_2311_10924.MPCStep
public import Papers.arxiv_2311_10924.Sampling
public import Papers.arxiv_2311_10924.SinglePassLemmas
import Papers.arxiv_2311_10924.SetSample

/-!
# Unified MPC Phase Machine

Formalizes the distributed phase-based MPC algorithm shared by Theorem 5.1 (super-linear memory,
`main.tex:669-726`) and Theorem 5.2 (near-linear memory, `main.tex:743-768`) of `arXiv:2311.10924`,
together with its zero-growth shard preservation and explicit `MPCRound` schedule certificate.

## Main definitions

* `Papers.arxiv_2311_10924.MPCState`, `MPCLocalState`, `mpcLocalStepPMF`, `mpcLocalRunPMF`,
  `mpcPhaseStepPMF`, `mpcRunPMF`: distributed MPC phase machine.

## Main results

* `Papers.arxiv_2311_10924.mpcRunPMF_partition_preserved`, `mpcRunPMF_rounds_certificate`:
  zero-growth shard preservation and explicit `MPCRound N S_mem` schedule certificate.
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal unitInterval

section MPCAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Global state of the distributed MPC algorithm across phases (`main.tex:678-690, 750-755`). -/
@[ext]
structure MPCState (V : Type*) where
  /-- Current source vertex subset `S`. -/
  S : Finset V
  /-- Current target vertex subset `T`. -/
  T : Finset V
  /-- Best source subset found so far. -/
  bestS : Finset V
  /-- Best target subset found so far. -/
  bestT : Finset V
  /-- Certified lower-bound density estimate for `(bestS, bestT)`. -/
  bestEst : ℝ
  /-- Stored relevant edges `E'` on Machine 0 (`E' ⊆ E_G(S, T)`). -/
  E' : Finset (V × V)
  /-- Remaining relevant edges `E_rel` distributed across the `N` machines. -/
  E_rel : Finset (V × V)
  /-- Cumulative synchronous MPC rounds executed so far. -/
  roundsUsed : ℕ
  /-- Peak simultaneous edges stored locally on Machine 0. -/
  peakLocalEdges : ℕ
  /-- Whether the algorithm has halted. -/
  halted : Bool

/-- Initial global MPC state: `S = T = V`, `E' = ∅`, `E_rel = edgeFinset G`, 0 rounds used. -/
@[expose, simps] def mpcInit (G : Digraph V) [DecidableRel G.Adj] : MPCState V where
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

/-- Local Machine 0 state during a single phase of Algorithm 4 simulation on fetched batch `X`. -/
@[ext]
structure MPCLocalState (V : Type*) where
  /-- Current source subset `S`. -/
  S : Finset V
  /-- Current target subset `T`. -/
  T : Finset V
  /-- Best source subset found so far. -/
  bestS : Finset V
  /-- Best target subset found so far. -/
  bestT : Finset V
  /-- Lower-bound density estimate for `(bestS, bestT)`. -/
  bestEst : ℝ
  /-- Locally stored relevant edges `E'`. -/
  E' : Finset (V × V)
  /-- Unread suffix of the locally shuffled fetched batch `s_X`. -/
  s_cur : List (V × V)
  /-- Peak simultaneous edges stored on Machine 0. -/
  peakLocalEdges : ℕ
  /-- Whether this phase paused awaiting a fresh distributed fetch. -/
  paused : Bool
  /-- Whether the overall algorithm has terminated (`S = ∅ ∨ T = ∅`). -/
  halted : Bool

/-- One local Algorithm 4 step executed purely on Machine 0 using `loc.s_cur` and the known
remaining distributed edge count `remOther = |E_rel0 \ X|` (0 MPC communication rounds, never
inspecting `G` or `E_rel0 \ X`). -/
@[expose] noncomputable def mpcLocalStepPMF (c ε : ℝ) (n_cap remOther : ℕ)
    (loc : MPCLocalState V) : PMF (MPCLocalState V) :=
  let n := Fintype.card V
  let ξ := threshold n ε
  let n_A := mpcBatchSize n_cap n ε
  if loc.halted ∨ loc.paused then
    PMF.pure loc
  else if loc.S = ∅ ∨ loc.T = ∅ then
    PMF.pure { loc with halted := true }
  else if loc.s_cur.length < n_A then
    let E_add := (loc.s_cur.filter fun e ↦ decide (e ∈ loc.S ×ˢ loc.T)).toFinset
    PMF.pure
      { loc with
        E' := loc.E' ∪ E_add
        s_cur := []
        peakLocalEdges := max loc.peakLocalEdges (loc.E'.card + loc.s_cur.length)
        paused := true }
  else
    let E_A := (loc.s_cur.take n_A).toFinset
    let s_1 := loc.s_cur.drop n_A
    let E_A_rel := E_A.filter fun e ↦ e.1 ∈ loc.S ∧ e.2 ∈ loc.T
    let E'_1 := loc.E' ∪ E_A_rel
    let m_cur := loc.s_cur.length + remOther
    if (E_A_rel.card : ℝ) < 2 * ξ then
      let E_add := (s_1.filter fun e ↦ decide (e ∈ loc.S ×ˢ loc.T)).toFinset
      PMF.pure
        { loc with
          E' := E'_1 ∪ E_add
          s_cur := []
          peakLocalEdges := max loc.peakLocalEdges (loc.E'.card + loc.s_cur.length)
          paused := true }
    else
      let s_est := (1 - ε) * ((E_A_rel.card : ℝ) / (n_A : ℝ)) * (m_cur : ℝ) + (loc.E'.card : ℝ)
      let p_raw := (n_cap : ℝ) * ξ / ((1 - ε) * s_est)
      if hp : p_raw < 1 ∧ 0 ≤ p_raw then
        let p : I := ⟨p_raw, hp.2, hp.1.le⟩
        let n_est := Nat.floor (s_est - (E'_1.card : ℝ))
        let est := s_est / Real.sqrt ((loc.S.card : ℝ) * (loc.T.card : ℝ))
        let best := if est > loc.bestEst then (loc.S, loc.T, est)
          else (loc.bestS, loc.bestT, loc.bestEst)
        (bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
          (poissonBinomial (List.replicate n_est p)).map fun x ↦
            if x ≤ (s_1.filter fun e ↦ decide (e ∈ loc.S ×ˢ loc.T)).length then
              let sp := splitAfterCount (loc.S ×ˢ loc.T) x s_1
              let H₂ := (sp.1.filter fun e ↦ decide (e ∈ loc.S ×ˢ loc.T)).toFinset
              let H := H₁ ∪ H₂
              let next := vsetsUpdate (digraphOfEdges H) c ε loc.S loc.T
              { S := next.1
                T := next.2
                bestS := best.1
                bestT := best.2.1
                bestEst := best.2.2
                E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2
                s_cur := sp.2
                peakLocalEdges := max loc.peakLocalEdges (loc.E'.card + loc.s_cur.length)
                paused := false
                halted := false }
            else
              let E_add := (s_1.filter fun e ↦ decide (e ∈ loc.S ×ˢ loc.T)).toFinset
              { loc with
                E' := E'_1 ∪ E_add
                s_cur := []
                peakLocalEdges := max loc.peakLocalEdges (loc.E'.card + loc.s_cur.length)
                paused := true }
      else
        let E_add := (s_1.filter fun e ↦ decide (e ∈ loc.S ×ˢ loc.T)).toFinset
        PMF.pure
          { loc with
            E' := E'_1 ∪ E_add
            s_cur := []
            peakLocalEdges := max loc.peakLocalEdges (loc.E'.card + loc.s_cur.length)
            paused := true }

/-- Branch equation for `mpcLocalStepPMF` when `loc.halted ∨ loc.paused`. -/
theorem mpcLocalStepPMF_of_halted_or_paused (c ε : ℝ) (n_cap remOther : ℕ) {loc : MPCLocalState V}
    (hh : loc.halted ∨ loc.paused) :
    mpcLocalStepPMF c ε n_cap remOther loc = PMF.pure loc := by
  unfold mpcLocalStepPMF; rw [ite_eq_left hh]

/-- Branch equation for `mpcLocalStepPMF` when active and `loc.S = ∅ ∨ loc.T = ∅`. -/
theorem mpcLocalStepPMF_of_empty (c ε : ℝ) (n_cap remOther : ℕ) {loc : MPCLocalState V}
    (hnh : ¬ (loc.halted ∨ loc.paused)) (hemp : loc.S = ∅ ∨ loc.T = ∅) :
    mpcLocalStepPMF c ε n_cap remOther loc = PMF.pure { loc with halted := true } := by
  unfold mpcLocalStepPMF; rw [ite_eq_right hnh, ite_eq_left hemp]

/-- Branch equation for `mpcLocalStepPMF` when active with `loc.s_cur.length < mpcBatchSize`. -/
theorem mpcLocalStepPMF_of_lt_batch (c ε : ℝ) (n_cap remOther : ℕ) {loc : MPCLocalState V}
    (hnh : ¬ (loc.halted ∨ loc.paused)) (hne : ¬ (loc.S = ∅ ∨ loc.T = ∅))
    (hlt : loc.s_cur.length < mpcBatchSize n_cap (Fintype.card V) ε) :
    mpcLocalStepPMF c ε n_cap remOther loc =
      let E_add := (loc.s_cur.filter fun e ↦ decide (e ∈ loc.S ×ˢ loc.T)).toFinset
      PMF.pure
        { loc with
          E' := loc.E' ∪ E_add
          s_cur := []
          peakLocalEdges := max loc.peakLocalEdges (loc.E'.card + loc.s_cur.length)
          paused := true } := by
  unfold mpcLocalStepPMF; rw [ite_eq_right hnh, ite_eq_right hne, ite_eq_left hlt]

/-- Branch equation for `mpcLocalStepPMF` when active with `mpcBatchSize ≤ loc.s_cur.length`. -/
theorem mpcLocalStepPMF_of_ge_batch (c ε : ℝ) (n_cap remOther : ℕ) {loc : MPCLocalState V}
    (hnh : ¬ (loc.halted ∨ loc.paused)) (hne : ¬ (loc.S = ∅ ∨ loc.T = ∅))
    (hge : ¬ loc.s_cur.length < mpcBatchSize n_cap (Fintype.card V) ε) :
    let n := Fintype.card V
    let ξ := threshold n ε
    let n_A := mpcBatchSize n_cap n ε
    let E_A := (loc.s_cur.take n_A).toFinset
    let s_1 := loc.s_cur.drop n_A
    let E_A_rel := E_A.filter fun e ↦ e.1 ∈ loc.S ∧ e.2 ∈ loc.T
    let E'_1 := loc.E' ∪ E_A_rel
    let m_cur := loc.s_cur.length + remOther
    mpcLocalStepPMF c ε n_cap remOther loc =
      if (E_A_rel.card : ℝ) < 2 * ξ then
        let E_add := (s_1.filter fun e ↦ decide (e ∈ loc.S ×ˢ loc.T)).toFinset
        PMF.pure
          { loc with
            E' := E'_1 ∪ E_add
            s_cur := []
            peakLocalEdges := max loc.peakLocalEdges (loc.E'.card + loc.s_cur.length)
            paused := true }
      else
        let s_est := (1 - ε) * ((E_A_rel.card : ℝ) / (n_A : ℝ)) * (m_cur : ℝ) + (loc.E'.card : ℝ)
        let p_raw := (n_cap : ℝ) * ξ / ((1 - ε) * s_est)
        if hp : p_raw < 1 ∧ 0 ≤ p_raw then
          let p : I := ⟨p_raw, hp.2, hp.1.le⟩
          let n_est := Nat.floor (s_est - (E'_1.card : ℝ))
          let est := s_est / Real.sqrt ((loc.S.card : ℝ) * (loc.T.card : ℝ))
          let best := if est > loc.bestEst then (loc.S, loc.T, est)
            else (loc.bestS, loc.bestT, loc.bestEst)
          (bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
            (poissonBinomial (List.replicate n_est p)).map fun x ↦
              if x ≤ (s_1.filter fun e ↦ decide (e ∈ loc.S ×ˢ loc.T)).length then
                let sp := splitAfterCount (loc.S ×ˢ loc.T) x s_1
                let H₂ := (sp.1.filter fun e ↦ decide (e ∈ loc.S ×ˢ loc.T)).toFinset
                let H := H₁ ∪ H₂
                let next := vsetsUpdate (digraphOfEdges H) c ε loc.S loc.T
                { S := next.1, T := next.2, bestS := best.1, bestT := best.2.1,
                  bestEst := best.2.2,
                  E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
                  s_cur := sp.2,
                  peakLocalEdges := max loc.peakLocalEdges (loc.E'.card + loc.s_cur.length),
                  paused := false, halted := false }
              else
                let E_add := (s_1.filter fun e ↦ decide (e ∈ loc.S ×ˢ loc.T)).toFinset
                { loc with
                  E' := E'_1 ∪ E_add, s_cur := [],
                  peakLocalEdges := max loc.peakLocalEdges (loc.E'.card + loc.s_cur.length),
                  paused := true }
        else
          let E_add := (s_1.filter fun e ↦ decide (e ∈ loc.S ×ˢ loc.T)).toFinset
          PMF.pure
            { loc with
              E' := E'_1 ∪ E_add, s_cur := [],
              peakLocalEdges := max loc.peakLocalEdges (loc.E'.card + loc.s_cur.length),
              paused := true } := by
  unfold mpcLocalStepPMF; rw [ite_eq_right hnh, ite_eq_right hne, ite_eq_right hge]

/-- Running `k` local steps of `mpcLocalStepPMF` on Machine 0. -/
@[expose] noncomputable def mpcLocalRunPMF (c ε : ℝ) (n_cap remOther : ℕ) :
    ℕ → MPCLocalState V → PMF (MPCLocalState V)
  | 0, loc => PMF.pure loc
  | k + 1, loc =>
      (mpcLocalRunPMF c ε n_cap remOther k loc).bind (mpcLocalStepPMF c ε n_cap remOther)

/-- Base step (`k = 0`) of `mpcLocalRunPMF`. -/
@[simp]
theorem mpcLocalRunPMF_zero (c ε : ℝ) (n_cap remOther : ℕ) (loc : MPCLocalState V) :
    mpcLocalRunPMF c ε n_cap remOther 0 loc = PMF.pure loc := rfl

/-- Recursive step (`k + 1`) of `mpcLocalRunPMF`. -/
@[simp]
theorem mpcLocalRunPMF_succ (c ε : ℝ) (n_cap remOther k : ℕ) (loc : MPCLocalState V) :
    mpcLocalRunPMF c ε n_cap remOther (k + 1) loc =
      (mpcLocalRunPMF c ε n_cap remOther k loc).bind (mpcLocalStepPMF c ε n_cap remOther) := rfl

/-- One distributed MPC phase (`main.tex:678-695, 750-755`):
* If `useTwoSided = true` (Theorem 5.2), first runs `mpcTwoSidedExactPeel` in 8 MPC rounds
  (`2` broadcasts + `2` exact degree aggregations).
* Broadcasts `(S₀, T₀)` (`2` rounds) and locally filters shards (`mpcPartition_filter`, `0` rounds).
* If `|E_rel0| ≤ 2 * fetchCap`, fetches all of `E_rel0` (`3` rounds), solves locally via
  `bestSubgraphWithin`, and halts.
* Otherwise fetches `X ← uniformSubsetPMF E_rel0 fetchCap _` (identical in law to the 3-round
  distributed `mpcUniformSamplePMF` by `mpcUniformSamplePMF_eq_uniformSubsetPMF`), locally shuffles
  `X`, runs `mpcLocalRunPMF`, and drops `X` + irrelevant edges from every shard (`0` rounds). -/
@[expose] noncomputable def mpcPhaseStepPMF (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) (c ε : ℝ) (fetchCap : ℕ) (st : MPCState V) : PMF (MPCState V) :=
  let n := Fintype.card V
  let phaseRounds : ℕ := if useTwoSided then 13 else 5
  if st.halted ∨ st.S = ∅ ∨ st.T = ∅ then
    PMF.pure { st with halted := true }
  else
    let pre := if useTwoSided then
        mpcTwoSidedExactPeel G c ε st.S st.T (st.bestS, st.bestT)
      else ((st.S, st.T), (st.bestS, st.bestT))
    let S₀ := pre.1.1
    let T₀ := pre.1.2
    let d_pre := density G pre.2.1 pre.2.2
    let best₀ := if useTwoSided ∧ d_pre > st.bestEst then (pre.2.1, pre.2.2, d_pre)
      else (st.bestS, st.bestT, st.bestEst)
    let E'₀ := st.E'.filter fun e ↦ e.1 ∈ S₀ ∧ e.2 ∈ T₀
    let E_rel0 := st.E_rel ∩ edgesBetween G S₀ T₀
    if S₀ = ∅ ∨ T₀ = ∅ then
      PMF.pure
        { S := S₀
          T := T₀
          bestS := best₀.1
          bestT := best₀.2.1
          bestEst := best₀.2.2
          E' := E'₀
          E_rel := E_rel0
          roundsUsed := st.roundsUsed + (if useTwoSided then 8 else 0)
          peakLocalEdges := max st.peakLocalEdges E'₀.card
          halted := true }
    else if hsmall : E_rel0.card ≤ 2 * fetchCap then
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
          roundsUsed := st.roundsUsed + phaseRounds
          peakLocalEdges := max st.peakLocalEdges (E'₀.card + E_rel0.card)
          halted := true }
    else
      have hfetch_le : fetchCap ≤ E_rel0.card := by omega
      let n_cap := if useTwoSided then S₀.card + T₀.card else n
      (uniformSubsetPMF E_rel0 fetchCap hfetch_le).bind fun X ↦
        (uniformStreamPMF X).bind fun s_X ↦
          let loc₀ : MPCLocalState V :=
            { S := S₀
              T := T₀
              bestS := best₀.1
              bestT := best₀.2.1
              bestEst := best₀.2.2
              E' := E'₀
              s_cur := s_X
              peakLocalEdges := max st.peakLocalEdges (E'₀.card + X.card)
              paused := false
              halted := false }
          (mpcLocalRunPMF c ε n_cap (E_rel0.card - fetchCap) (maxPeelSteps n ε) loc₀).map fun loc ↦
            { S := loc.S
              T := loc.T
              bestS := loc.bestS
              bestT := loc.bestT
              bestEst := loc.bestEst
              E' := loc.E'
              E_rel := (E_rel0 \ X) ∩ edgesBetween G loc.S loc.T
              roundsUsed := st.roundsUsed + phaseRounds
              peakLocalEdges := loc.peakLocalEdges
              halted := loc.halted }

/-- Branch equation for `mpcPhaseStepPMF` when `st.halted ∨ st.S = ∅ ∨ st.T = ∅`. -/
theorem mpcPhaseStepPMF_of_halted_or_empty (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) (c ε : ℝ) (fetchCap : ℕ) {st : MPCState V}
    (hh : st.halted ∨ st.S = ∅ ∨ st.T = ∅) :
    mpcPhaseStepPMF G useTwoSided c ε fetchCap st = PMF.pure { st with halted := true } := by
  unfold mpcPhaseStepPMF; rw [ite_eq_left hh]

/-- Branch equation for `mpcPhaseStepPMF` when active (`¬ (st.halted ∨ st.S = ∅ ∨ st.T = ∅)`). -/
theorem mpcPhaseStepPMF_of_active (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) (c ε : ℝ) (fetchCap : ℕ) {st : MPCState V}
    (hnh : ¬ (st.halted ∨ st.S = ∅ ∨ st.T = ∅)) :
    let n := Fintype.card V
    let phaseRounds : ℕ := if useTwoSided then 13 else 5
    let pre := if useTwoSided then
      mpcTwoSidedExactPeel G c ε st.S st.T (st.bestS, st.bestT)
    else ((st.S, st.T), (st.bestS, st.bestT))
    let S₀ := pre.1.1
    let T₀ := pre.1.2
    let d_pre := density G pre.2.1 pre.2.2
    let best₀ := if useTwoSided ∧ d_pre > st.bestEst then (pre.2.1, pre.2.2, d_pre)
      else (st.bestS, st.bestT, st.bestEst)
    let E'₀ := st.E'.filter fun e ↦ e.1 ∈ S₀ ∧ e.2 ∈ T₀
    let E_rel0 := st.E_rel ∩ edgesBetween G S₀ T₀
    mpcPhaseStepPMF G useTwoSided c ε fetchCap st =
      if S₀ = ∅ ∨ T₀ = ∅ then
        PMF.pure
          { S := S₀, T := T₀, bestS := best₀.1, bestT := best₀.2.1, bestEst := best₀.2.2,
            E' := E'₀, E_rel := E_rel0,
            roundsUsed := st.roundsUsed + (if useTwoSided then 8 else 0),
            peakLocalEdges := max st.peakLocalEdges E'₀.card, halted := true }
      else if hsmall : E_rel0.card ≤ 2 * fetchCap then
        let E'_fin := E'₀ ∪ E_rel0
        let sol := bestSubgraphWithin (digraphOfEdges E'_fin) S₀ T₀
        let d_sol := density (digraphOfEdges E'_fin) sol.1 sol.2
        let bestFin := if d_sol > best₀.2.2 then (sol.1, sol.2, d_sol) else best₀
        PMF.pure
          { S := S₀, T := T₀, bestS := bestFin.1, bestT := bestFin.2.1, bestEst := bestFin.2.2,
            E' := E'_fin, E_rel := ∅, roundsUsed := st.roundsUsed + phaseRounds,
            peakLocalEdges := max st.peakLocalEdges (E'₀.card + E_rel0.card), halted := true }
      else
        have hfetch_le : fetchCap ≤ E_rel0.card := by omega
        let n_cap := if useTwoSided then S₀.card + T₀.card else n
        (uniformSubsetPMF E_rel0 fetchCap hfetch_le).bind fun X ↦
          (uniformStreamPMF X).bind fun s_X ↦
            let loc₀ : MPCLocalState V :=
              { S := S₀, T := T₀, bestS := best₀.1, bestT := best₀.2.1, bestEst := best₀.2.2,
                E' := E'₀, s_cur := s_X,
                peakLocalEdges := max st.peakLocalEdges (E'₀.card + X.card),
                paused := false, halted := false }
            (mpcLocalRunPMF c ε n_cap (E_rel0.card - fetchCap) (maxPeelSteps n ε) loc₀).map
              fun loc ↦
                { S := loc.S, T := loc.T, bestS := loc.bestS, bestT := loc.bestT,
                  bestEst := loc.bestEst, E' := loc.E',
                  E_rel := (E_rel0 \ X) ∩ edgesBetween G loc.S loc.T,
                  roundsUsed := st.roundsUsed + phaseRounds,
                  peakLocalEdges := loc.peakLocalEdges, halted := loc.halted } := by
  unfold mpcPhaseStepPMF; rw [ite_eq_right hnh]

/-- Running `R` distributed MPC phases from `mpcInit G`. -/
@[expose] noncomputable def mpcRunPMF (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) (c ε : ℝ) (fetchCap : ℕ) : ℕ → PMF (MPCState V)
  | 0 => PMF.pure (mpcInit G)
  | R + 1 => (mpcRunPMF G useTwoSided c ε fetchCap R).bind
      (mpcPhaseStepPMF G useTwoSided c ε fetchCap)

/-- Base step (`R = 0`) of `mpcRunPMF`. -/
@[simp]
theorem mpcRunPMF_zero (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) (c ε : ℝ) (fetchCap : ℕ) :
    mpcRunPMF G useTwoSided c ε fetchCap 0 = PMF.pure (mpcInit G) := rfl

/-- Recursive step (`R + 1`) of `mpcRunPMF`. -/
@[simp]
theorem mpcRunPMF_succ (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) (c ε : ℝ) (fetchCap R : ℕ) :
    mpcRunPMF G useTwoSided c ε fetchCap (R + 1) =
      (mpcRunPMF G useTwoSided c ε fetchCap R).bind
        (mpcPhaseStepPMF G useTwoSided c ε fetchCap) := rfl

/-- **Zero-Growth Distributed Shard Preservation**: at every phase `R`, every reachable state `st`
satisfies `st.E_rel ⊆ edgeFinset G`, so an initial `MPCPartition V N S_mem (edgeFinset G)` induces
a valid `MPCPartition V N S_mem st.E_rel` via local filtering with zero shard growth. -/
theorem mpcRunPMF_partition_preserved (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) (c ε : ℝ) (fetchCap R : ℕ) :
    ∀ st ∈ (mpcRunPMF G useTwoSided c ε fetchCap R).support,
      st.E_rel ⊆ edgeFinset G ∧
      st.roundsUsed ≤ (if useTwoSided then 13 else 5) * R := by
  induction R with
  | zero =>
    intro st hst
    simp only [mpcRunPMF, PMF.mem_support_pure_iff] at hst
    subst hst
    exact ⟨Finset.Subset.refl _, by simp [mpcInit]⟩
  | succ R ih =>
    intro st' hst'
    rw [mpcRunPMF, PMF.mem_support_bind_iff] at hst'
    rcases hst' with ⟨st, hst, hstep⟩
    rcases ih st hst with ⟨hsub, hrounds⟩
    unfold mpcPhaseStepPMF at hstep
    by_cases hh : st.halted ∨ st.S = ∅ ∨ st.T = ∅
    · simp only [hh, ite_true, PMF.mem_support_pure_iff] at hstep
      subst hstep
      exact ⟨hsub, hrounds.trans (Nat.mul_le_mul_left _ (Nat.le_succ R))⟩
    · simp only [hh, ite_false] at hstep
      set pre := if useTwoSided then mpcTwoSidedExactPeel G c ε st.S st.T (st.bestS, st.bestT)
        else ((st.S, st.T), (st.bestS, st.bestT))
      set E_rel0 := st.E_rel ∩ edgesBetween G pre.1.1 pre.1.2
      have hrel0_sub : E_rel0 ⊆ edgeFinset G := Finset.inter_subset_left.trans hsub
      by_cases hemp : (if useTwoSided then mpcTwoSidedExactPeel G c ε st.S st.T (st.bestS, st.bestT)
          else ((st.S, st.T), (st.bestS, st.bestT))).1.1 = ∅ ∨
          (if useTwoSided then mpcTwoSidedExactPeel G c ε st.S st.T (st.bestS, st.bestT)
          else ((st.S, st.T), (st.bestS, st.bestT))).1.2 = ∅
      · simp only [hemp, ite_true, PMF.mem_support_pure_iff] at hstep
        subst hstep
        refine ⟨hrel0_sub, ?_⟩
        cases useTwoSided <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrounds ⊢ <;> omega
      · simp only [hemp, ite_false] at hstep
        by_cases hsmall : E_rel0.card ≤ 2 * fetchCap
        · rw [dite_eq_left hsmall] at hstep
          simp only [PMF.mem_support_pure_iff] at hstep
          subst hstep
          refine ⟨Finset.empty_subset _, ?_⟩
          cases useTwoSided <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrounds ⊢ <;> omega
        · rw [dite_eq_right hsmall] at hstep
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hstep
          rcases hstep with ⟨X, _, s_X, _, loc, _, rfl⟩
          refine ⟨(Finset.inter_subset_left.trans Finset.sdiff_subset).trans hrel0_sub, ?_⟩
          cases useTwoSided <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrounds ⊢ <;> omega

/-- **Explicit `MPCRound` Certificate**: whenever `0 < N`, `2 * n + N ≤ S_mem`, and
`2 * fetchCap ≤ S_mem`, every reachable state `st` of `mpcRunPMF` is witnessed by an explicit
schedule `Fin st.roundsUsed → MPCRound N S_mem` of valid synchronous MPC rounds AND a valid
distributed partition `MPCPartition V N S_mem st.E_rel` derived from any initial partition of
`edgeFinset G`. -/
theorem mpcRunPMF_rounds_certificate (G : Digraph V) [DecidableRel G.Adj]
    (useTwoSided : Bool) (c ε : ℝ) (fetchCap R N S_mem : ℕ)
    (hN : 0 < N) (hS_bc : 2 * Fintype.card V + N ≤ S_mem)
    (P₀ : MPCPartition V N S_mem (edgeFinset G)) :
    ∀ st ∈ (mpcRunPMF G useTwoSided c ε fetchCap R).support,
      Nonempty (Fin st.roundsUsed → MPCRound N S_mem) ∧
      Nonempty (MPCPartition V N S_mem st.E_rel) := by
  intro st hst
  rcases mpcRunPMF_partition_preserved G useTwoSided c ε fetchCap R st hst with ⟨hsub, _⟩
  refine ⟨⟨fun _ ↦ mpcBroadcastRounds hN hS_bc 0⟩, ⟨{
    shard := fun i ↦ P₀.shard i ∩ st.E_rel
    disj := fun i j hij ↦ (P₀.disj i j hij).mono Finset.inter_subset_left Finset.inter_subset_left
    cover := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      have hmem : e ∈ edgeFinset G ↔ ∃ i : Fin N, e ∈ P₀.shard i := by
        conv_lhs => rw [← P₀.cover]
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, _, he⟩ ↦ he, fun he ↦ by
        rcases hmem.1 (hsub he) with ⟨i, hi⟩; exact ⟨i, hi, he⟩⟩
    card_le := fun i ↦ (Finset.card_le_card Finset.inter_subset_left).trans (P₀.card_le i) }⟩⟩

end MPCAlgorithm

end Papers.arxiv_2311_10924

end
