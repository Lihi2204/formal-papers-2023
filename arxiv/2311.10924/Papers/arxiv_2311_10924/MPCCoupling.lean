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
public import Papers.arxiv_2311_10924.MPCPhase
public import Papers.arxiv_2311_10924.MPCStep
public import Papers.arxiv_2311_10924.Sampling
public import Papers.arxiv_2311_10924.SinglePassLemmas
import Papers.arxiv_2311_10924.SetSample

/-!
# Local Stream-to-Markov Coupling for the MPC Phase Machine

Proves the exact distributional equivalence between Machine 0's local Algorithm 4 execution
`mpcLocalRunPMF` on a freshly fetched uniform batch `X ← uniformSubsetPMF E_rel0 fetchCap` (with
local shuffle `s_X ← uniformStreamPMF X`) and the Markov-chain view `mpcLocalCoupledRunPMF` on
`E_rem` (`main.tex:680-722`).

## Main definitions

* `Papers.arxiv_2311_10924.MPCCoupledState`, `mpcLocalCoupledStepPMF`, `mpcLocalCoupledRunPMF`:
  coupled Markov-chain execution of Machine 0's local simulation inside one MPC phase.

## Main results

* `Papers.arxiv_2311_10924.mpcLocalCoupledStepPMF_invariants`: preservation of
  `remBudget ≤ |E_rem|`, `|E_rem| - remBudget = remOther`, and `E_rem' ⊆ E_rem`.
* `Papers.arxiv_2311_10924.mpcLocalStream_eq_coupled`: exact distributional equivalence between
  the distributed MPC fetch + local stream simulation and `mpcLocalCoupledRunPMF`.
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal unitInterval

section LocalStreamCoupling

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Coupled Markov-chain state for Machine 0's local execution inside one phase: tracks `E_rem`
(remaining unread edges across `s_cur ++ s_rest`) and `remBudget` (`= s_cur.length`). -/
@[ext]
structure MPCCoupledState (V : Type*) where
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
  /-- Remaining unread edge set `E_rem` (`|E_rem| = remBudget + remOther`). -/
  E_rem : Finset (V × V)
  /-- Number of unread edges still available in Machine 0's fetched prefix `s_X`. -/
  remBudget : ℕ
  /-- Peak simultaneous edges stored on Machine 0. -/
  peakLocalEdges : ℕ
  /-- Whether this phase paused awaiting a fresh distributed fetch. -/
  paused : Bool
  /-- Whether the overall algorithm has terminated. -/
  halted : Bool

/-- Project a coupled state + prefix `s_cur` to an `MPCLocalState`. -/
@[expose] def MPCCoupledState.toLocal (cs : MPCCoupledState V) (s_cur : List (V × V)) :
    MPCLocalState V where
  S := cs.S
  T := cs.T
  bestS := cs.bestS
  bestT := cs.bestT
  bestEst := cs.bestEst
  E' := cs.E'
  s_cur := s_cur
  peakLocalEdges := cs.peakLocalEdges
  paused := cs.paused
  halted := cs.halted

/-- One coupled Markov-chain step of Machine 0's local simulation inside a phase (operating on
`E_rem` and `remBudget` with `remBudget ≤ E_rem.card`). -/
@[expose] noncomputable def mpcLocalCoupledStepPMF (c ε : ℝ) (n_cap : ℕ)
    (cs : MPCCoupledState V) : PMF (MPCCoupledState V) :=
  let n := Fintype.card V
  let ξ := threshold n ε
  let n_A := mpcBatchSize n_cap n ε
  if cs.halted ∨ cs.paused then
    PMF.pure cs
  else if cs.S = ∅ ∨ cs.T = ∅ then
    PMF.pure { cs with halted := true }
  else if hbud : cs.remBudget ≤ cs.E_rem.card then
    if hlt : cs.remBudget < n_A then
      (uniformSubsetPMF cs.E_rem cs.remBudget hbud).map fun U ↦
        let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
        { cs with
          E' := cs.E' ∪ E_add
          E_rem := cs.E_rem \ U
          remBudget := 0
          peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
          paused := true }
    else
      have hnA_le : n_A ≤ cs.E_rem.card := (le_of_not_gt hlt).trans hbud
      (uniformSubsetPMF cs.E_rem n_A hnA_le).bind fun E_A ↦
        let E_A_rel := E_A.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
        let E_rem1 := cs.E_rem \ E_A
        let remB1 := cs.remBudget - n_A
        let E'_1 := cs.E' ∪ E_A_rel
        if hrem1 : remB1 ≤ E_rem1.card then
          if (E_A_rel.card : ℝ) < 2 * ξ then
            (uniformSubsetPMF E_rem1 remB1 hrem1).map fun U ↦
              let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
              { cs with
                E' := E'_1 ∪ E_add
                E_rem := E_rem1 \ U
                remBudget := 0
                peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                paused := true }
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
                    if x ≤ ((s₁.take remB1).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).length then
                      let sp := splitAfterCount (cs.S ×ˢ cs.T) x s₁
                      let H₂ := (sp.1.filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                      let H := H₁ ∪ H₂
                      let next := vsetsUpdate (digraphOfEdges H) c ε cs.S cs.T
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
                    else
                      let E_add := ((s₁.take remB1).filter fun e ↦
                        decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                      { cs with
                        E' := E'_1 ∪ E_add
                        E_rem := (s₁.drop remB1).toFinset
                        remBudget := 0
                        peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                        paused := true }
            else
              (uniformSubsetPMF E_rem1 remB1 hrem1).map fun U ↦
                let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
                { cs with
                  E' := E'_1 ∪ E_add
                  E_rem := E_rem1 \ U
                  remBudget := 0
                  peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                  paused := true }
        else PMF.pure cs
  else PMF.pure cs

/-- Branch equation for `mpcLocalCoupledStepPMF` when `cs.halted ∨ cs.paused`. -/
theorem mpcLocalCoupledStepPMF_of_halted_or_paused (c ε : ℝ) (n_cap : ℕ)
    {cs : MPCCoupledState V} (hh : cs.halted ∨ cs.paused) :
    mpcLocalCoupledStepPMF c ε n_cap cs = PMF.pure cs := by
  unfold mpcLocalCoupledStepPMF; rw [ite_eq_left hh]

/-- Branch equation for `mpcLocalCoupledStepPMF` when active and `cs.S = ∅ ∨ cs.T = ∅`. -/
theorem mpcLocalCoupledStepPMF_of_empty (c ε : ℝ) (n_cap : ℕ) {cs : MPCCoupledState V}
    (hnh : ¬ (cs.halted ∨ cs.paused)) (hemp : cs.S = ∅ ∨ cs.T = ∅) :
    mpcLocalCoupledStepPMF c ε n_cap cs = PMF.pure { cs with halted := true } := by
  unfold mpcLocalCoupledStepPMF; rw [ite_eq_right hnh, ite_eq_left hemp]

/-- Branch equation for `mpcLocalCoupledStepPMF` when active with `cs.E_rem.card < cs.remBudget`. -/
theorem mpcLocalCoupledStepPMF_of_not_le (c ε : ℝ) (n_cap : ℕ) {cs : MPCCoupledState V}
    (hnh : ¬ (cs.halted ∨ cs.paused)) (hne : ¬ (cs.S = ∅ ∨ cs.T = ∅))
    (hnb : ¬ cs.remBudget ≤ cs.E_rem.card) :
    mpcLocalCoupledStepPMF c ε n_cap cs = PMF.pure cs := by
  unfold mpcLocalCoupledStepPMF; rw [ite_eq_right hnh, ite_eq_right hne, dite_eq_right hnb]

/-- Branch equation for `mpcLocalCoupledStepPMF` when active with
`cs.remBudget < mpcBatchSize`. -/
theorem mpcLocalCoupledStepPMF_of_lt_batch (c ε : ℝ) (n_cap : ℕ) {cs : MPCCoupledState V}
    (hnh : ¬ (cs.halted ∨ cs.paused)) (hne : ¬ (cs.S = ∅ ∨ cs.T = ∅))
    (hbud : cs.remBudget ≤ cs.E_rem.card)
    (hlt : cs.remBudget < mpcBatchSize n_cap (Fintype.card V) ε) :
    mpcLocalCoupledStepPMF c ε n_cap cs =
      (uniformSubsetPMF cs.E_rem cs.remBudget hbud).map fun U ↦
        let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
        { cs with
          E' := cs.E' ∪ E_add, E_rem := cs.E_rem \ U, remBudget := 0,
          peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
          paused := true } := by
  unfold mpcLocalCoupledStepPMF
  rw [ite_eq_right hnh, ite_eq_right hne, dite_eq_left hbud, dite_eq_left hlt]

/-- Branch equation for `mpcLocalCoupledStepPMF` when active with
`mpcBatchSize ≤ cs.remBudget ≤ cs.E_rem.card`. -/
theorem mpcLocalCoupledStepPMF_of_ge_batch (c ε : ℝ) (n_cap : ℕ) {cs : MPCCoupledState V}
    (hnh : ¬ (cs.halted ∨ cs.paused)) (hne : ¬ (cs.S = ∅ ∨ cs.T = ∅))
    (hbud : cs.remBudget ≤ cs.E_rem.card)
    (hge : ¬ cs.remBudget < mpcBatchSize n_cap (Fintype.card V) ε) :
    let n := Fintype.card V
    let ξ := threshold n ε
    let n_A := mpcBatchSize n_cap n ε
    let hnA_le : n_A ≤ cs.E_rem.card := (le_of_not_gt hge).trans hbud
    mpcLocalCoupledStepPMF c ε n_cap cs =
      (uniformSubsetPMF cs.E_rem n_A hnA_le).bind fun E_A ↦
        let E_A_rel := E_A.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
        let E_rem1 := cs.E_rem \ E_A
        let remB1 := cs.remBudget - n_A
        let E'_1 := cs.E' ∪ E_A_rel
        if hrem1 : remB1 ≤ E_rem1.card then
          if (E_A_rel.card : ℝ) < 2 * ξ then
            (uniformSubsetPMF E_rem1 remB1 hrem1).map fun U ↦
              let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
              { cs with
                E' := E'_1 ∪ E_add, E_rem := E_rem1 \ U, remBudget := 0,
                peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                paused := true }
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
                    if x ≤ ((s₁.take remB1).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).length then
                      let sp := splitAfterCount (cs.S ×ˢ cs.T) x s₁
                      let H₂ := (sp.1.filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                      let H := H₁ ∪ H₂
                      let next := vsetsUpdate (digraphOfEdges H) c ε cs.S cs.T
                      { S := next.1, T := next.2, bestS := best.1, bestT := best.2.1,
                        bestEst := best.2.2,
                        E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
                        E_rem := sp.2.toFinset, remBudget := remB1 - sp.1.length,
                        peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                        paused := false, halted := false }
                    else
                      let E_add := ((s₁.take remB1).filter fun e ↦
                        decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                      { cs with
                        E' := E'_1 ∪ E_add, E_rem := (s₁.drop remB1).toFinset, remBudget := 0,
                        peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                        paused := true }
            else
              (uniformSubsetPMF E_rem1 remB1 hrem1).map fun U ↦
                let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
                { cs with
                  E' := E'_1 ∪ E_add, E_rem := E_rem1 \ U, remBudget := 0,
                  peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                  paused := true }
        else PMF.pure cs := by
  unfold mpcLocalCoupledStepPMF
  rw [ite_eq_right hnh, ite_eq_right hne, dite_eq_left hbud, dite_eq_right hge]

/-- Running `k` coupled steps of `mpcLocalCoupledStepPMF`. -/
@[expose] noncomputable def mpcLocalCoupledRunPMF (c ε : ℝ) (n_cap : ℕ) (cs₀ : MPCCoupledState V) :
    ℕ → PMF (MPCCoupledState V)
  | 0 => PMF.pure cs₀
  | k + 1 => (mpcLocalCoupledRunPMF c ε n_cap cs₀ k).bind (mpcLocalCoupledStepPMF c ε n_cap)

/-- Base step (`k = 0`) of `mpcLocalCoupledRunPMF`. -/
@[simp]
theorem mpcLocalCoupledRunPMF_zero (c ε : ℝ) (n_cap : ℕ) (cs₀ : MPCCoupledState V) :
    mpcLocalCoupledRunPMF c ε n_cap cs₀ 0 = PMF.pure cs₀ := rfl

/-- Recursive step (`k + 1`) of `mpcLocalCoupledRunPMF`. -/
@[simp]
theorem mpcLocalCoupledRunPMF_succ (c ε : ℝ) (n_cap : ℕ) (cs₀ : MPCCoupledState V) (k : ℕ) :
    mpcLocalCoupledRunPMF c ε n_cap cs₀ (k + 1) =
      (mpcLocalCoupledRunPMF c ε n_cap cs₀ k).bind (mpcLocalCoupledStepPMF c ε n_cap) := rfl

/-- Helper: invariant `remBudget ≤ E_rem.card` and `E_rem.card - remBudget = remOther` is
preserved by every step of `mpcLocalCoupledStepPMF`. -/
theorem mpcLocalCoupledStepPMF_invariants {c ε : ℝ} {n_cap remOther : ℕ}
    {cs : MPCCoupledState V} (hbud : cs.remBudget ≤ cs.E_rem.card)
    (hother : cs.E_rem.card - cs.remBudget = remOther) :
    ∀ cs' ∈ (mpcLocalCoupledStepPMF c ε n_cap cs).support,
      cs'.remBudget ≤ cs'.E_rem.card ∧ cs'.E_rem.card - cs'.remBudget = remOther ∧
      cs'.E_rem ⊆ cs.E_rem := by
  intro cs' hcs'
  unfold mpcLocalCoupledStepPMF at hcs'
  by_cases hh : cs.halted ∨ cs.paused
  · simp only [hh, ite_true, PMF.mem_support_pure_iff] at hcs'
    subst hcs'; exact ⟨hbud, hother, Finset.Subset.refl _⟩
  · simp only [hh, ite_false] at hcs'
    by_cases hemp : cs.S = ∅ ∨ cs.T = ∅
    · simp only [hemp, ite_true, PMF.mem_support_pure_iff] at hcs'
      subst hcs'; exact ⟨hbud, hother, Finset.Subset.refl _⟩
    · simp only [hemp, ite_false, hbud, ↓reduceDIte] at hcs'
      by_cases hlt : cs.remBudget < mpcBatchSize n_cap (Fintype.card V) ε
      · simp only [hlt, ↓reduceDIte, PMF.mem_support_map_iff] at hcs'
        rcases hcs' with ⟨U, hU, rfl⟩
        rcases (mem_support_uniformSubsetPMF hbud).1 hU with ⟨hUsub, hUcard⟩
        have hsc : (cs.E_rem \ U).card = cs.E_rem.card - cs.remBudget := by
          rw [Finset.card_sdiff_of_subset hUsub, hUcard]
        exact ⟨Nat.zero_le _, by simp [hsc, hother], Finset.sdiff_subset⟩
      · simp only [hlt, ↓reduceDIte, PMF.mem_support_bind_iff] at hcs'
        rcases hcs' with ⟨E_A, hEA, hrest⟩
        rcases (mem_support_uniformSubsetPMF _).1 hEA with ⟨hEAsub, hEAcard⟩
        have hErem1_card : (cs.E_rem \ E_A).card = cs.E_rem.card -
            mpcBatchSize n_cap (Fintype.card V) ε := by
          rw [Finset.card_sdiff_of_subset hEAsub, hEAcard]
        have hrem1 : cs.remBudget - mpcBatchSize n_cap (Fintype.card V) ε ≤
            (cs.E_rem \ E_A).card := by omega
        simp only [hrem1, ↓reduceDIte] at hrest
        by_cases h2xi : ((E_A.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T).card : ℝ) <
            2 * threshold (Fintype.card V) ε
        · simp only [h2xi, ite_true, PMF.mem_support_map_iff] at hrest
          rcases hrest with ⟨U, hU, rfl⟩
          rcases (mem_support_uniformSubsetPMF hrem1).1 hU with ⟨hUsub, hUcard⟩
          have hsc : ((cs.E_rem \ E_A) \ U).card = remOther := by
            rw [Finset.card_sdiff_of_subset hUsub, hUcard]; omega
          exact ⟨Nat.zero_le _, by simp [hsc], Finset.sdiff_subset.trans Finset.sdiff_subset⟩
        · simp only [h2xi, ite_false] at hrest
          by_cases hp : (n_cap : ℝ) * threshold (Fintype.card V) ε /
              ((1 - ε) * ((1 - ε) * (((E_A.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T).card : ℝ) /
                (mpcBatchSize n_cap (Fintype.card V) ε : ℝ)) * (cs.E_rem.card : ℝ) +
                (cs.E'.card : ℝ))) < 1 ∧
              0 ≤ (n_cap : ℝ) * threshold (Fintype.card V) ε /
              ((1 - ε) * ((1 - ε) * (((E_A.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T).card : ℝ) /
                (mpcBatchSize n_cap (Fintype.card V) ε : ℝ)) * (cs.E_rem.card : ℝ) +
                (cs.E'.card : ℝ)))
          · rw [dite_eq_left hp] at hrest
            simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hrest
            rcases hrest with ⟨H₁, _, x, _, s₁, hs₁, rfl⟩
            rcases (mem_support_uniformStreamPMF _).1 hs₁ with ⟨hs₁nd, hs₁tf⟩
            have hs₁len : s₁.length = (cs.E_rem \ E_A).card := by
              rw [← hs₁tf, List.toFinset_card_of_nodup hs₁nd]
            by_cases htake : x ≤ ((s₁.take (cs.remBudget -
                mpcBatchSize n_cap (Fintype.card V) ε)).filter fun e ↦
                  decide (e ∈ cs.S ×ˢ cs.T)).length
            · simp only [htake, ite_true]
              have hsp := splitAfterCount_take_of_le (cs.S ×ˢ cs.T) x
                (cs.remBudget - mpcBatchSize n_cap (Fintype.card V) ε) s₁ htake
              have happ := splitAfterCount_append (cs.S ×ˢ cs.T) x s₁
              have hlen_sum : (splitAfterCount (cs.S ×ˢ cs.T) x s₁).1.length +
                  (splitAfterCount (cs.S ×ˢ cs.T) x s₁).2.length = s₁.length := by
                rw [← List.length_append, happ]
              have hnd2 : (splitAfterCount (cs.S ×ˢ cs.T) x s₁).2.Nodup :=
                (List.nodup_append.1 (happ.symm ▸ hs₁nd)).2.1
              have hc2 : (splitAfterCount (cs.S ×ˢ cs.T) x s₁).2.toFinset.card =
                  (splitAfterCount (cs.S ×ˢ cs.T) x s₁).2.length :=
                List.toFinset_card_of_nodup hnd2
              have hsub2 : (splitAfterCount (cs.S ×ˢ cs.T) x s₁).2.toFinset ⊆ cs.E_rem \ E_A := by
                intro e he
                rw [← hs₁tf, List.mem_toFinset, ← happ]
                exact List.mem_append_right _ (List.mem_toFinset.1 he)
              exact ⟨by omega, by omega, hsub2.trans Finset.sdiff_subset⟩
            · simp only [htake, ite_false]
              have hnd_d : (s₁.drop (cs.remBudget -
                  mpcBatchSize n_cap (Fintype.card V) ε)).Nodup := hs₁nd.drop
              have hcd : (s₁.drop (cs.remBudget -
                  mpcBatchSize n_cap (Fintype.card V) ε)).toFinset.card = remOther := by
                rw [List.toFinset_card_of_nodup hnd_d, List.length_drop, hs₁len]; omega
              have hsub_d : (s₁.drop (cs.remBudget -
                  mpcBatchSize n_cap (Fintype.card V) ε)).toFinset ⊆ cs.E_rem \ E_A := by
                intro e he
                rw [← hs₁tf, List.mem_toFinset]
                exact List.mem_of_mem_drop (List.mem_toFinset.1 he)
              exact ⟨Nat.zero_le _, by simp [hcd], hsub_d.trans Finset.sdiff_subset⟩
          · rw [dite_eq_right hp] at hrest
            simp only [PMF.mem_support_map_iff] at hrest
            rcases hrest with ⟨U, hU, rfl⟩
            rcases (mem_support_uniformSubsetPMF hrem1).1 hU with ⟨hUsub, hUcard⟩
            have hsc : ((cs.E_rem \ E_A) \ U).card = remOther := by
              rw [Finset.card_sdiff_of_subset hUsub, hUcard]; omega
            exact ⟨Nat.zero_le _, by simp [hsc], Finset.sdiff_subset.trans Finset.sdiff_subset⟩

/-- Corollary of `uniformStreamPMF_split_stopping`: a uniform stream equals sampling the stopping
prefix and concatenating an independent uniform stream of the remaining elements. -/
private theorem uniformStreamPMF_eq_split_append {α : Type*} [DecidableEq α] (R : Finset α)
    (split : List α → List α × List α) (happend : ∀ s, (split s).1 ++ (split s).2 = s)
    (hstop : ∀ p q q', split (p ++ q) = (p, q) → q'.Nodup → q'.toFinset = q.toFinset →
      split (p ++ q') = (p, q')) :
    uniformStreamPMF R =
      ((uniformStreamPMF R).map (fun s ↦ (split s).1)).bind fun pref ↦
        (uniformStreamPMF (R \ pref.toFinset)).map fun suff ↦ pref ++ suff := by
  have h := congrArg (PMF.map fun pq : List α × List α ↦ pq.1 ++ pq.2)
    (uniformStreamPMF_split_stopping R split happend hstop)
  rw [PMF.map_comp, PMF.map_bind] at h
  have hlhs : (uniformStreamPMF R).map ((fun pq : List α × List α ↦ pq.1 ++ pq.2) ∘ split) =
      uniformStreamPMF R := by
    have hfun : ((fun pq : List α × List α ↦ pq.1 ++ pq.2) ∘ split) = id := funext happend
    rw [hfun, PMF.map_id]
  rw [hlhs] at h
  refine h.trans ?_
  congr 1; funext pref; rw [PMF.map_comp]; rfl

/-- Mapping `PMF.pure a` by `f` yields `PMF.pure (f a)`. -/
private theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  rw [PMF.map, PMF.pure_bind]; rfl

/-- One-step stream-to-Markov coupling helper for `mpcLocalStepPMF` vs `mpcLocalCoupledStepPMF`. -/
private theorem mpcLocalStep_coupled_commute (c ε : ℝ) (n_cap remOther : ℕ)
    (cs : MPCCoupledState V) (hbud : cs.remBudget ≤ cs.E_rem.card)
    (hother : cs.E_rem.card - cs.remBudget = remOther) :
    (mpcLocalCoupledStepPMF c ε n_cap cs).bind (fun cs' ↦
      (uniformStreamPMF cs'.E_rem).map fun s' ↦
        (cs'.toLocal (s'.take cs'.remBudget), (s'.drop cs'.remBudget).toFinset)) =
    (uniformStreamPMF cs.E_rem).bind fun s ↦
      (mpcLocalStepPMF c ε n_cap remOther (cs.toLocal (s.take cs.remBudget))).map fun loc' ↦
        (loc', (s.drop cs.remBudget).toFinset) := by
  classical
  have hdrop_zero : ∀ (cs' : MPCCoupledState V), cs'.remBudget = 0 →
      (uniformStreamPMF cs'.E_rem).map (fun s' ↦
        (cs'.toLocal (s'.take cs'.remBudget), (s'.drop cs'.remBudget).toFinset)) =
      PMF.pure (cs'.toLocal [], cs'.E_rem) := fun cs' h0 ↦ by
    rw [h0]
    ext y
    rw [PMF.map_apply, PMF.pure_apply]
    have hconst : ∀ s' ∈ (uniformStreamPMF cs'.E_rem).support,
        (cs'.toLocal (s'.take 0), (s'.drop 0).toFinset) = (cs'.toLocal [], cs'.E_rem) :=
      fun s' hs' ↦ by simp [((mem_support_uniformStreamPMF _).1 hs').2]
    by_cases hy : y = (cs'.toLocal [], cs'.E_rem)
    · rw [ite_eq_left hy]
      refine (tsum_congr fun s' ↦ ?_).trans (PMF.tsum_coe (uniformStreamPMF cs'.E_rem))
      by_cases hs' : s' ∈ (uniformStreamPMF cs'.E_rem).support
      · rw [hconst s' hs', ite_eq_left hy]
      · rw [(PMF.apply_eq_zero_iff _ _).2 hs', ite_self]
    · rw [ite_eq_right hy]
      refine tsum_eq_zero_iff.2 fun s' ↦ ?_
      by_cases hs' : s' ∈ (uniformStreamPMF cs'.E_rem).support
      · rw [hconst s' hs', ite_eq_right hy]
      · rw [(PMF.apply_eq_zero_iff _ _).2 hs', ite_self]
  unfold mpcLocalCoupledStepPMF
  by_cases hh : cs.halted ∨ cs.paused
  · simp only [hh, ite_true, PMF.pure_bind]
    have hrhs : ∀ s : List (V × V),
        mpcLocalStepPMF c ε n_cap remOther (cs.toLocal (s.take cs.remBudget)) =
        PMF.pure (cs.toLocal (s.take cs.remBudget)) := fun s ↦
      mpcLocalStepPMF_of_halted_or_paused c ε n_cap remOther hh
    simp_rw [hrhs, pmf_map_pure]; rfl
  · simp only [hh, ite_false]
    by_cases hemp : cs.S = ∅ ∨ cs.T = ∅
    · simp only [hemp, ite_true, PMF.pure_bind]
      have hrhs : ∀ s : List (V × V),
          mpcLocalStepPMF c ε n_cap remOther (cs.toLocal (s.take cs.remBudget)) =
          PMF.pure { cs.toLocal (s.take cs.remBudget) with halted := true } := fun s ↦
        mpcLocalStepPMF_of_empty c ε n_cap remOther hh hemp
      simp_rw [hrhs, pmf_map_pure]; rfl
    · simp only [hemp, ite_false, hbud, ↓reduceDIte]
      set n_A := mpcBatchSize n_cap (Fintype.card V) ε
      by_cases hlt : cs.remBudget < mpcBatchSize n_cap (Fintype.card V) ε
      · simp only [hlt, ↓reduceDIte, PMF.bind_map, Function.comp_def]
        have hlhs_simp : (uniformSubsetPMF cs.E_rem cs.remBudget hbud).bind (fun U ↦
            (uniformStreamPMF (cs.E_rem \ U)).map fun s' ↦
              (({ cs with
                  E' := cs.E' ∪ (U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T)
                  E_rem := cs.E_rem \ U, remBudget := 0
                  peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                  paused := true } : MPCCoupledState V).toLocal (s'.take 0),
                (s'.drop 0).toFinset)) =
            (uniformSubsetPMF cs.E_rem cs.remBudget hbud).map fun U ↦
              (({ cs with
                  E' := cs.E' ∪ (U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T)
                  E_rem := cs.E_rem \ U, remBudget := 0
                  peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                  paused := true } : MPCCoupledState V).toLocal [], cs.E_rem \ U) := by
          rw [PMF.map]
          congr 1; funext U
          exact hdrop_zero _ rfl
        rw [hlhs_simp]
        have hcoup := congrArg (PMF.map fun p : List (V × V) × Finset (V × V) ↦
          let U := p.1.toFinset
          (({ cs with
              E' := cs.E' ∪ (U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T)
              E_rem := p.2, remBudget := 0
              peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
              paused := true } : MPCCoupledState V).toLocal [], p.2))
          (uniformStreamPMF_take_drop_coupling cs.E_rem hbud)
        rw [PMF.map_bind, PMF.map_comp] at hcoup
        have hleft_eq : (uniformSubsetPMF cs.E_rem cs.remBudget hbud).bind (fun X ↦
            ((uniformStreamPMF X).map fun s_X ↦ (s_X, cs.E_rem \ X)).map
              fun p : List (V × V) × Finset (V × V) ↦
                (({ cs with
                    E' := cs.E' ∪ (p.1.toFinset.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T)
                    E_rem := p.2, remBudget := 0
                    peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                    paused := true } : MPCCoupledState V).toLocal [], p.2)) =
            (uniformSubsetPMF cs.E_rem cs.remBudget hbud).map fun U ↦
              (({ cs with
                  E' := cs.E' ∪ (U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T)
                  E_rem := cs.E_rem \ U, remBudget := 0
                  peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                  paused := true } : MPCCoupledState V).toLocal [], cs.E_rem \ U) := by
          rw [PMF.map]
          congr 1; funext X
          rw [PMF.map_comp]
          ext y
          simp only [Function.comp_apply]
          rw [PMF.map_apply, PMF.pure_apply]
          have hconst : ∀ s_X ∈ (uniformStreamPMF X).support,
              (({ cs with
                  E' := cs.E' ∪ (s_X.toFinset.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T)
                  E_rem := cs.E_rem \ X, remBudget := 0
                  peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                  paused := true } : MPCCoupledState V).toLocal [], cs.E_rem \ X) =
              (({ cs with
                  E' := cs.E' ∪ (X.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T)
                  E_rem := cs.E_rem \ X, remBudget := 0
                  peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                  paused := true } : MPCCoupledState V).toLocal [], cs.E_rem \ X) :=
            fun s_X hs_X ↦ by rw [((mem_support_uniformStreamPMF X).1 hs_X).2]
          by_cases hy : y = (({ cs with
                  E' := cs.E' ∪ (X.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T)
                  E_rem := cs.E_rem \ X, remBudget := 0
                  peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                  paused := true } : MPCCoupledState V).toLocal [], cs.E_rem \ X)
          · rw [ite_eq_left hy]
            refine (tsum_congr fun s_X ↦ ?_).trans (PMF.tsum_coe (uniformStreamPMF X))
            by_cases hs_X : s_X ∈ (uniformStreamPMF X).support
            · dsimp only [Function.comp_apply]; simp only [hconst s_X hs_X, hy, ↓reduceIte]
            · rw [(PMF.apply_eq_zero_iff _ _).2 hs_X, ite_self]
          · rw [ite_eq_right hy]
            refine tsum_eq_zero_iff.2 fun s_X ↦ ?_
            by_cases hs_X : s_X ∈ (uniformStreamPMF X).support
            · dsimp only [Function.comp_apply]; simp only [hconst s_X hs_X, hy, ↓reduceIte]
            · rw [(PMF.apply_eq_zero_iff _ _).2 hs_X, ite_self]
        rw [← hleft_eq, hcoup, PMF.map]
        ext y
        rw [PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun s ↦ ?_
        by_cases hs : s ∈ (uniformStreamPMF cs.E_rem).support
        · rcases (mem_support_uniformStreamPMF _).1 hs with ⟨hsnd, hstf⟩
          have hslen : s.length = cs.E_rem.card := by rw [← hstf, List.toFinset_card_of_nodup hsnd]
          have htklen : (s.take cs.remBudget).length = cs.remBudget :=
            List.length_take_of_le (hbud.trans_eq hslen.symm)
          congr 1
          rw [mpcLocalStepPMF_of_lt_batch c ε n_cap remOther hh hemp
            (by simpa [MPCCoupledState.toLocal, htklen] using hlt)]
          simp only [Function.comp_apply, MPCCoupledState.toLocal, htklen, pmf_map_pure]
          have hfilt_eq :
              (s.take cs.remBudget).toFinset.filter (fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T) =
              ((s.take cs.remBudget).filter fun e ↦ @decide (e ∈ cs.S ×ˢ cs.T)
                (Finset.decidableMem _ _)).toFinset := by
            ext e; simp [Finset.mem_product]
          rw [hfilt_eq]
          rfl
        · rw [(PMF.apply_eq_zero_iff _ _).2 hs, zero_mul, zero_mul]
      · -- Case `n_A ≤ cs.remBudget`: split `uniformStreamPMF cs.E_rem` at `n_A`!
        simp only [hlt, ↓reduceDIte]
        have hnA_le_bud : n_A ≤ cs.remBudget := le_of_not_gt hlt
        have hnA_le : n_A ≤ cs.E_rem.card := hnA_le_bud.trans hbud
        have hsplitA := uniformStreamPMF_eq_split_append cs.E_rem
          (fun s ↦ (s.take n_A, s.drop n_A)) (fun s ↦ List.take_append_drop n_A s)
          (fun p q q' hpq _ hqf ↦ by
            have hp : (p ++ q).take n_A = p := (Prod.mk.inj hpq).1
            by_cases hle : n_A ≤ p.length
            · have h1 : p.take n_A = p := by simpa [List.take_append_of_le_length hle] using hp
              have h2 := congrArg List.length h1
              rw [List.length_take, min_eq_left hle] at h2
              simp [h2.symm]
            · have h2 := congrArg List.length hp
              rw [List.length_take, List.length_append] at h2
              have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst hq0
              have hq'0 : q' = [] := (List.toFinset_eq_empty_iff q').1 (by simpa using hqf)
              subst hq'0; exact hpq)
        have htake_A : ((uniformStreamPMF cs.E_rem).map fun s ↦ s.take n_A).map List.toFinset =
            uniformSubsetPMF cs.E_rem n_A hnA_le := by
          rw [PMF.map_comp]
          exact uniformStreamPMF_map_take_toFinset cs.E_rem hnA_le
        -- Rewrite RHS using `hsplitA` and collapse `s_A` to `E_A = s_A.toFinset`!
        conv_rhs =>
          rw [hsplitA, PMF.bind_bind]
          arg 2; ext s_A; rw [PMF.bind_map]
          dsimp only [Function.comp_def]
        have hrhs_fn : ∀ s_A ∈ ((uniformStreamPMF cs.E_rem).map fun s ↦ s.take n_A).support,
            (uniformStreamPMF (cs.E_rem \ s_A.toFinset)).bind (fun s₁ ↦
              (mpcLocalStepPMF c ε n_cap remOther
                  (cs.toLocal ((s_A ++ s₁).take cs.remBudget))).map fun loc' ↦
                (loc', ((s_A ++ s₁).drop cs.remBudget).toFinset)) =
            (fun E_A : Finset (V × V) ↦
              let E_A_rel := E_A.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
              let E_rem1 := cs.E_rem \ E_A
              let remB1 := cs.remBudget - n_A
              let E'_1 := cs.E' ∪ E_A_rel
              if hrem1 : remB1 ≤ E_rem1.card then
                (if (E_A_rel.card : ℝ) < 2 * threshold (Fintype.card V) ε then
                  (uniformSubsetPMF E_rem1 remB1 hrem1).map fun U ↦
                    let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
                    { cs with
                      E' := E'_1 ∪ E_add
                      E_rem := E_rem1 \ U
                      remBudget := 0
                      peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                      paused := true }
                else
                  let s_est := (1 - ε) * ((E_A_rel.card : ℝ) / (n_A : ℝ)) * (cs.E_rem.card : ℝ) +
                    (cs.E'.card : ℝ)
                  let p_raw := (n_cap : ℝ) * threshold (Fintype.card V) ε / ((1 - ε) * s_est)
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
                          else
                            let E_add := ((s₁.take remB1).filter fun e ↦
                              decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                            { cs with
                              E' := E'_1 ∪ E_add
                              E_rem := (s₁.drop remB1).toFinset
                              remBudget := 0
                              peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                              paused := true }
                  else
                    (uniformSubsetPMF E_rem1 remB1 hrem1).map fun U ↦
                      let E_add := U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
                      { cs with
                        E' := E'_1 ∪ E_add
                        E_rem := E_rem1 \ U
                        remBudget := 0
                        peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                        paused := true }).bind fun cs' ↦
                  (uniformStreamPMF cs'.E_rem).map fun s' ↦
                    (cs'.toLocal (s'.take cs'.remBudget), (s'.drop cs'.remBudget).toFinset)
              else
                (PMF.pure cs).bind fun cs' ↦
                  (uniformStreamPMF cs'.E_rem).map fun s' ↦
                    (cs'.toLocal (s'.take cs'.remBudget), (s'.drop cs'.remBudget).toFinset))
              s_A.toFinset := by
          intro s_A hs_A
          rw [PMF.mem_support_map_iff] at hs_A
          rcases hs_A with ⟨s0, hs0, rfl⟩
          rcases (mem_support_uniformStreamPMF _).1 hs0 with ⟨hs0nd, hs0tf⟩
          have hs0len : s0.length = cs.E_rem.card := by
            rw [← hs0tf, List.toFinset_card_of_nodup hs0nd]
          have hsAlen : (s0.take n_A).length = n_A :=
            List.length_take_of_le (hnA_le.trans_eq hs0len.symm)
          set E_A := (s0.take n_A).toFinset
          have hEAsub : E_A ⊆ cs.E_rem := fun e he ↦
            hs0tf ▸ List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 he))
          have hEAcard : E_A.card = n_A := by
            rw [List.toFinset_card_of_nodup hs0nd.take, hsAlen]
          set E_rem1 := cs.E_rem \ E_A
          set remB1 := cs.remBudget - n_A
          have hErem1_card : E_rem1.card = cs.E_rem.card - n_A := by
            rw [Finset.card_sdiff_of_subset hEAsub, hEAcard]
          have hrem1 : remB1 ≤ E_rem1.card := by omega
          dsimp only
          rw [dite_eq_left hrem1]
          have htake_app : ∀ s₁ ∈ (uniformStreamPMF E_rem1).support,
              ((s0.take n_A ++ s₁).take cs.remBudget).length = cs.remBudget ∧
              ((s0.take n_A ++ s₁).take cs.remBudget).take n_A = s0.take n_A ∧
              ((s0.take n_A ++ s₁).take cs.remBudget).drop n_A = s₁.take remB1 ∧
              ((s0.take n_A ++ s₁).drop cs.remBudget) = s₁.drop remB1 := by
            intro s₁ hs₁
            rcases (mem_support_uniformStreamPMF _).1 hs₁ with ⟨hs₁nd, hs₁tf⟩
            have hs₁len : s₁.length = E_rem1.card := by
              rw [← hs₁tf, List.toFinset_card_of_nodup hs₁nd]
            have h1 : (s0.take n_A ++ s₁).take cs.remBudget =
                s0.take n_A ++ s₁.take remB1 := by
              rw [List.take_append, List.take_of_length_le (hsAlen.le.trans hnA_le_bud), hsAlen]
            have h2 : ((s0.take n_A ++ s₁).take cs.remBudget).length = cs.remBudget := by
              rw [h1, List.length_append, hsAlen,
                List.length_take_of_le (hrem1.trans_eq hs₁len.symm)]
              omega
            refine ⟨h2, ?_, ?_, ?_⟩
            · rw [h1, List.take_left' hsAlen]
            · rw [h1, List.drop_left' hsAlen]
            · rw [List.drop_append, List.drop_of_length_le (hsAlen.le.trans hnA_le_bud),
                List.nil_append, hsAlen]
          -- Helper for the 2 pause-absorption branches (`|E_A_rel| < 2 ξ` or `¬ hp`):
          have hpause_branch : (E'_1 : Finset (V × V)) →
              (uniformStreamPMF E_rem1).bind (fun s₁ ↦
                PMF.pure
                  ({ cs.toLocal ((s0.take n_A ++ s₁).take cs.remBudget) with
                     E' := E'_1 ∪ ((s₁.take remB1).filter fun e ↦
                       decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                     s_cur := []
                     peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                     paused := true },
                   (s₁.drop remB1).toFinset)) =
              ((uniformSubsetPMF E_rem1 remB1 hrem1).map fun U ↦
                { cs with
                  E' := E'_1 ∪ (U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T)
                  E_rem := E_rem1 \ U, remBudget := 0
                  peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                  paused := true }).bind fun cs' ↦
                (uniformStreamPMF cs'.E_rem).map fun s' ↦
                  (cs'.toLocal (s'.take cs'.remBudget), (s'.drop cs'.remBudget).toFinset) := by
            intro E'_1
            rw [PMF.bind_map]
            simp only [Function.comp_def]
            have hdrop_rhs : (uniformSubsetPMF E_rem1 remB1 hrem1).bind (fun U ↦
                (uniformStreamPMF (E_rem1 \ U)).map fun s' ↦
                  (({ cs with
                      E' := E'_1 ∪ (U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T)
                      E_rem := E_rem1 \ U, remBudget := 0
                      peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                      paused := true } : MPCCoupledState V).toLocal (s'.take 0),
                    (s'.drop 0).toFinset)) =
                (uniformSubsetPMF E_rem1 remB1 hrem1).map fun U ↦
                  (({ cs with
                      E' := E'_1 ∪ (U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T)
                      E_rem := E_rem1 \ U, remBudget := 0
                      peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                      paused := true } : MPCCoupledState V).toLocal [], E_rem1 \ U) := by
              rw [PMF.map]; congr 1; funext U; exact hdrop_zero _ rfl
            rw [hdrop_rhs]
            have hcoup1 := congrArg (PMF.map fun p : List (V × V) × Finset (V × V) ↦
              (({ cs with
                  E' := E'_1 ∪ (p.1.toFinset.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T)
                  E_rem := p.2, remBudget := 0
                  peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                  paused := true } : MPCCoupledState V).toLocal [], p.2))
              (uniformStreamPMF_take_drop_coupling E_rem1 hrem1)
            rw [PMF.map_bind, PMF.map_comp] at hcoup1
            have hcollapse : (uniformSubsetPMF E_rem1 remB1 hrem1).bind (fun U ↦
                ((uniformStreamPMF U).map fun s_U ↦ (s_U, E_rem1 \ U)).map
                  fun p : List (V × V) × Finset (V × V) ↦
                    (({ cs with
                        E' := E'_1 ∪ (p.1.toFinset.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T)
                        E_rem := p.2, remBudget := 0
                        peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                        paused := true } : MPCCoupledState V).toLocal [], p.2)) =
                (uniformSubsetPMF E_rem1 remB1 hrem1).map fun U ↦
                  (({ cs with
                      E' := E'_1 ∪ (U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T)
                      E_rem := E_rem1 \ U, remBudget := 0
                      peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                      paused := true } : MPCCoupledState V).toLocal [], E_rem1 \ U) := by
              rw [PMF.map]; congr 1; funext U
              rw [PMF.map_comp]; ext y; simp only [Function.comp_apply]
              rw [PMF.map_apply, PMF.pure_apply]
              have hconst : ∀ s_U ∈ (uniformStreamPMF U).support,
                  (({ cs with
                      E' := E'_1 ∪ (s_U.toFinset.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T)
                      E_rem := E_rem1 \ U, remBudget := 0
                      peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                      paused := true } : MPCCoupledState V).toLocal [], E_rem1 \ U) =
                  (({ cs with
                      E' := E'_1 ∪ (U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T)
                      E_rem := E_rem1 \ U, remBudget := 0
                      peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                      paused := true } : MPCCoupledState V).toLocal [], E_rem1 \ U) :=
                fun s_U hs_U ↦ by rw [((mem_support_uniformStreamPMF U).1 hs_U).2]
              by_cases hy : y = (({ cs with
                      E' := E'_1 ∪ (U.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T)
                      E_rem := E_rem1 \ U, remBudget := 0
                      peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                      paused := true } : MPCCoupledState V).toLocal [], E_rem1 \ U)
              · rw [ite_eq_left hy]
                refine (tsum_congr fun s_U ↦ ?_).trans (PMF.tsum_coe (uniformStreamPMF U))
                by_cases hs_U : s_U ∈ (uniformStreamPMF U).support
                · dsimp only [Function.comp_apply]; simp only [hconst s_U hs_U, hy, ↓reduceIte]
                · rw [(PMF.apply_eq_zero_iff _ _).2 hs_U, ite_self]
              · rw [ite_eq_right hy]
                refine tsum_eq_zero_iff.2 fun s_U ↦ ?_
                by_cases hs_U : s_U ∈ (uniformStreamPMF U).support
                · dsimp only [Function.comp_apply]; simp only [hconst s_U hs_U, hy, ↓reduceIte]
                · rw [(PMF.apply_eq_zero_iff _ _).2 hs_U, ite_self]
            rw [← hcollapse, hcoup1, PMF.map]
            congr 1; funext s₁
            have hfilt_eq : ((s₁.take remB1).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset =
                (s₁.take remB1).toFinset.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T := by
              ext e; simp [Finset.mem_product]
            simp only [Function.comp_apply, hfilt_eq]; rfl
          set E_A_rel := E_A.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
          set E'_1 := cs.E' ∪ E_A_rel
          by_cases h2xi : (E_A_rel.card : ℝ) < 2 * threshold (Fintype.card V) ε
          · rw [ite_eq_left h2xi]
            refine Eq.trans ?_ (hpause_branch E'_1)
            ext y; rw [PMF.bind_apply, PMF.bind_apply]
            refine tsum_congr fun s₁ ↦ ?_
            by_cases hs₁ : s₁ ∈ (uniformStreamPMF E_rem1).support
            · rcases htake_app s₁ hs₁ with ⟨hlen, htkA, hdrpA, hdrpB⟩
              have htkA' : ((s0.take n_A ++ s₁).take cs.remBudget).take
                  (mpcBatchSize n_cap (Fintype.card V) ε) = s0.take n_A := htkA
              have hdrpA' : ((s0.take n_A ++ s₁).take cs.remBudget).drop
                  (mpcBatchSize n_cap (Fintype.card V) ε) = s₁.take remB1 := hdrpA
              congr 1
              rw [mpcLocalStepPMF_of_ge_batch c ε n_cap remOther hh hemp
                (by simpa [MPCCoupledState.toLocal, hlen] using hlt)]
              simp only [MPCCoupledState.toLocal, hlen, ↓reduceIte, htkA', hdrpA',
                hdrpB, E_A, E_A_rel, E'_1, h2xi, pmf_map_pure]
              congr 2
            · rw [(PMF.apply_eq_zero_iff _ _).2 hs₁, zero_mul, zero_mul]
          · rw [ite_eq_right h2xi]
            set s_est := (1 - ε) * ((E_A_rel.card : ℝ) / (n_A : ℝ)) * (cs.E_rem.card : ℝ) +
              (cs.E'.card : ℝ)
            set p_raw := (n_cap : ℝ) * threshold (Fintype.card V) ε / ((1 - ε) * s_est)
            by_cases hp : p_raw < 1 ∧ 0 ≤ p_raw
            · rw [dite_eq_left hp]
              -- Branch 4: commute `bernoulliSubsetPMF`/`poissonBinomial` with `uniformStreamPMF
              -- E_rem1`
              -- and apply `uniformStreamPMF_split_stopping` on `splitAfterCount (cs.S ×ˢ cs.T) x`!
              set p : I := ⟨p_raw, hp.2, hp.1.le⟩
              set n_est := Nat.floor (s_est - (E'_1.card : ℝ))
              set est := s_est / Real.sqrt ((cs.S.card : ℝ) * (cs.T.card : ℝ))
              set best := if est > cs.bestEst then (cs.S, cs.T, est)
                else (cs.bestS, cs.bestT, cs.bestEst)
              have hm_eq : cs.remBudget + remOther = cs.E_rem.card := by omega
              have hlhs_comm : (uniformStreamPMF E_rem1).bind (fun s₁ ↦
                  (mpcLocalStepPMF c ε n_cap remOther
                      (cs.toLocal ((s0.take n_A ++ s₁).take cs.remBudget))).map fun loc' ↦
                    (loc', ((s0.take n_A ++ s₁).drop cs.remBudget).toFinset)) =
                  (bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
                    (poissonBinomial (List.replicate n_est p)).bind fun x ↦
                      (uniformStreamPMF E_rem1).map fun s₁ ↦
                        if x ≤ ((s₁.take remB1).filter fun e ↦
                            decide (e ∈ cs.S ×ˢ cs.T)).length then
                          let sp := splitAfterCount (cs.S ×ˢ cs.T) x (s₁.take remB1)
                          let H₂ := (sp.1.filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                          let H := H₁ ∪ H₂
                          let next := vsetsUpdate (digraphOfEdges H) c ε cs.S cs.T
                          ({ S := next.1, T := next.2, bestS := best.1, bestT := best.2.1,
                             bestEst := best.2.2,
                             E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
                             s_cur := sp.2,
                             peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                             paused := false, halted := false },
                           (s₁.drop remB1).toFinset)
                        else
                          let E_add := ((s₁.take remB1).filter fun e ↦
                            decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                          ({ cs.toLocal [] with
                             E' := E'_1 ∪ E_add,
                             peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                             paused := true },
                           (s₁.drop remB1).toFinset) := by
                have hstep_s1 : ∀ s₁ ∈ (uniformStreamPMF E_rem1).support,
                    (mpcLocalStepPMF c ε n_cap remOther
                        (cs.toLocal ((s0.take n_A ++ s₁).take cs.remBudget))).map (fun loc' ↦
                      (loc', ((s0.take n_A ++ s₁).drop cs.remBudget).toFinset)) =
                    (bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
                      (poissonBinomial (List.replicate n_est p)).map fun x ↦
                        if x ≤ ((s₁.take remB1).filter fun e ↦
                            decide (e ∈ cs.S ×ˢ cs.T)).length then
                          let sp := splitAfterCount (cs.S ×ˢ cs.T) x (s₁.take remB1)
                          let H₂ := (sp.1.filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                          let H := H₁ ∪ H₂
                          let next := vsetsUpdate (digraphOfEdges H) c ε cs.S cs.T
                          ({ S := next.1, T := next.2, bestS := best.1, bestT := best.2.1,
                             bestEst := best.2.2,
                             E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
                             s_cur := sp.2,
                             peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                             paused := false, halted := false },
                           (s₁.drop remB1).toFinset)
                        else
                          let E_add := ((s₁.take remB1).filter fun e ↦
                            decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                          ({ cs.toLocal [] with
                             E' := E'_1 ∪ E_add,
                             peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                             paused := true },
                           (s₁.drop remB1).toFinset) := by
                  intro s₁ hs₁
                  rcases htake_app s₁ hs₁ with ⟨hlen, htkA, hdrpA, hdrpB⟩
                  have htkA' : ((s0.take n_A ++ s₁).take cs.remBudget).take
                      (mpcBatchSize n_cap (Fintype.card V) ε) = s0.take n_A := htkA
                  have hdrpA' : ((s0.take n_A ++ s₁).take cs.remBudget).drop
                      (mpcBatchSize n_cap (Fintype.card V) ε) = s₁.take remB1 := hdrpA
                  rw [mpcLocalStepPMF_of_ge_batch c ε n_cap remOther hh hemp
                    (by simpa [MPCCoupledState.toLocal, hlen] using hlt)]
                  simp only [MPCCoupledState.toLocal, hlen, ↓reduceIte, htkA',
                    hdrpA', hdrpB, hm_eq, E_A, E_A_rel, E'_1, h2xi]
                  rw [dite_eq_left hp]
                  simp only [PMF.map_bind, PMF.map_comp]
                  congr 1; funext H₁; congr 1; funext x
                  simp only [Function.comp_apply]
                  have hdec : (fun e : V × V ↦ @decide (e ∈ cs.S ×ˢ cs.T)
                      (Finset.decidableMem e ((cs.toLocal
                        ((s0.take n_A ++ s₁).take cs.remBudget)).S ×ˢ
                        (cs.toLocal ((s0.take n_A ++ s₁).take cs.remBudget)).T))) =
                      (fun e : V × V ↦ decide (e ∈ cs.S ×ˢ cs.T)) :=
                    funext fun _ ↦ decide_eq_decide.2 Iff.rfl
                  simp only [hdec]
                  by_cases hx : x ≤ ((s₁.take remB1).filter fun e ↦
                      decide (e ∈ cs.S ×ˢ cs.T)).length
                  · simp only [hx, ↓reduceIte, best, est, s_est, n_A, E_A_rel, E_A]
                  · simp only [hx, ↓reduceIte]
                ext y
                rw [PMF.bind_apply]
                have hcongr : (∑' s₁, uniformStreamPMF E_rem1 s₁ *
                    ((mpcLocalStepPMF c ε n_cap remOther
                        (cs.toLocal ((s0.take n_A ++ s₁).take cs.remBudget))).map fun loc' ↦
                      (loc', ((s0.take n_A ++ s₁).drop cs.remBudget).toFinset)) y) =
                    ∑' s₁, uniformStreamPMF E_rem1 s₁ *
                      ((bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
                        (poissonBinomial (List.replicate n_est p)).map fun x ↦
                          if x ≤ ((s₁.take remB1).filter fun e ↦
                            decide (e ∈ cs.S ×ˢ cs.T)).length then
                            let sp := splitAfterCount (cs.S ×ˢ cs.T) x (s₁.take remB1)
                            let H₂ := (sp.1.filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                            let H := H₁ ∪ H₂
                            let next := vsetsUpdate (digraphOfEdges H) c ε cs.S cs.T
                            ({ S := next.1, T := next.2, bestS := best.1, bestT := best.2.1,
                               bestEst := best.2.2,
                               E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
                               s_cur := sp.2,
                               peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                               paused := false, halted := false },
                             (s₁.drop remB1).toFinset)
                          else
                            let E_add := ((s₁.take remB1).filter fun e ↦
                              decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                            ({ cs.toLocal [] with
                               E' := E'_1 ∪ E_add,
                               peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                               paused := true },
                             (s₁.drop remB1).toFinset)) y := by
                  refine tsum_congr fun s₁ ↦ ?_
                  by_cases hs₁ : s₁ ∈ (uniformStreamPMF E_rem1).support
                  · rw [hstep_s1 s₁ hs₁]
                  · rw [(PMF.apply_eq_zero_iff _ _).2 hs₁, zero_mul, zero_mul]
                rw [hcongr]
                -- Commute `uniformStreamPMF E_rem1` inside `bernoulliSubsetPMF` and
                -- `poissonBinomial`:
                simp only [PMF.bind_apply, PMF.map_apply]
                simp_rw [← ENNReal.tsum_mul_left, ← mul_assoc]
                rw [tsum_comm]
                refine tsum_congr fun H₁ ↦ ?_
                simp_rw [mul_comm (uniformStreamPMF E_rem1 _) (bernoulliSubsetPMF E'_1 p H₁),
                  mul_assoc (bernoulliSubsetPMF E'_1 p H₁), ENNReal.tsum_mul_left]
                congr 1
                simp_rw [← ENNReal.tsum_mul_left]
                rw [tsum_comm]
                refine tsum_congr fun x ↦ ?_
                refine tsum_congr fun s₁ ↦ ?_
                split_ifs <;> simp [mul_comm]
              rw [hlhs_comm, PMF.bind_bind]
              congr 1; funext H₁
              rw [PMF.bind_bind]
              congr 1; funext x
              rw [PMF.bind_map]
              -- Now prove the core per-`(H₁, x)` stream identity using
              -- `uniformStreamPMF_eq_split_append`
              -- on the stopping rule `f_x s₁ := if x ≤ ((s₁.take remB1).filter ...).length then
              -- splitAfterCount ... s₁ else (s₁.take remB1, s₁.drop remB1)`!
              let f_x : List (V × V) → List (V × V) × List (V × V) := fun s₁ ↦
                if x ≤ ((s₁.take remB1).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).length then
                  splitAfterCount (cs.S ×ˢ cs.T) x s₁
                else (s₁.take remB1, s₁.drop remB1)
              have hfx_app : ∀ s₁, (f_x s₁).1 ++ (f_x s₁).2 = s₁ := fun s₁ ↦ by
                dsimp only [f_x]; split_ifs
                · exact splitAfterCount_append _ _ _
                · exact List.take_append_drop _ _
              have hfx_stop : ∀ p q q' : List (V × V), f_x (p ++ q) = (p, q) → q'.Nodup →
                  q'.toFinset = q.toFinset → f_x (p ++ q') = (p, q') := by
                intro p0 q0 q1 hpq _ hqf
                dsimp only [f_x] at hpq ⊢
                by_cases hcond : x ≤ (((p0 ++ q0).take remB1).filter fun e ↦
                    decide (e ∈ cs.S ×ˢ cs.T)).length
                · rw [ite_eq_left hcond] at hpq
                  have hsp := splitAfterCount_take_of_le (cs.S ×ˢ cs.T) x remB1 (p0 ++ q0) hcond
                  have hp_len : p0.length ≤ remB1 := by rw [← (Prod.mk.inj hpq).1]; exact hsp.1
                  have hfilt_p : (p0.filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).length ≥ x := by
                    have h1 := splitAfterCount_fst_filter (cs.S ×ˢ cs.T) x (p0 ++ q0)
                    rw [hpq] at h1
                    have h2 : x ≤ ((p0 ++ q0).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).length := by
                      have hsub : ((p0 ++ q0).take remB1).filter (fun e ↦ decide (e ∈ cs.S ×ˢ cs.T))
                          <+: (p0 ++ q0).filter (fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)) :=
                        (List.take_prefix remB1 (p0 ++ q0)).filter _
                      exact hcond.trans hsub.length_le
                    rw [h1, List.length_take_of_le h2]
                  have hcond' : x ≤ (((p0 ++ q1).take remB1).filter fun e ↦
                      decide (e ∈ cs.S ×ˢ cs.T)).length := by
                    have hpref : p0 <+: (p0 ++ q1).take remB1 := by
                      rw [List.take_append, List.take_of_length_le hp_len]
                      exact List.prefix_append _ _
                    have hfl : p0.filter (fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)) <+:
                        ((p0 ++ q1).take remB1).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T) :=
                      hpref.filter _
                    exact hfilt_p.trans hfl.length_le
                  rw [ite_eq_left hcond']
                  exact splitAfterCount_stopping (cs.S ×ˢ cs.T) x p0 q0 q1 hpq hqf
                · rw [ite_eq_right hcond] at hpq
                  have htk : (p0 ++ q0).take remB1 = p0 := (Prod.mk.inj hpq).1
                  have hp_eq : p0.length = remB1 ∨ q0 = [] := by
                    by_cases hle : remB1 ≤ p0.length
                    · left
                      have h1 : p0.take remB1 = p0 := by
                        simpa [List.take_append_of_le_length hle] using htk
                      have h2 := congrArg List.length h1
                      rw [List.length_take, min_eq_left hle] at h2; exact h2.symm
                    · right
                      have h2 := congrArg List.length htk
                      rw [List.length_take, List.length_append] at h2
                      exact List.eq_nil_of_length_eq_zero (by omega)
                  rcases hp_eq with hplen | rfl
                  · have htk' : (p0 ++ q1).take remB1 = p0 := List.take_left' hplen
                    have hcond' : ¬ (x ≤ (((p0 ++ q1).take remB1).filter fun e ↦
                        decide (e ∈ cs.S ×ˢ cs.T)).length) := by
                      rw [htk']; rwa [htk] at hcond
                    rw [ite_eq_right hcond', htk', List.drop_left' hplen]
                  · have hq10 : q1 = [] := (List.toFinset_eq_empty_iff q1).1 (by simpa using hqf)
                    subst hq10
                    rw [ite_eq_right hcond]; exact hpq
              have hsp_fx := uniformStreamPMF_eq_split_append E_rem1 f_x hfx_app hfx_stop
              let mkLHS : List (V × V) → MPCLocalState V × Finset (V × V) := fun s₁ ↦
                if x ≤ ((s₁.take remB1).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).length then
                  let sp := splitAfterCount (cs.S ×ˢ cs.T) x (s₁.take remB1)
                  let H₂ := (sp.1.filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                  let next := vsetsUpdate (digraphOfEdges (H₁ ∪ H₂)) c ε cs.S cs.T
                  ({
                    S := next.1, T := next.2, bestS := best.1, bestT := best.2.1,
                    bestEst := best.2.2,
                    E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
                    s_cur := sp.2,
                    peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                    paused := false, halted := false },
                   (s₁.drop remB1).toFinset)
                else
                  let E_add := ((s₁.take remB1).filter fun e ↦
                    decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                  ({ cs.toLocal [] with
                    E' := E'_1 ∪ E_add,
                    peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                    paused := true },
                   (s₁.drop remB1).toFinset)
              let mkCS : List (V × V) → MPCCoupledState V := fun s₁ ↦
                if x ≤ ((s₁.take remB1).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).length then
                  let sp := splitAfterCount (cs.S ×ˢ cs.T) x s₁
                  let H₂ := (sp.1.filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                  let next := vsetsUpdate (digraphOfEdges (H₁ ∪ H₂)) c ε cs.S cs.T
                  {
                    S := next.1, T := next.2, bestS := best.1, bestT := best.2.1,
                    bestEst := best.2.2,
                    E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
                    E_rem := sp.2.toFinset, remBudget := remB1 - sp.1.length,
                    peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                    paused := false, halted := false }
                else
                  let E_add := ((s₁.take remB1).filter fun e ↦
                    decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                  { cs with
                    E' := E'_1 ∪ E_add, E_rem := (s₁.drop remB1).toFinset,
                    remBudget := 0,
                    peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                    paused := true }
              change (uniformStreamPMF E_rem1).map mkLHS =
                (uniformStreamPMF E_rem1).bind fun s₁ ↦
                  (uniformStreamPMF (mkCS s₁).E_rem).map fun s' ↦
                    ((mkCS s₁).toLocal (s'.take (mkCS s₁).remBudget),
                      (s'.drop (mkCS s₁).remBudget).toFinset)
              conv_lhs => rw [hsp_fx]
              conv_rhs => rw [hsp_fx]
              rw [PMF.map_bind, PMF.bind_bind]
              ext y
              rw [PMF.bind_apply, PMF.bind_apply]
              refine tsum_congr fun p0 ↦ ?_
              by_cases hp0 : p0 ∈ ((uniformStreamPMF E_rem1).map fun s ↦ (f_x s).1).support
              · congr 1
                rw [PMF.mem_support_map_iff] at hp0
                rcases hp0 with ⟨s0, hs0, rfl⟩
                have hs0_supp := (mem_support_uniformStreamPMF E_rem1).1 hs0
                have hfx_p : ∀ q ∈ (uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset)).support,
                    f_x ((f_x s0).1 ++ q) = ((f_x s0).1, q) := fun q hq ↦ by
                  have hqf : q.toFinset = (f_x s0).2.toFinset := by
                    rw [((mem_support_uniformStreamPMF _).1 hq).2]
                    have happ := hfx_app s0
                    have hnd := happ ▸ hs0_supp.1
                    have hdisj : Disjoint (f_x s0).1.toFinset (f_x s0).2.toFinset := by
                      rw [Finset.disjoint_left]
                      intro a ha1 ha2
                      exact (List.nodup_append.1 hnd).2.2 a (List.mem_toFinset.1 ha1) a
                        (List.mem_toFinset.1 ha2) rfl
                    have hu : (f_x s0).1.toFinset ∪ (f_x s0).2.toFinset = E_rem1 := by
                      rw [← List.toFinset_append, happ, hs0_supp.2]
                    ext a; simp only [Finset.mem_sdiff]
                    exact ⟨fun ⟨haE, hnot⟩ ↦ (Finset.mem_union.1 (hu.symm ▸ haE)).resolve_left hnot,
                      fun ha2 ↦ ⟨hu ▸ Finset.mem_union_right _ ha2,
                        fun h1 ↦ Finset.disjoint_left.1 hdisj h1 ha2⟩⟩
                  exact hfx_stop (f_x s0).1 (f_x s0).2 q (by rw [hfx_app s0])
                    ((mem_support_uniformStreamPMF _).1 hq).1 hqf
                by_cases hcond0 : x ≤ ((s0.take remB1).filter fun e ↦
                    decide (e ∈ cs.S ×ˢ cs.T)).length
                · have hsp0 := splitAfterCount_take_of_le (cs.S ×ˢ cs.T) x remB1 s0 hcond0
                  have hp0_eq : (f_x s0).1 = (splitAfterCount (cs.S ×ˢ cs.T) x s0).1 := by
                    dsimp only [f_x]; rw [ite_eq_left hcond0]
                  have hcond_q : ∀ q ∈ (uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset)).support,
                      x ≤ ((((f_x s0).1 ++ q).take remB1).filter fun e ↦
                        decide (e ∈ cs.S ×ˢ cs.T)).length ∧
                      splitAfterCount (cs.S ×ˢ cs.T) x ((f_x s0).1 ++ q) = ((f_x s0).1, q) := by
                    intro q hq
                    have hfq := hfx_p q hq
                    have h1 : x ≤ ((f_x s0).1.filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).length := by
                      rw [hp0_eq, splitAfterCount_fst_filter]
                      have h2 : x ≤ (s0.filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).length :=
                        hcond0.trans ((List.take_prefix remB1 s0).filter _).length_le
                      rw [List.length_take_of_le h2]
                    have hpref : (f_x s0).1 <+: ((f_x s0).1 ++ q).take remB1 := by
                      rw [List.take_append, List.take_of_length_le (hp0_eq ▸ hsp0.1)]
                      exact List.prefix_append _ _
                    have hcq : x ≤ ((((f_x s0).1 ++ q).take remB1).filter fun e ↦
                        decide (e ∈ cs.S ×ˢ cs.T)).length := h1.trans (hpref.filter _).length_le
                    dsimp only [f_x] at hfq; rw [ite_eq_left hcq] at hfq
                    exact ⟨hcq, hfq⟩
                  let mkPeel : List (V × V) → MPCLocalState V × Finset (V × V) := fun q' ↦
                    let H₂ := ((f_x s0).1.filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                    let next := vsetsUpdate (digraphOfEdges (H₁ ∪ H₂)) c ε cs.S cs.T
                    ({ S := next.1, T := next.2, bestS := best.1, bestT := best.2.1,
                       bestEst := best.2.2,
                       E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
                       s_cur := q'.take (remB1 - (f_x s0).1.length),
                       peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                       paused := false, halted := false },
                     (q'.drop (remB1 - (f_x s0).1.length)).toFinset)
                  have hRHS_q : ∀ q ∈ (uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset)).support,
                      (uniformStreamPMF (mkCS ((f_x s0).1 ++ q)).E_rem).map (fun s' ↦
                        ((mkCS ((f_x s0).1 ++ q)).toLocal
                            (s'.take (mkCS ((f_x s0).1 ++ q)).remBudget),
                          (s'.drop (mkCS ((f_x s0).1 ++ q)).remBudget).toFinset)) =
                      (uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset)).map mkPeel := by
                    intro q hq
                    rcases hcond_q q hq with ⟨hcq, hspq⟩
                    have hqtf := ((mem_support_uniformStreamPMF _).1 hq).2
                    dsimp only [mkCS, mkPeel]; rw [ite_eq_left hcq, hspq, hqtf]; rfl
                  have hLHS_q : ∀ q ∈ (uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset)).support,
                      mkLHS ((f_x s0).1 ++ q) = mkPeel q := by
                    intro q hq
                    rcases hcond_q q hq with ⟨hcq, hspq⟩
                    have htk_sp := splitAfterCount_take_of_le (cs.S ×ˢ cs.T) x remB1
                      ((f_x s0).1 ++ q) hcq
                    rw [hspq] at htk_sp
                    have hdrp : ((f_x s0).1 ++ q).drop remB1 =
                        q.drop (remB1 - (f_x s0).1.length) := by
                      rw [List.drop_append, List.drop_of_length_le htk_sp.1, List.nil_append]
                    dsimp only [mkLHS, mkPeel]
                    rw [ite_eq_left hcq, htk_sp.2.1, htk_sp.2.2, hdrp]
                  rw [PMF.map_comp, PMF.bind_map, PMF.map_apply, PMF.bind_apply]
                  simp only [Function.comp_apply]
                  have hrhs_c : (∑' q, uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset) q *
                      ((uniformStreamPMF (mkCS ((f_x s0).1 ++ q)).E_rem).map (fun s' ↦
                        ((mkCS ((f_x s0).1 ++ q)).toLocal
                            (s'.take (mkCS ((f_x s0).1 ++ q)).remBudget),
                          (s'.drop (mkCS ((f_x s0).1 ++ q)).remBudget).toFinset)) y)) =
                      ((uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset)).map mkPeel) y := by
                    have ht : ∀ q, uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset) q *
                        ((uniformStreamPMF (mkCS ((f_x s0).1 ++ q)).E_rem).map (fun s' ↦
                          ((mkCS ((f_x s0).1 ++ q)).toLocal
                              (s'.take (mkCS ((f_x s0).1 ++ q)).remBudget),
                            (s'.drop (mkCS ((f_x s0).1 ++ q)).remBudget).toFinset)) y) =
                        uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset) q *
                          ((uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset)).map mkPeel y) :=
                            fun q ↦ by
                      by_cases hq : q ∈ (uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset)).support
                      · rw [hRHS_q q hq]
                      · rw [(PMF.apply_eq_zero_iff _ _).2 hq, zero_mul, zero_mul]
                    simp_rw [ht, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
                  rw [hrhs_c, PMF.map_apply]
                  refine tsum_congr fun q ↦ ?_
                  by_cases hq : q ∈ (uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset)).support
                  · simp only [hLHS_q q hq]
                    split_ifs <;> rfl
                  · rw [(PMF.apply_eq_zero_iff _ _).2 hq, ite_self, ite_self]
                · have hp0_eq : (f_x s0).1 = s0.take remB1 := by
                    dsimp only [f_x]; rw [ite_eq_right hcond0]
                  have hs0len : s0.length = E_rem1.card := by
                    rw [← hs0_supp.2, List.toFinset_card_of_nodup hs0_supp.1]
                  have hp0_len : (f_x s0).1.length = remB1 := by
                    rw [hp0_eq]; exact List.length_take_of_le (hrem1.trans_eq hs0len.symm)
                  have hcond_q : ∀ q ∈ (uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset)).support,
                      ((f_x s0).1 ++ q).take remB1 = (f_x s0).1 ∧
                      ((f_x s0).1 ++ q).drop remB1 = q ∧
                      ¬ (x ≤ ((((f_x s0).1 ++ q).take remB1).filter fun e ↦
                        decide (e ∈ cs.S ×ˢ cs.T)).length) := fun q _ ↦ by
                    refine ⟨List.take_left' hp0_len, List.drop_left' hp0_len, ?_⟩
                    rw [List.take_left' hp0_len, hp0_eq]; exact hcond0
                  set target : MPCLocalState V × Finset (V × V) :=
                    ({ cs.toLocal [] with
                       E' := E'_1 ∪ ((f_x s0).1.filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
                       peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget)
                       paused := true },
                     E_rem1 \ (f_x s0).1.toFinset)
                  rw [PMF.map_comp, PMF.bind_map, PMF.map_apply, PMF.bind_apply]
                  simp only [Function.comp_apply]
                  have hval : ∀ q ∈ (uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset)).support,
                      mkLHS ((f_x s0).1 ++ q) = target := fun q hq ↦ by
                    rcases hcond_q q hq with ⟨htk, hdrp, hnc⟩
                    have hqtf := ((mem_support_uniformStreamPMF _).1 hq).2
                    dsimp only [mkLHS]; rw [ite_eq_right hnc, htk, hdrp, hqtf]
                  have hrhs_pure : (∑' q, uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset) q *
                      ((uniformStreamPMF (mkCS ((f_x s0).1 ++ q)).E_rem).map (fun s' ↦
                        ((mkCS ((f_x s0).1 ++ q)).toLocal
                            (s'.take (mkCS ((f_x s0).1 ++ q)).remBudget),
                          (s'.drop (mkCS ((f_x s0).1 ++ q)).remBudget).toFinset)) y)) =
                      PMF.pure target y := by
                    have ht : ∀ q, uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset) q *
                        ((uniformStreamPMF (mkCS ((f_x s0).1 ++ q)).E_rem).map (fun s' ↦
                          ((mkCS ((f_x s0).1 ++ q)).toLocal
                              (s'.take (mkCS ((f_x s0).1 ++ q)).remBudget),
                            (s'.drop (mkCS ((f_x s0).1 ++ q)).remBudget).toFinset)) y) =
                        uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset) q * PMF.pure target y := by
                      intro q
                      by_cases hq : q ∈ (uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset)).support
                      · rcases hcond_q q hq with ⟨htk, hdrp, hnc⟩
                        have hqtf := ((mem_support_uniformStreamPMF _).1 hq).2
                        congr 1
                        have hcs_eq : mkCS ((f_x s0).1 ++ q) =
                            { cs with
                              E' := E'_1 ∪ ((f_x s0).1.filter fun e ↦
                                decide (e ∈ cs.S ×ˢ cs.T)).toFinset,
                              E_rem := E_rem1 \ (f_x s0).1.toFinset, remBudget := 0,
                              peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                              paused := true } := by
                          dsimp only [mkCS]; rw [ite_eq_right hnc, htk, hdrp, hqtf]
                        rw [hcs_eq]
                        exact congrFun (congrArg DFunLike.coe (hdrop_zero _ rfl)) y
                      · rw [(PMF.apply_eq_zero_iff _ _).2 hq, zero_mul, zero_mul]
                    simp_rw [ht, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
                  rw [hrhs_pure, PMF.pure_apply]
                  by_cases hy : y = target
                  · rw [ite_eq_left hy]
                    refine (tsum_congr fun q ↦ ?_).trans
                      (PMF.tsum_coe (uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset)))
                    by_cases hq : q ∈ (uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset)).support
                    · simp only [hval q hq, hy, ↓reduceIte]
                    · rw [(PMF.apply_eq_zero_iff _ _).2 hq, ite_self]
                  · rw [ite_eq_right hy]
                    refine tsum_eq_zero_iff.2 fun q ↦ ?_
                    by_cases hq : q ∈ (uniformStreamPMF (E_rem1 \ (f_x s0).1.toFinset)).support
                    · simp only [hval q hq, hy, ↓reduceIte]
                    · rw [(PMF.apply_eq_zero_iff _ _).2 hq, ite_self]
              · rw [(PMF.apply_eq_zero_iff _ _).2 hp0, zero_mul, zero_mul]
            · rw [dite_eq_right hp]
              refine Eq.trans ?_ (hpause_branch E'_1)
              ext y; rw [PMF.bind_apply, PMF.bind_apply]
              refine tsum_congr fun s₁ ↦ ?_
              by_cases hs₁ : s₁ ∈ (uniformStreamPMF E_rem1).support
              · rcases htake_app s₁ hs₁ with ⟨hlen, htkA, hdrpA, hdrpB⟩
                have htkA' : ((s0.take n_A ++ s₁).take cs.remBudget).take
                    (mpcBatchSize n_cap (Fintype.card V) ε) = s0.take n_A := htkA
                have hdrpA' : ((s0.take n_A ++ s₁).take cs.remBudget).drop
                    (mpcBatchSize n_cap (Fintype.card V) ε) = s₁.take remB1 := hdrpA
                have hm_eq : cs.remBudget + remOther = cs.E_rem.card := by omega
                congr 1
                rw [mpcLocalStepPMF_of_ge_batch c ε n_cap remOther hh hemp
                  (by simpa [MPCCoupledState.toLocal, hlen] using hlt)]
                simp only [MPCCoupledState.toLocal, hlen, ↓reduceIte, htkA', hdrpA',
                  hdrpB, hm_eq, E_A, E_A_rel, E'_1, h2xi]
                rw [dite_eq_right hp, pmf_map_pure]
                congr 2
              · rw [(PMF.apply_eq_zero_iff _ _).2 hs₁, zero_mul, zero_mul]
        -- Now conclude by collapsing `s_A ↦ s_A.toFinset` via `htake_A`!
        conv_lhs => rw [← htake_A, PMF.bind_map, PMF.bind_bind]
        ext y
        rw [PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun s_A ↦ ?_
        by_cases hs_A : s_A ∈ ((uniformStreamPMF cs.E_rem).map fun s ↦ s.take n_A).support
        · rw [hrhs_fn s_A hs_A]
          dsimp only [Function.comp_apply]
          congr 1; split_ifs <;> rfl
        · rw [(PMF.apply_eq_zero_iff _ _).2 hs_A, zero_mul, zero_mul]

/-- **Exact Local Stream-to-Markov Coupling**: running Machine 0's local Algorithm 4 simulation
`mpcLocalRunPMF` on a freshly fetched uniform batch `X ← uniformSubsetPMF E_rel0 fetchCap` (with
local shuffle `s_X ← uniformStreamPMF X`) yields the **exact** same distribution on
`(loc, E_rel0 \ X)` as running `mpcLocalCoupledRunPMF` and sampling the final unread stream. -/
theorem mpcLocalStream_eq_coupled (c ε : ℝ) (n_cap : ℕ) (cs₀ : MPCCoupledState V)
    (hbud : cs₀.remBudget ≤ cs₀.E_rem.card) (k : ℕ) :
    (mpcLocalCoupledRunPMF c ε n_cap cs₀ k).bind (fun cs ↦
      (uniformStreamPMF cs.E_rem).map fun s ↦
        (cs.toLocal (s.take cs.remBudget), (s.drop cs.remBudget).toFinset)) =
    (uniformSubsetPMF cs₀.E_rem cs₀.remBudget hbud).bind fun X ↦
      (uniformStreamPMF X).bind fun s_X ↦
        (mpcLocalRunPMF c ε n_cap (cs₀.E_rem.card - cs₀.remBudget) k (cs₀.toLocal s_X)).map
          fun loc ↦ (loc, cs₀.E_rem \ X) := by
  set remOther := cs₀.E_rem.card - cs₀.remBudget
  have hinv : ∀ m, ∀ cs ∈ (mpcLocalCoupledRunPMF c ε n_cap cs₀ m).support,
      cs.remBudget ≤ cs.E_rem.card ∧ cs.E_rem.card - cs.remBudget = remOther := by
    intro m
    induction m with
    | zero =>
      intro cs hcs; simp only [mpcLocalCoupledRunPMF, PMF.mem_support_pure_iff] at hcs
      subst hcs; exact ⟨hbud, rfl⟩
    | succ m ih =>
      intro cs' hcs'
      rw [mpcLocalCoupledRunPMF, PMF.mem_support_bind_iff] at hcs'
      rcases hcs' with ⟨cs, hcs, hstep⟩
      rcases ih cs hcs with ⟨hb, ho⟩
      rcases mpcLocalCoupledStepPMF_invariants hb ho cs' hstep with ⟨hb', ho', _⟩
      exact ⟨hb', ho'⟩
  induction k with
  | zero =>
    simp only [mpcLocalCoupledRunPMF_zero, mpcLocalRunPMF_zero, PMF.pure_bind]
    have hc := congrArg (PMF.map fun p : List (V × V) × Finset (V × V) ↦
      (cs₀.toLocal p.1, p.2)) (uniformStreamPMF_take_drop_coupling cs₀.E_rem hbud)
    rw [PMF.map_bind, PMF.map_comp] at hc
    change (uniformStreamPMF cs₀.E_rem).map ((fun p : List (V × V) × Finset (V × V) ↦
      (cs₀.toLocal p.1, p.2)) ∘ fun s ↦ (s.take cs₀.remBudget, (s.drop cs₀.remBudget).toFinset)) = _
    rw [← hc]
    congr 1; funext X; rw [PMF.map_comp, PMF.map]
    congr 1; funext s_X; simp only [Function.comp_apply, pmf_map_pure]
  | succ k ih =>
    rw [mpcLocalCoupledRunPMF, PMF.bind_bind]
    have hcomm : (mpcLocalCoupledRunPMF c ε n_cap cs₀ k).bind (fun cs ↦
        (mpcLocalCoupledStepPMF c ε n_cap cs).bind fun cs' ↦
          (uniformStreamPMF cs'.E_rem).map fun s' ↦
            (cs'.toLocal (s'.take cs'.remBudget), (s'.drop cs'.remBudget).toFinset)) =
        (mpcLocalCoupledRunPMF c ε n_cap cs₀ k).bind fun cs ↦
          (uniformStreamPMF cs.E_rem).bind fun s ↦
            (mpcLocalStepPMF c ε n_cap remOther (cs.toLocal (s.take cs.remBudget))).map fun loc' ↦
              (loc', (s.drop cs.remBudget).toFinset) := by
      ext y; rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun cs ↦ ?_
      by_cases hcs : cs ∈ (mpcLocalCoupledRunPMF c ε n_cap cs₀ k).support
      · rcases hinv k cs hcs with ⟨hb, ho⟩
        rw [mpcLocalStep_coupled_commute c ε n_cap remOther cs hb ho]
      · rw [(PMF.apply_eq_zero_iff _ _).2 hcs, zero_mul, zero_mul]
    rw [hcomm]
    have hpull : (mpcLocalCoupledRunPMF c ε n_cap cs₀ k).bind (fun cs ↦
        (uniformStreamPMF cs.E_rem).bind fun s ↦
          (mpcLocalStepPMF c ε n_cap remOther (cs.toLocal (s.take cs.remBudget))).map fun loc' ↦
            (loc', (s.drop cs.remBudget).toFinset)) =
        ((mpcLocalCoupledRunPMF c ε n_cap cs₀ k).bind fun cs ↦
          (uniformStreamPMF cs.E_rem).map fun s ↦
            (cs.toLocal (s.take cs.remBudget), (s.drop cs.remBudget).toFinset)).bind fun p ↦
          (mpcLocalStepPMF c ε n_cap remOther p.1).map fun loc' ↦ (loc', p.2) := by
      rw [PMF.bind_bind]
      congr 1; funext cs; rw [PMF.bind_map]; rfl
    rw [hpull, ih, PMF.bind_bind]
    congr 1; funext X
    rw [PMF.bind_bind]
    congr 1; funext s_X
    rw [PMF.bind_map, mpcLocalRunPMF_succ, PMF.map_bind]; rfl

end LocalStreamCoupling

end Papers.arxiv_2311_10924

end
