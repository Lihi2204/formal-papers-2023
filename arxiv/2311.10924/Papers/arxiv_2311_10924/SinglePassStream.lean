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
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.PoissonBinomial
public import Papers.arxiv_2311_10924.Defs
public import Papers.arxiv_2311_10924.SinglePassLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 4 (`alg:random`) and Single-Pass Stream Equivalence

Formalizes Algorithm 4 (`alg:random`, `main.tex:463-521`) of `arXiv:2311.10924` together with its
genuine single-pass streaming execution on a uniform random permutation of `edgeFinset G`, its
`Cslib.Streaming.Algorithm` online single-pass edge-by-edge machine, and the exact distributional
coupling between the single-pass stream execution and the set-level Markov chain.

## Main definitions

* `Papers.arxiv_2311_10924.sampleBatchSize`, `tailThresh`: batch size `max 1 ⌈n ξ⌉` and
  tail-absorption threshold `max n_A ⌈2 n_A / (ε (1 - ε))⌉`.
* `Papers.arxiv_2311_10924.SinglePassState`, `singlePassInit`, `algRandomStepPMF`,
  `algRandomRunPMF`, `algRandomPMF`: Algorithm 4 (`alg:random`, `main.tex:463-521`).
* `Papers.arxiv_2311_10924.algRandomStreamStepPMF`, `algRandomStreamRunPMF`,
  `algRandomStreamPMF`: genuine single-pass prefix-consuming stream execution on
  `s ← uniformStreamPMF (edgeFinset G)`.
* `Papers.arxiv_2311_10924.SinglePassOnlinePhase`, `SinglePassOnlineState`,
  `algRandomOnlineAlg`: edge-by-edge `Cslib.Streaming.Algorithm` instantiation of Algorithm 4.

## Main results

* `Papers.arxiv_2311_10924.algRandomStreamRunPMF_eq_bind`: invariant coupling proving that
  conditioning on the algorithm state leaves the unread stream suffix uniformly permuted over
  `st.E_rem`.
* `Papers.arxiv_2311_10924.algRandomStreamPMF_map_fst`: the single-pass random-stream execution
  has the exact same final state distribution as `algRandomPMF`.
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal unitInterval

section SinglePassDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Batch size `n_A = max 1 ⌈n ξ⌉` read from the remaining stream at line 4 of Algorithm 4
(`main.tex:475`). Always positive so division by `n_A` is well-defined for all `n ≥ 1`. -/
@[expose] noncomputable def sampleBatchSize (n : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil ((n : ℝ) * threshold n ε))

/-- Tail-absorption threshold `max n_A ⌈2 n_A / (ε (1 - ε))⌉`: once `|E_rem|` falls at or below
this threshold, Algorithm 4 absorbs all remaining relevant edges into `E'` and solves exactly
(within the `O(n log² n / ε³)` budget for all `ε ∈ (0, 1)`), ensuring `p_A < ε(1 - ε)/2` and
`1 ≤ n_est ≤ |A₁|` whenever sampling continues. -/
@[expose] noncomputable def tailThresh (n : ℕ) (ε : ℝ) : ℕ :=
  max (sampleBatchSize n ε)
    (Nat.ceil (2 * (sampleBatchSize n ε : ℝ) / (ε * (1 - ε))))

/-- `sampleBatchSize n ε` is always positive. -/
theorem sampleBatchSize_pos (n : ℕ) (ε : ℝ) : 0 < sampleBatchSize n ε :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- `sampleBatchSize n ε` never exceeds `tailThresh n ε`. -/
theorem sampleBatchSize_le_tailThresh (n : ℕ) (ε : ℝ) :
    sampleBatchSize n ε ≤ tailThresh n ε :=
  le_max_left _ _

/-- `2 · sampleBatchSize n ε / (ε (1 - ε))` is bounded above by `tailThresh n ε`. -/
theorem two_mul_sampleBatchSize_div_le_tailThresh (n : ℕ) (ε : ℝ) :
    2 * (sampleBatchSize n ε : ℝ) / (ε * (1 - ε)) ≤ (tailThresh n ε : ℝ) := by
  unfold tailThresh
  exact (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))

/-- For `n ≥ 2` and `ε ∈ (0, 1)`, `sampleBatchSize n ε = ⌈n ξ⌉`. -/
theorem sampleBatchSize_eq_ceil {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    sampleBatchSize n ε = Nat.ceil ((n : ℝ) * threshold n ε) := by
  have hlog : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hεsq : ε ^ 2 ≤ 1 := by nlinarith
  have hxi : 30 ≤ threshold n ε := by
    rw [threshold_eq]
    have hnum : 30 ≤ 60 * Real.log (n : ℝ) := by linarith
    have hdiv : 60 * Real.log (n : ℝ) ≤ 60 * Real.log (n : ℝ) / ε ^ 2 :=
      le_div_iff₀ (sq_pos_of_pos hε0) |>.2 (by nlinarith)
    linarith
  have h1 : (1 : ℝ) ≤ (n : ℝ) * threshold n ε := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  exact max_eq_right (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne')

/-- For `n ≥ 2` and `ε ∈ (0, 1)`, `sampleBatchSize n ε ≤ 2 n ξ`. -/
theorem sampleBatchSize_le_two_mul {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (sampleBatchSize n ε : ℝ) ≤ 2 * ((n : ℝ) * threshold n ε) := by
  rw [sampleBatchSize_eq_ceil hn hε0 hε1]
  have hlog : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hεsq : ε ^ 2 ≤ 1 := by nlinarith
  have hxi : 30 ≤ threshold n ε := by
    rw [threshold_eq]
    have hdiv : 60 * Real.log (n : ℝ) ≤ 60 * Real.log (n : ℝ) / ε ^ 2 :=
      le_div_iff₀ (sq_pos_of_pos hε0) |>.2 (by nlinarith)
    linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) * threshold n ε := by nlinarith
  have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (n : ℝ) * threshold n ε)
  linarith

/-- For `n ≥ 2` and `ε ∈ (0, 1)`, `tailThresh n ε ≤ 5 n ξ / (ε (1 - ε))`. -/
theorem tailThresh_le_five_mul {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (tailThresh n ε : ℝ) ≤ 5 * ((n : ℝ) * threshold n ε) / (ε * (1 - ε)) := by
  have h1ε : 0 < 1 - ε := by linarith
  have hden : 0 < ε * (1 - ε) := mul_pos hε0 h1ε
  have hden_le : ε * (1 - ε) ≤ 1 := by nlinarith
  have hlog : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hxi : 30 ≤ threshold n ε := by
    rw [threshold_eq]
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith
    have hdiv : 60 * Real.log (n : ℝ) ≤ 60 * Real.log (n : ℝ) / ε ^ 2 :=
      le_div_iff₀ (sq_pos_of_pos hε0) |>.2 (by nlinarith)
    linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnA_le := sampleBatchSize_le_two_mul hn hε0 hε1
  have hnA_ge1 : (1 : ℝ) ≤ (sampleBatchSize n ε : ℝ) := by
    exact_mod_cast sampleBatchSize_pos n ε
  have h2ge : (sampleBatchSize n ε : ℝ) ≤
      2 * (sampleBatchSize n ε : ℝ) / (ε * (1 - ε)) := by
    rw [le_div_iff₀ hden]; nlinarith
  have hmax : tailThresh n ε =
      Nat.ceil (2 * (sampleBatchSize n ε : ℝ) / (ε * (1 - ε))) := by
    unfold tailThresh
    refine max_eq_right ?_
    have hcm := Nat.ceil_mono h2ge
    rwa [Nat.ceil_natCast] at hcm
  rw [hmax]
  have hlt := Nat.ceil_lt_add_one
    (show (0 : ℝ) ≤ 2 * (sampleBatchSize n ε : ℝ) / (ε * (1 - ε)) by positivity)
  have h1le : (1 : ℝ) ≤ (n : ℝ) * threshold n ε / (ε * (1 - ε)) := by
    rw [one_le_div hden]; nlinarith
  have h2le : 2 * (sampleBatchSize n ε : ℝ) / (ε * (1 - ε)) ≤
      4 * ((n : ℝ) * threshold n ε) / (ε * (1 - ε)) := by
    rw [div_le_div_iff_of_pos_right hden]; linarith
  have hadd : 4 * ((n : ℝ) * threshold n ε) / (ε * (1 - ε)) +
      (n : ℝ) * threshold n ε / (ε * (1 - ε)) =
      5 * ((n : ℝ) * threshold n ε) / (ε * (1 - ε)) := by ring
  linarith

/-- For `1 ≤ n ≤ 30` and `ε ∈ (0, 1)`, `n^2 ≤ tailThresh n ε` (so small graphs fit completely
inside the tail-absorption threshold on iteration 0 with zero failure probability). -/
theorem sq_le_tailThresh_of_le_thirty {n : ℕ} {ε : ℝ} (hn1 : 1 ≤ n) (hn30 : n ≤ 30)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    n ^ 2 ≤ tailThresh n ε := by
  have h1ε : 0 < 1 - ε := by linarith
  have hden : 0 < ε * (1 - ε) := mul_pos hε0 h1ε
  have hden_le : ε * (1 - ε) ≤ 1 / 4 := by nlinarith [sq_nonneg (ε - 1 / 2)]
  by_cases hn2 : 2 ≤ n
  · have hlog : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith
    have hxi : (n : ℝ) ≤ threshold n ε := by
      rw [threshold_eq]
      have hdiv : 60 * Real.log (n : ℝ) ≤ 60 * Real.log (n : ℝ) / ε ^ 2 :=
        le_div_iff₀ (sq_pos_of_pos hε0) |>.2 (by nlinarith)
      have hn30' : (n : ℝ) ≤ 30 := by exact_mod_cast hn30
      linarith
    have hsq : ((n ^ 2 : ℕ) : ℝ) ≤ (sampleBatchSize n ε : ℝ) := by
      push_cast
      have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) * threshold n ε := by nlinarith
      exact h1.trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))
    exact (Nat.cast_le.1 hsq).trans (sampleBatchSize_le_tailThresh n ε)
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    have h1 : (1 : ℝ) ≤ (sampleBatchSize 1 ε : ℝ) := by
      exact_mod_cast sampleBatchSize_pos 1 ε
    have h2 : (1 : ℝ) ≤ 2 * (sampleBatchSize 1 ε : ℝ) / (ε * (1 - ε)) := by
      rw [one_le_div hden]; linarith
    exact le_trans (by norm_num) (sampleBatchSize_pos 1 ε |>.trans_le
      (sampleBatchSize_le_tailThresh 1 ε))

/-- State maintained by Algorithm 4 (`alg:random`, `main.tex:463-521`): active vertex sets
`(S, T)`, best pair `(bestS, bestT)` together with its 1-pass lower-bound density estimate
`bestEst`, stored relevant edges `E'`, unread stream edge set `E_rem`, peak simultaneous stored
edge count `peakEdges`, and halt flag `halted`. -/
@[ext]
structure SinglePassState (V : Type*) where
  /-- Current source vertex subset `S`. -/
  S : Finset V
  /-- Current target vertex subset `T`. -/
  T : Finset V
  /-- Best source subset `S*` found so far. -/
  bestS : Finset V
  /-- Best target subset `T*` found so far. -/
  bestT : Finset V
  /-- 1-pass lower-bound density estimate for `(bestS, bestT)` (no oracle peeking at `G`). -/
  bestEst : ℝ
  /-- Relevant edges seen so far (`E' ⊆ E_G(S, T)`). -/
  E' : Finset (V × V)
  /-- Remaining unread edges in the stream (`E_stream`). -/
  E_rem : Finset (V × V)
  /-- Peak number of edges stored simultaneously during execution. -/
  peakEdges : ℕ
  /-- Whether the algorithm has terminated. -/
  halted : Bool

/-- Initial state of Algorithm 4 (`main.tex:468-470`): `S = T = S* = T* = V`, `bestEst = 0`,
`E' = ∅`, and `E_rem = edgeFinset G`. -/
@[expose, simps] def singlePassInit (G : Digraph V) [DecidableRel G.Adj] :
    SinglePassState V where
  S := Finset.univ
  T := Finset.univ
  bestS := Finset.univ
  bestT := Finset.univ
  bestEst := 0
  E' := ∅
  E_rem := edgeFinset G
  peakEdges := 0
  halted := false

/-- Terminal exact-solve transition used in Algorithm 4 whenever the remaining stream is absorbed
into `E'` (`E_rem.card ≤ tailThresh`, `|E_A(S, T)| < 2 ξ`, or `p ≥ 1`). -/
@[expose] noncomputable def algRandomAbsorb (st : SinglePassState V) (extraPeak : ℕ) :
    SinglePassState V :=
  let E_add := st.E_rem.filter fun e ↦ e.1 ∈ st.S ∧ e.2 ∈ st.T
  let E'_fin := st.E' ∪ E_add
  let sol := bestSubgraphWithin (digraphOfEdges E'_fin) st.S st.T
  let d_sol := density (digraphOfEdges E'_fin) sol.1 sol.2
  let best := if d_sol > st.bestEst then (sol.1, sol.2, d_sol)
    else (st.bestS, st.bestT, st.bestEst)
  { S := st.S
    T := st.T
    bestS := best.1
    bestT := best.2.1
    bestEst := best.2.2
    E' := E'_fin
    E_rem := ∅
    peakEdges := max st.peakEdges (st.E'.card + extraPeak + E_add.card)
    halted := true }

omit [Fintype V] in
/-- Source set projection of `algRandomAbsorb`. -/
@[simp]
theorem algRandomAbsorb_S (st : SinglePassState V) (extraPeak : ℕ) :
    (algRandomAbsorb st extraPeak).S = st.S := rfl

omit [Fintype V] in
/-- Target set projection of `algRandomAbsorb`. -/
@[simp]
theorem algRandomAbsorb_T (st : SinglePassState V) (extraPeak : ℕ) :
    (algRandomAbsorb st extraPeak).T = st.T := rfl

omit [Fintype V] in
/-- Remaining-stream projection of `algRandomAbsorb`. -/
@[simp]
theorem algRandomAbsorb_E_rem (st : SinglePassState V) (extraPeak : ℕ) :
    (algRandomAbsorb st extraPeak).E_rem = ∅ := rfl

omit [Fintype V] in
/-- Halted flag projection of `algRandomAbsorb`. -/
@[simp]
theorem algRandomAbsorb_halted (st : SinglePassState V) (extraPeak : ℕ) :
    (algRandomAbsorb st extraPeak).halted = true := rfl

omit [Fintype V] in
/-- Stored-edge projection of `algRandomAbsorb`. -/
theorem algRandomAbsorb_E' (st : SinglePassState V) (extraPeak : ℕ) :
    (algRandomAbsorb st extraPeak).E' =
      st.E' ∪ st.E_rem.filter (fun e ↦ e.1 ∈ st.S ∧ e.2 ∈ st.T) := rfl

omit [Fintype V] in
/-- Peak-edge projection of `algRandomAbsorb`. -/
theorem algRandomAbsorb_peakEdges (st : SinglePassState V) (extraPeak : ℕ) :
    (algRandomAbsorb st extraPeak).peakEdges =
      max st.peakEdges
        (st.E'.card + extraPeak + (st.E_rem.filter fun e ↦ e.1 ∈ st.S ∧ e.2 ∈ st.T).card) := rfl

omit [Fintype V] in
/-- Best-subgraph and density-estimate specification of `algRandomAbsorb`. -/
theorem algRandomAbsorb_best_eq (st : SinglePassState V) (extraPeak : ℕ) :
    let E'_fin := st.E' ∪ st.E_rem.filter (fun e ↦ e.1 ∈ st.S ∧ e.2 ∈ st.T)
    let sol := bestSubgraphWithin (digraphOfEdges E'_fin) st.S st.T
    let d_sol := density (digraphOfEdges E'_fin) sol.1 sol.2
    let best := if d_sol > st.bestEst then (sol.1, sol.2, d_sol)
      else (st.bestS, st.bestT, st.bestEst)
    (algRandomAbsorb st extraPeak).bestS = best.1 ∧
      (algRandomAbsorb st extraPeak).bestT = best.2.1 ∧
      (algRandomAbsorb st extraPeak).bestEst = best.2.2 :=
  ⟨rfl, rfl, rfl⟩

/-- One iteration of Algorithm 4 (`alg:random`, `main.tex:463-521`). Note that `algRandomStepPMF`
does **not** take `G` as a parameter: it operates solely on `st.E'`, `st.E_rem`, `st.S`, `st.T`,
using only 1-pass density estimates `s_est / √(|S||T|)` and exact solving on absorbed `E'`. -/
@[expose] noncomputable def algRandomStepPMF (c ε : ℝ) (st : SinglePassState V) :
    PMF (SinglePassState V) :=
  let n := Fintype.card V
  let ξ := threshold n ε
  let n_A := sampleBatchSize n ε
  let thresh := tailThresh n ε
  if st.halted ∨ st.S = ∅ ∨ st.T = ∅ then
    PMF.pure { st with halted := true }
  else if hsmall : st.E_rem.card ≤ thresh then
    PMF.pure (algRandomAbsorb st 0)
  else
    have hnA_le : n_A ≤ st.E_rem.card :=
      (sampleBatchSize_le_tailThresh n ε).trans (le_of_not_ge hsmall)
    (uniformSubsetPMF st.E_rem n_A hnA_le).bind fun E_A ↦
      let E_A_rel := E_A.filter fun e ↦ e.1 ∈ st.S ∧ e.2 ∈ st.T
      let E_rem1 := st.E_rem \ E_A
      let E'_1 := st.E' ∪ E_A_rel
      if (E_A_rel.card : ℝ) < 2 * ξ then
        PMF.pure (algRandomAbsorb st E_A.card)
      else
        let s_est := (1 - ε) * ((E_A_rel.card : ℝ) / (n_A : ℝ)) * (st.E_rem.card : ℝ) +
          (st.E'.card : ℝ)
        let p_raw := (n : ℝ) * ξ / ((1 - ε) * s_est)
        if hp : p_raw < 1 ∧ 0 ≤ p_raw then
          let p : I := ⟨p_raw, hp.2, hp.1.le⟩
          let n_est := Nat.floor (s_est - (E'_1.card : ℝ))
          let est := s_est / Real.sqrt ((st.S.card : ℝ) * (st.T.card : ℝ))
          let best := if est > st.bestEst then (st.S, st.T, est)
            else (st.bestS, st.bestT, st.bestEst)
          (bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
            (poissonBinomial (List.replicate n_est p)).bind fun x ↦
              (uniformStreamPMF E_rem1).map fun s₁ ↦
                let sp := splitAfterCount (st.S ×ˢ st.T) x s₁
                let H₂ := (sp.1.filter fun e ↦ decide (e ∈ st.S ×ˢ st.T)).toFinset
                let H := H₁ ∪ H₂
                let next := vsetsUpdate (digraphOfEdges H) c ε st.S st.T
                { S := next.1
                  T := next.2
                  bestS := best.1
                  bestT := best.2.1
                  bestEst := best.2.2
                  E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2
                  E_rem := sp.2.toFinset
                  peakEdges := max st.peakEdges (st.E'.card + E_A.card + H₂.card)
                  halted := false }
        else
          PMF.pure (algRandomAbsorb st E_A.card)

/-- Branch equation for `algRandomStepPMF` when `st.halted ∨ st.S = ∅ ∨ st.T = ∅`. -/
theorem algRandomStepPMF_of_halted_or_empty (c ε : ℝ) {st : SinglePassState V}
    (hh : st.halted ∨ st.S = ∅ ∨ st.T = ∅) :
    algRandomStepPMF c ε st = PMF.pure { st with halted := true } := by
  unfold algRandomStepPMF; rw [ite_eq_left hh]

/-- Branch equation for `algRandomStepPMF` when active and `st.E_rem.card ≤ tailThresh`. -/
theorem algRandomStepPMF_of_le_tailThresh (c ε : ℝ) {st : SinglePassState V}
    (hnh : ¬ (st.halted ∨ st.S = ∅ ∨ st.T = ∅))
    (hsmall : st.E_rem.card ≤ tailThresh (Fintype.card V) ε) :
    algRandomStepPMF c ε st = PMF.pure (algRandomAbsorb st 0) := by
  unfold algRandomStepPMF; rw [ite_eq_right hnh, dite_eq_left hsmall]

/-- Branch equation for `algRandomStepPMF` when active and `tailThresh < st.E_rem.card`. -/
theorem algRandomStepPMF_of_gt_tailThresh (c ε : ℝ) {st : SinglePassState V}
    (hnh : ¬ (st.halted ∨ st.S = ∅ ∨ st.T = ∅))
    (hbig : ¬ st.E_rem.card ≤ tailThresh (Fintype.card V) ε) :
    let n := Fintype.card V
    let ξ := threshold n ε
    let n_A := sampleBatchSize n ε
    let hnA_le : n_A ≤ st.E_rem.card :=
      (sampleBatchSize_le_tailThresh n ε).trans (le_of_not_ge hbig)
    algRandomStepPMF c ε st =
      (uniformSubsetPMF st.E_rem n_A hnA_le).bind fun E_A ↦
        let E_A_rel := E_A.filter fun e ↦ e.1 ∈ st.S ∧ e.2 ∈ st.T
        let E_rem1 := st.E_rem \ E_A
        let E'_1 := st.E' ∪ E_A_rel
        if (E_A_rel.card : ℝ) < 2 * ξ then
          PMF.pure (algRandomAbsorb st E_A.card)
        else
          let s_est := (1 - ε) * ((E_A_rel.card : ℝ) / (n_A : ℝ)) * (st.E_rem.card : ℝ) +
            (st.E'.card : ℝ)
          let p_raw := (n : ℝ) * ξ / ((1 - ε) * s_est)
          if hp : p_raw < 1 ∧ 0 ≤ p_raw then
            let p : I := ⟨p_raw, hp.2, hp.1.le⟩
            let n_est := Nat.floor (s_est - (E'_1.card : ℝ))
            let est := s_est / Real.sqrt ((st.S.card : ℝ) * (st.T.card : ℝ))
            let best := if est > st.bestEst then (st.S, st.T, est)
              else (st.bestS, st.bestT, st.bestEst)
            (bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
              (poissonBinomial (List.replicate n_est p)).bind fun x ↦
                (uniformStreamPMF E_rem1).map fun s₁ ↦
                  let sp := splitAfterCount (st.S ×ˢ st.T) x s₁
                  let H₂ := (sp.1.filter fun e ↦ decide (e ∈ st.S ×ˢ st.T)).toFinset
                  let H := H₁ ∪ H₂
                  let next := vsetsUpdate (digraphOfEdges H) c ε st.S st.T
                  { S := next.1, T := next.2, bestS := best.1, bestT := best.2.1,
                    bestEst := best.2.2,
                    E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
                    E_rem := sp.2.toFinset,
                    peakEdges := max st.peakEdges (st.E'.card + E_A.card + H₂.card),
                    halted := false }
          else
            PMF.pure (algRandomAbsorb st E_A.card) := by
  unfold algRandomStepPMF; rw [ite_eq_right hnh, dite_eq_right hbig]

/-- Running Algorithm 4 (`alg:random`) for `k` iterations. -/
@[expose] noncomputable def algRandomRunPMF (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) :
    ℕ → PMF (SinglePassState V)
  | 0 => PMF.pure (singlePassInit G)
  | k + 1 => (algRandomRunPMF G c ε k).bind (algRandomStepPMF c ε)

/-- Base step (`k = 0`) of `algRandomRunPMF`. -/
@[simp]
theorem algRandomRunPMF_zero (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) :
    algRandomRunPMF G c ε 0 = PMF.pure (singlePassInit G) := rfl

/-- Recursive step (`k + 1`) of `algRandomRunPMF`. -/
@[simp]
theorem algRandomRunPMF_succ (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) (k : ℕ) :
    algRandomRunPMF G c ε (k + 1) = (algRandomRunPMF G c ε k).bind (algRandomStepPMF c ε) := rfl

/-- Full execution of Algorithm 4 (`alg:random`, `main.tex:463-521`) for `maxPeelSteps |V| ε`
iterations. -/
@[expose] noncomputable def algRandomPMF (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) :
    PMF (SinglePassState V) :=
  algRandomRunPMF G c ε (maxPeelSteps (Fintype.card V) ε)

/-- Characterization of `algRandomPMF` as `maxPeelSteps |V| ε` iterations of `algRandomRunPMF`. -/
theorem algRandomPMF_eq_run (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) :
    algRandomPMF G c ε = algRandomRunPMF G c ε (maxPeelSteps (Fintype.card V) ε) := rfl

end SinglePassDefs

section StreamEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Fixed-length prefix/suffix split `(s.take k, s.drop k)`. -/
private def splitTake {α : Type*} (k : ℕ) (s : List α) : List α × List α :=
  (s.take k, s.drop k)

private theorem splitTake_append {α : Type*} (k : ℕ) (s : List α) :
    (splitTake k s).1 ++ (splitTake k s).2 = s :=
  List.take_append_drop k s

private theorem splitTake_stopping {α : Type*} [DecidableEq α] (k : ℕ) (p q q' : List α)
    (h : splitTake k (p ++ q) = (p, q)) (hqf : q'.toFinset = q.toFinset) :
    splitTake k (p ++ q') = (p, q') := by
  have hp : (p ++ q).take k = p := congrArg Prod.fst h
  by_cases hlen : k ≤ p.length
  · have htake_eq : (p ++ q).take k = p.take k := List.take_append_of_le_length hlen
    have hp_len : p.length = k := by
      have := congrArg List.length (htake_eq.symm.trans hp)
      simp only [List.length_take, min_eq_left hlen] at this
      exact this.symm
    exact Prod.ext (by rw [splitTake, ← hp_len, List.take_left])
      (by rw [splitTake, ← hp_len, List.drop_left])
  · have hq0 : q = [] := by
      have hd : (p ++ q).drop k = q := congrArg Prod.snd h
      have hlen_lt : p.length < k := lt_of_not_ge hlen
      have hlen_d : ((p ++ q).drop k).length < q.length ∨ q.length = 0 := by
        rw [List.length_drop, List.length_append]
        omega
      rcases hlen_d with hlt | h0
      · rw [hd] at hlt; exact absurd hlt (lt_irrefl _)
      · exact List.length_eq_zero_iff.1 h0
    subst hq0
    have hq'0 : q' = [] := (List.toFinset_eq_empty_iff q').1 (by simpa using hqf)
    subst hq'0
    exact h

/-- Splitting a uniform random permutation of `R` at length `k ≤ |R|` yields a uniformly random
`k`-subset `E_A` together with a conditionally uniform random permutation of `R \ E_A`. -/
theorem uniformStreamPMF_splitTake_subset {α : Type*} [DecidableEq α] (R : Finset α) {k : ℕ}
    (hk : k ≤ R.card) :
    (uniformStreamPMF R).map (fun s ↦ ((s.take k).toFinset, s.drop k)) =
      (uniformSubsetPMF R k hk).bind fun E_A ↦
        (uniformStreamPMF (R \ E_A)).map fun suff ↦ (E_A, suff) := by
  have hstop := uniformStreamPMF_split_stopping R (splitTake k) (splitTake_append k)
    (fun p q q' h _ hqf ↦ splitTake_stopping k p q q' h hqf)
  have h1 : (uniformStreamPMF R).map (fun s ↦ ((s.take k).toFinset, s.drop k)) =
      ((uniformStreamPMF R).map (splitTake k)).map (fun pq ↦ (pq.1.toFinset, pq.2)) := by
    rw [PMF.map_comp]; rfl
  rw [h1, hstop, PMF.map_bind]
  have h2 : ((uniformStreamPMF R).map fun s ↦ (splitTake k s).1).bind (fun pref ↦
      ((uniformStreamPMF (R \ pref.toFinset)).map fun suff ↦ (pref, suff)).map
        fun pq ↦ (pq.1.toFinset, pq.2)) =
      ((uniformStreamPMF R).map fun s ↦ (s.take k).toFinset).bind fun E_A ↦
        (uniformStreamPMF (R \ E_A)).map fun suff ↦ (E_A, suff) := by
    rw [PMF.bind_map, PMF.bind_map]
    congr 1; funext s
    simp only [Function.comp_apply, splitTake]
    rw [PMF.map_comp]
    rfl
  rw [h2, uniformStreamPMF_map_take_toFinset R hk]

/-- Genuine single-pass stream step of Algorithm 4 operating directly on `(st, s_rem)` where
`s_rem : List (V × V)` is the unread suffix of the edge stream: every step consumes a disjoint
prefix of `s_rem` (`s_rem.take n_A`, then `splitAfterCount`, or the whole suffix on absorb) and
never re-reads any earlier edge. -/
noncomputable def algRandomStreamStepPMF (c ε : ℝ) (cfg : SinglePassState V × List (V × V)) :
    PMF (SinglePassState V × List (V × V)) :=
  let st := cfg.1
  let s_rem := cfg.2
  let n := Fintype.card V
  let ξ := threshold n ε
  let n_A := sampleBatchSize n ε
  let thresh := tailThresh n ε
  if st.halted ∨ st.S = ∅ ∨ st.T = ∅ then
    PMF.pure ({ st with halted := true }, s_rem)
  else if s_rem.length ≤ thresh then
    PMF.pure (algRandomAbsorb { st with E_rem := s_rem.toFinset } 0, [])
  else
    let prefA := s_rem.take n_A
    let suffA := s_rem.drop n_A
    let E_A := prefA.toFinset
    let E_A_rel := E_A.filter fun e ↦ e.1 ∈ st.S ∧ e.2 ∈ st.T
    let E'_1 := st.E' ∪ E_A_rel
    if (E_A_rel.card : ℝ) < 2 * ξ then
      PMF.pure (algRandomAbsorb { st with E_rem := s_rem.toFinset } E_A.card, [])
    else
      let s_est := (1 - ε) * ((E_A_rel.card : ℝ) / (n_A : ℝ)) * (s_rem.length : ℝ) +
        (st.E'.card : ℝ)
      let p_raw := (n : ℝ) * ξ / ((1 - ε) * s_est)
      if hp : p_raw < 1 ∧ 0 ≤ p_raw then
        let p : I := ⟨p_raw, hp.2, hp.1.le⟩
        let n_est := Nat.floor (s_est - (E'_1.card : ℝ))
        let est := s_est / Real.sqrt ((st.S.card : ℝ) * (st.T.card : ℝ))
        let best := if est > st.bestEst then (st.S, st.T, est)
          else (st.bestS, st.bestT, st.bestEst)
        (bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
          (poissonBinomial (List.replicate n_est p)).map fun x ↦
            let sp := splitAfterCount (st.S ×ˢ st.T) x suffA
            let H₂ := (sp.1.filter fun e ↦ decide (e ∈ st.S ×ˢ st.T)).toFinset
            let H := H₁ ∪ H₂
            let next := vsetsUpdate (digraphOfEdges H) c ε st.S st.T
            ( { S := next.1, T := next.2, bestS := best.1, bestT := best.2.1, bestEst := best.2.2,
                E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
                E_rem := sp.2.toFinset,
                peakEdges := max st.peakEdges (st.E'.card + E_A.card + H₂.card),
                halted := false }, sp.2)
      else
        PMF.pure (algRandomAbsorb { st with E_rem := s_rem.toFinset } E_A.card, [])

/-- Running the single-pass stream execution of Algorithm 4 for `k` iterations starting from a
uniform random permutation `s ← uniformStreamPMF (edgeFinset G)`. -/
@[expose] noncomputable def algRandomStreamRunPMF (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) :
    ℕ → PMF (SinglePassState V × List (V × V))
  | 0 => (uniformStreamPMF (edgeFinset G)).map fun s ↦ (singlePassInit G, s)
  | k + 1 => (algRandomStreamRunPMF G c ε k).bind (algRandomStreamStepPMF c ε)

/-- Base step (`k = 0`) of `algRandomStreamRunPMF`. -/
@[simp]
theorem algRandomStreamRunPMF_zero (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) :
    algRandomStreamRunPMF G c ε 0 =
      (uniformStreamPMF (edgeFinset G)).map fun s ↦ (singlePassInit G, s) := rfl

/-- Recursive step (`k + 1`) of `algRandomStreamRunPMF`. -/
@[simp]
theorem algRandomStreamRunPMF_succ (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) (k : ℕ) :
    algRandomStreamRunPMF G c ε (k + 1) =
      (algRandomStreamRunPMF G c ε k).bind (algRandomStreamStepPMF c ε) := rfl

/-- Full single-pass randomized-stream execution of Algorithm 4 (`alg:random`, `main.tex:463-521`)
over `s ← uniformStreamPMF (edgeFinset G)`. -/
@[expose] noncomputable def algRandomStreamPMF (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) :
    PMF (SinglePassState V × List (V × V)) :=
  algRandomStreamRunPMF G c ε (maxPeelSteps (Fintype.card V) ε)

/-- Helper: `uniformStreamPMF ∅ = PMF.pure []`. -/
private theorem uniformStreamPMF_empty {α : Type*} :
    uniformStreamPMF (∅ : Finset α) = PMF.pure [] := by
  classical
  ext s
  rw [uniformStreamPMF_apply, PMF.pure_apply]
  cases s with
  | nil => simp
  | cons a t => simp

/-- Helper: conditioning on the prefix of `splitAfterCount` leaves the unread suffix uniformly
permuted over `sp.2.toFinset`. -/
private theorem uniformStreamPMF_splitAfterCount_bind {α : Type*} [DecidableEq α]
    (R A : Finset α) (x : ℕ) {β : Type*} (f : List α → Finset α → β) :
    (uniformStreamPMF R).map (fun s ↦
        let sp := splitAfterCount A x s
        (f sp.1 sp.2.toFinset, sp.2)) =
      ((uniformStreamPMF R).map fun s ↦
        let sp := splitAfterCount A x s
        (f sp.1 sp.2.toFinset, sp.2.toFinset)).bind fun p ↦
        (uniformStreamPMF p.2).map fun suff ↦ (p.1, suff) := by
  have hstop := uniformStreamPMF_split_stopping R (splitAfterCount A x)
    (splitAfterCount_append A x) (fun p q q' h _ hqf ↦ splitAfterCount_stopping A x p q q' h hqf)
  have h1 : (uniformStreamPMF R).map (fun s ↦
      let sp := splitAfterCount A x s
      (f sp.1 sp.2.toFinset, sp.2)) =
      ((uniformStreamPMF R).map (splitAfterCount A x)).map fun pq ↦
        (f pq.1 pq.2.toFinset, pq.2) := by
    rw [PMF.map_comp]; rfl
  rw [h1, hstop, PMF.map_bind]
  have hstep1 : ((uniformStreamPMF R).map fun s ↦ (splitAfterCount A x s).1).bind (fun pref ↦
      ((uniformStreamPMF (R \ pref.toFinset)).map fun suff ↦ (pref, suff)).map
        fun pq ↦ (f pq.1 pq.2.toFinset, pq.2)) =
      ((uniformStreamPMF R).map fun s ↦ (splitAfterCount A x s).1).bind fun pref ↦
        (uniformStreamPMF (R \ pref.toFinset)).map fun suff ↦
          (f pref (R \ pref.toFinset), suff) := by
    congr 1; funext pref
    rw [PMF.map_comp]
    ext ⟨b, s⟩
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun suff ↦ ?_
    by_cases hs : suff ∈ (uniformStreamPMF (R \ pref.toFinset)).support
    · have hsf : suff.toFinset = R \ pref.toFinset := (mem_support_uniformStreamPMF _).1 hs |>.2
      by_cases heq : (b, s) = (f pref (R \ pref.toFinset), suff)
      · simp [Function.comp_apply, hsf, heq]
      · simp [Function.comp_apply, hsf, heq]
    · rw [(PMF.apply_eq_zero_iff _ _).2 hs, ite_self, ite_self]
  rw [hstep1]
  symm
  rw [PMF.bind_map, PMF.bind_map]
  ext x0
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun s ↦ ?_
  by_cases hs : s ∈ (uniformStreamPMF R).support
  · rcases (mem_support_uniformStreamPMF R).1 hs with ⟨hsn, hsf⟩
    have happ := splitAfterCount_append A x s
    have hda := List.nodup_append.1 (happ.symm ▸ hsn)
    have hqfin : (splitAfterCount A x s).2.toFinset =
        R \ (splitAfterCount A x s).1.toFinset := by
      ext e
      simp only [List.mem_toFinset, Finset.mem_sdiff]
      have hm : e ∈ R ↔ e ∈ (splitAfterCount A x s).1 ++ (splitAfterCount A x s).2 := by
        rw [happ, ← hsf, List.mem_toFinset]
      rw [hm, List.mem_append]
      exact ⟨fun h ↦ ⟨Or.inr h, fun h1 ↦ hda.2.2 e h1 e h rfl⟩,
        fun ⟨h1, h2⟩ ↦ h1.resolve_left h2⟩
    simp only [Function.comp_apply, hqfin]
  · rw [(PMF.apply_eq_zero_iff _ _).2 hs, zero_mul, zero_mul]

/-- One-step distributional coupling: advancing the genuine single-pass stream step on a state
whose unread stream is uniformly permuted over `st.E_rem` produces the exact same joint
distribution as advancing `algRandomStepPMF` and drawing a fresh uniform permutation of the new
`E_rem`. -/
private theorem algRandomStreamStepPMF_bind_uniform (c ε : ℝ) (st : SinglePassState V) :
    ((uniformStreamPMF st.E_rem).map fun s ↦ (st, s)).bind (algRandomStreamStepPMF c ε) =
      (algRandomStepPMF c ε st).bind fun st' ↦
        (uniformStreamPMF st'.E_rem).map fun s' ↦ (st', s') := by
  rw [PMF.bind_map]
  simp only [Function.comp_def]
  unfold algRandomStepPMF
  dsimp only
  by_cases hhalt : st.halted ∨ st.S = ∅ ∨ st.T = ∅
  · rw [ite_eq_left hhalt, PMF.pure_bind]
    have hstep : (uniformStreamPMF st.E_rem).bind (fun s ↦ algRandomStreamStepPMF c ε (st, s)) =
        (uniformStreamPMF st.E_rem).map fun s ↦ ({ st with halted := true }, s) := by
      simp only [PMF.map]
      congr 1; funext s
      unfold algRandomStreamStepPMF
      dsimp only
      rw [ite_eq_left hhalt]
      rfl
    exact hstep
  · rw [ite_eq_right hhalt]
    by_cases hsmall : st.E_rem.card ≤ tailThresh (Fintype.card V) ε
    · rw [dite_eq_left hsmall, PMF.pure_bind]
      have hsupp : ∀ s ∈ (uniformStreamPMF st.E_rem).support,
          algRandomStreamStepPMF c ε (st, s) = PMF.pure (algRandomAbsorb st 0, []) := by
        intro s hs
        rcases (mem_support_uniformStreamPMF _).1 hs with ⟨hsn, hsf⟩
        have hlen : s.length = st.E_rem.card := by rw [← hsf, List.toFinset_card_of_nodup hsn]
        have hst : { st with E_rem := s.toFinset } = st := by ext <;> simp [hsf]
        unfold algRandomStreamStepPMF
        dsimp only
        rw [ite_eq_right hhalt, ite_eq_left (by omega : s.length ≤ tailThresh (Fintype.card V) ε),
          hst]
      have hlhs : (uniformStreamPMF st.E_rem).bind (fun s ↦ algRandomStreamStepPMF c ε (st, s)) =
          PMF.pure (algRandomAbsorb st 0, []) := by
        ext x
        rw [PMF.bind_apply]
        have hcongr : ∑' s : List (V × V),
            uniformStreamPMF st.E_rem s * algRandomStreamStepPMF c ε (st, s) x =
            ∑' s : List (V × V),
              uniformStreamPMF st.E_rem s * PMF.pure (algRandomAbsorb st 0, []) x := by
          refine tsum_congr fun s ↦ ?_
          by_cases hs : s ∈ (uniformStreamPMF st.E_rem).support
          · rw [hsupp s hs]
          · rw [(PMF.apply_eq_zero_iff _ _).2 hs, zero_mul, zero_mul]
        rw [hcongr, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [hlhs]
      simp only [algRandomAbsorb, uniformStreamPMF_empty, PMF.map, PMF.pure_bind, Function.comp_def]
    · rw [dite_eq_right hsmall]
      set n := Fintype.card V
      set ξ := threshold n ε
      set n_A := sampleBatchSize n ε
      set thresh := tailThresh n ε
      have hnA_le : n_A ≤ st.E_rem.card :=
        (sampleBatchSize_le_tailThresh n ε).trans (le_of_not_ge hsmall)
      let stepEA (E_A : Finset (V × V)) (suffA : List (V × V)) :
          PMF (SinglePassState V × List (V × V)) :=
        let E_A_rel := E_A.filter fun e ↦ e.1 ∈ st.S ∧ e.2 ∈ st.T
        let E'_1 := st.E' ∪ E_A_rel
        if (E_A_rel.card : ℝ) < 2 * ξ then
          PMF.pure (algRandomAbsorb st E_A.card, [])
        else
          let s_est := (1 - ε) * ((E_A_rel.card : ℝ) / (n_A : ℝ)) * (st.E_rem.card : ℝ) +
            (st.E'.card : ℝ)
          let p_raw := (n : ℝ) * ξ / ((1 - ε) * s_est)
          if hp : p_raw < 1 ∧ 0 ≤ p_raw then
            let p : I := ⟨p_raw, hp.2, hp.1.le⟩
            let n_est := Nat.floor (s_est - (E'_1.card : ℝ))
            let est := s_est / Real.sqrt ((st.S.card : ℝ) * (st.T.card : ℝ))
            let best := if est > st.bestEst then (st.S, st.T, est)
              else (st.bestS, st.bestT, st.bestEst)
            (bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
              (poissonBinomial (List.replicate n_est p)).map fun x ↦
                let sp := splitAfterCount (st.S ×ˢ st.T) x suffA
                let H₂ := (sp.1.filter fun e ↦ decide (e ∈ st.S ×ˢ st.T)).toFinset
                let H := H₁ ∪ H₂
                let next := vsetsUpdate (digraphOfEdges H) c ε st.S st.T
                ({ S := next.1, T := next.2, bestS := best.1, bestT := best.2.1,
                   bestEst := best.2.2,
                   E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
                   E_rem := sp.2.toFinset,
                   peakEdges := max st.peakEdges (st.E'.card + E_A.card + H₂.card),
                   halted := false }, sp.2)
          else
            PMF.pure (algRandomAbsorb st E_A.card, [])
      have hlhs_eq : (uniformStreamPMF st.E_rem).bind
          (fun s ↦ algRandomStreamStepPMF c ε (st, s)) =
          ((uniformStreamPMF st.E_rem).map fun s ↦ ((s.take n_A).toFinset, s.drop n_A)).bind
            fun p ↦ stepEA p.1 p.2 := by
        rw [PMF.bind_map]
        ext x
        rw [PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun s ↦ ?_
        by_cases hs : s ∈ (uniformStreamPMF st.E_rem).support
        · rcases (mem_support_uniformStreamPMF _).1 hs with ⟨hsn, hsf⟩
          have hlen : s.length = st.E_rem.card := by rw [← hsf, List.toFinset_card_of_nodup hsn]
          congr 1
          change algRandomStreamStepPMF c ε (st, s) x = stepEA (s.take n_A).toFinset (s.drop n_A) x
          have hst : { st with E_rem := s.toFinset } = st := by ext <;> simp [hsf]
          have heq : algRandomStreamStepPMF c ε (st, s) =
              stepEA (s.take n_A).toFinset (s.drop n_A) := by
            unfold algRandomStreamStepPMF stepEA
            dsimp only
            rw [ite_eq_right hhalt, ite_eq_right (by omega : ¬ s.length ≤ thresh), hst]
            simp only [hlen, n, ξ, n_A]
          rw [heq]
        · rw [(PMF.apply_eq_zero_iff _ _).2 hs, zero_mul, zero_mul]
      rw [hlhs_eq, uniformStreamPMF_splitTake_subset st.E_rem hnA_le, PMF.bind_bind, PMF.bind_bind]
      congr 1; funext E_A
      rw [PMF.bind_map]
      simp only [Function.comp_def, stepEA]
      set E_A_rel := E_A.filter fun e ↦ e.1 ∈ st.S ∧ e.2 ∈ st.T
      set E_rem1 := st.E_rem \ E_A
      set E'_1 := st.E' ∪ E_A_rel
      by_cases hlt : ((E_A.filter fun e ↦ e.1 ∈ st.S ∧ e.2 ∈ st.T).card : ℝ) <
          2 * threshold (Fintype.card V) ε
      · simp_rw [show ξ = threshold (Fintype.card V) ε from rfl, ite_eq_left hlt]
        rw [PMF.pure_bind]
        have hconst : (uniformStreamPMF E_rem1).bind
            (fun _ ↦ PMF.pure (algRandomAbsorb st E_A.card, ([] : List (V × V)))) =
            PMF.pure (algRandomAbsorb st E_A.card, ([] : List (V × V))) := by
          ext y; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rw [hconst]
        simp only [algRandomAbsorb, uniformStreamPMF_empty, PMF.map, PMF.pure_bind,
          Function.comp_def]
      · simp_rw [show ξ = threshold (Fintype.card V) ε from rfl, ite_eq_right hlt]
        set s_est := (1 - ε) * ((E_A_rel.card : ℝ) / (n_A : ℝ)) * (st.E_rem.card : ℝ) +
          (st.E'.card : ℝ)
        set p_raw := (n : ℝ) * ξ / ((1 - ε) * s_est)
        by_cases hp : p_raw < 1 ∧ 0 ≤ p_raw
        · have hp' : (Fintype.card V : ℝ) * threshold (Fintype.card V) ε / ((1 - ε) *
              ((1 - ε) * (((E_A.filter fun e ↦ e.1 ∈ st.S ∧ e.2 ∈ st.T).card : ℝ) /
                (sampleBatchSize (Fintype.card V) ε : ℝ)) * (st.E_rem.card : ℝ) +
                (st.E'.card : ℝ))) < 1 ∧
              0 ≤ (Fintype.card V : ℝ) * threshold (Fintype.card V) ε / ((1 - ε) *
              ((1 - ε) * (((E_A.filter fun e ↦ e.1 ∈ st.S ∧ e.2 ∈ st.T).card : ℝ) /
                (sampleBatchSize (Fintype.card V) ε : ℝ)) * (st.E_rem.card : ℝ) +
                (st.E'.card : ℝ))) := hp
          dsimp only [n, ξ, n_A]
          simp only [dite_eq_left hp']
          set p : I := ⟨p_raw, hp.2, hp.1.le⟩
          set n_est := Nat.floor (s_est - (E'_1.card : ℝ))
          set est := s_est / Real.sqrt ((st.S.card : ℝ) * (st.T.card : ℝ))
          set best := if est > st.bestEst then (st.S, st.T, est)
            else (st.bestS, st.bestT, st.bestEst)
          rw [PMF.bind_bind]
          have hcomm1 : (uniformStreamPMF E_rem1).bind (fun suffA ↦
              (bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
                (poissonBinomial (List.replicate n_est p)).map fun x ↦
                  let sp := splitAfterCount (st.S ×ˢ st.T) x suffA
                  let H₂ := (sp.1.filter fun e ↦ decide (e ∈ st.S ×ˢ st.T)).toFinset
                  let H := H₁ ∪ H₂
                  let next := vsetsUpdate (digraphOfEdges H) c ε st.S st.T
                  (({ S := next.1, T := next.2, bestS := best.1, bestT := best.2.1,
                      bestEst := best.2.2,
                      E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
                      E_rem := sp.2.toFinset,
                      peakEdges := max st.peakEdges (st.E'.card + E_A.card + H₂.card),
                      halted := false } : SinglePassState V), sp.2)) =
              (bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
                (poissonBinomial (List.replicate n_est p)).bind fun x ↦
                  (uniformStreamPMF E_rem1).map fun suffA ↦
                    let sp := splitAfterCount (st.S ×ˢ st.T) x suffA
                    let H₂ := (sp.1.filter fun e ↦ decide (e ∈ st.S ×ˢ st.T)).toFinset
                    let H := H₁ ∪ H₂
                    let next := vsetsUpdate (digraphOfEdges H) c ε st.S st.T
                    (({ S := next.1, T := next.2, bestS := best.1, bestT := best.2.1,
                        bestEst := best.2.2,
                        E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
                        E_rem := sp.2.toFinset,
                        peakEdges := max st.peakEdges (st.E'.card + E_A.card + H₂.card),
                        halted := false } : SinglePassState V), sp.2) := by
            rw [PMF.bind_comm]
            congr 1; funext H₁
            simp only [PMF.map, Function.comp_def]
            rw [PMF.bind_comm]
          rw [hcomm1]
          congr 1; funext H₁
          rw [PMF.bind_bind]
          congr 1; funext x
          let mkState (pref : List (V × V)) (rem : Finset (V × V)) : SinglePassState V :=
            let H₂ := (pref.filter fun e ↦ decide (e ∈ st.S ×ˢ st.T)).toFinset
            let H := H₁ ∪ H₂
            let next := vsetsUpdate (digraphOfEdges H) c ε st.S st.T
            { S := next.1, T := next.2, bestS := best.1, bestT := best.2.1, bestEst := best.2.2,
              E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
              E_rem := rem,
              peakEdges := max st.peakEdges (st.E'.card + E_A.card + H₂.card),
              halted := false }
          have hsp := uniformStreamPMF_splitAfterCount_bind E_rem1 (st.S ×ˢ st.T) x mkState
          rw [hsp, PMF.bind_map, PMF.bind_map]
          rfl
        · have hp' : ¬ ((Fintype.card V : ℝ) * threshold (Fintype.card V) ε / ((1 - ε) *
              ((1 - ε) * (((E_A.filter fun e ↦ e.1 ∈ st.S ∧ e.2 ∈ st.T).card : ℝ) /
                (sampleBatchSize (Fintype.card V) ε : ℝ)) * (st.E_rem.card : ℝ) +
                (st.E'.card : ℝ))) < 1 ∧
              0 ≤ (Fintype.card V : ℝ) * threshold (Fintype.card V) ε / ((1 - ε) *
              ((1 - ε) * (((E_A.filter fun e ↦ e.1 ∈ st.S ∧ e.2 ∈ st.T).card : ℝ) /
                (sampleBatchSize (Fintype.card V) ε : ℝ)) * (st.E_rem.card : ℝ) +
                (st.E'.card : ℝ)))) := hp
          dsimp only [n, ξ, n_A]
          simp only [dite_eq_right hp']
          rw [PMF.pure_bind]
          have hconst : (uniformStreamPMF E_rem1).bind
              (fun _ ↦ PMF.pure (algRandomAbsorb st E_A.card, ([] : List (V × V)))) =
              PMF.pure (algRandomAbsorb st E_A.card, ([] : List (V × V))) := by
            ext y; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          rw [hconst]
          simp only [algRandomAbsorb, uniformStreamPMF_empty, PMF.map, PMF.pure_bind,
            Function.comp_def]

/-- **Invariant Single-Pass Stream Coupling**: after any `k` iterations of the single-pass stream
execution `algRandomStreamRunPMF`, the joint distribution of `(state, unreadSuffix)` equals
drawing `st ← algRandomRunPMF G c ε k` and then drawing `s_rem ← uniformStreamPMF st.E_rem`. -/
theorem algRandomStreamRunPMF_eq_bind (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) (k : ℕ) :
    algRandomStreamRunPMF G c ε k =
      (algRandomRunPMF G c ε k).bind fun st ↦
        (uniformStreamPMF st.E_rem).map fun s_rem ↦ (st, s_rem) := by
  induction k with
  | zero =>
    simp only [algRandomStreamRunPMF, algRandomRunPMF, PMF.pure_bind, singlePassInit]
  | succ k ih =>
    rw [algRandomStreamRunPMF, algRandomRunPMF, ih, PMF.bind_bind, PMF.bind_bind]
    congr 1; funext st
    exact algRandomStreamStepPMF_bind_uniform c ε st

/-- **Exact Single-Pass Distributional Equivalence**: running Algorithm 4 in a single forward pass
over a uniform random permutation of `edgeFinset G` produces the exact same output and peak-memory
state distribution as `algRandomPMF`. -/
theorem algRandomStreamPMF_map_fst (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) :
    (algRandomStreamPMF G c ε).map Prod.fst = algRandomPMF G c ε := by
  unfold algRandomStreamPMF algRandomPMF
  rw [algRandomStreamRunPMF_eq_bind, PMF.map_bind]
  have h1 : (algRandomRunPMF G c ε (maxPeelSteps (Fintype.card V) ε)).bind (fun st ↦
      ((uniformStreamPMF st.E_rem).map fun s_rem ↦ (st, s_rem)).map Prod.fst) =
      (algRandomRunPMF G c ε (maxPeelSteps (Fintype.card V) ε)).bind fun st ↦ PMF.pure st := by
    congr 1; funext st
    rw [PMF.map_comp]
    ext st'
    rw [PMF.map_apply, PMF.pure_apply]
    by_cases h : st' = st
    · subst h
      simp only [Function.comp_apply, ite_true, PMF.tsum_coe]
    · simp only [Function.comp_apply, ite_eq_right h, tsum_zero]
  rw [h1, PMF.bind_pure]

end StreamEquivalence

section OnlineStreamingMachine

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Execution phase of the edge-by-edge `Cslib.Streaming.Algorithm` instantiation of Algorithm 4. -/
inductive SinglePassOnlinePhase (V : Type*) where
  /-- Reading up to `rem` edges into the estimation batch `buf`. -/
  | readBatch (rem : ℕ) (buf : Finset (V × V))
  /-- Reading stream edges until `remRel` edges in `S × T` have been collected into `buf`. -/
  | readSample (H₁ : Finset (V × V)) (remRel : ℕ) (buf : Finset (V × V)) (batchCard : ℕ)
  /-- Absorbing all remaining stream edges in `S × T` into `E'`. -/
  | absorb
  /-- Halted (ignoring all subsequent stream items). -/
  | done

/-- Online state of the single-pass `Cslib.Streaming.Algorithm` machine for Algorithm 4. -/
structure SinglePassOnlineState (V : Type*) where
  /-- Iteration counter. -/
  iter : ℕ
  /-- Number of stream edges remaining to be read (`m - edgesSeen`). -/
  remStream : ℕ
  /-- Current source vertex subset `S`. -/
  S : Finset V
  /-- Current target vertex subset `T`. -/
  T : Finset V
  /-- Best source subset `S*` found so far. -/
  bestS : Finset V
  /-- Best target subset `T*` found so far. -/
  bestT : Finset V
  /-- 1-pass density lower-bound estimate for `(bestS, bestT)`. -/
  bestEst : ℝ
  /-- Stored relevant edges `E'`. -/
  E' : Finset (V × V)
  /-- Peak edges stored simultaneously. -/
  peakEdges : ℕ
  /-- Current online phase. -/
  phase : SinglePassOnlinePhase V

/-- Transition invoked once `E_A` finishes reading `n_A` edges in the online machine. -/
private noncomputable def finishBatch (c ε : ℝ)
    (coinH1 : ℕ → Finset (V × V) → ℝ → Finset (V × V))
    (coinX : ℕ → ℕ → ℝ → ℕ)
    (st : SinglePassOnlineState V) (E_A : Finset (V × V)) (remBefore : ℕ) :
    SinglePassOnlineState V :=
  let n := Fintype.card V
  let ξ := threshold n ε
  let n_A := sampleBatchSize n ε
  let E_A_rel := E_A.filter fun e ↦ e.1 ∈ st.S ∧ e.2 ∈ st.T
  let E'_1 := st.E' ∪ E_A_rel
  if (E_A_rel.card : ℝ) < 2 * ξ then
    { st with
      E' := E'_1
      peakEdges := max st.peakEdges (st.E'.card + E_A.card)
      phase := .absorb }
  else
    let s_est := (1 - ε) * ((E_A_rel.card : ℝ) / (n_A : ℝ)) * (remBefore : ℝ) + (st.E'.card : ℝ)
    let p_raw := (n : ℝ) * ξ / ((1 - ε) * s_est)
    if p_raw < 1 ∧ 0 ≤ p_raw then
      let n_est := Nat.floor (s_est - (E'_1.card : ℝ))
      let est := s_est / Real.sqrt ((st.S.card : ℝ) * (st.T.card : ℝ))
      let best := if est > st.bestEst then (st.S, st.T, est) else (st.bestS, st.bestT, st.bestEst)
      let H₁ := coinH1 st.iter E'_1 p_raw
      let x := coinX st.iter n_est p_raw
      if x = 0 then
        let next := vsetsUpdate (digraphOfEdges H₁) c ε st.S st.T
        let E'_new := E'_1.filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2
        let peak := max st.peakEdges (st.E'.card + E_A.card)
        let nextPhase :=
          if next.1 = ∅ ∨ next.2 = ∅ then SinglePassOnlinePhase.done
          else if st.remStream ≤ tailThresh n ε then SinglePassOnlinePhase.absorb
          else SinglePassOnlinePhase.readBatch n_A ∅
        { st with
          iter := st.iter + 1
          S := next.1
          T := next.2
          bestS := best.1
          bestT := best.2.1
          bestEst := best.2.2
          E' := E'_new
          peakEdges := peak
          phase := nextPhase }
      else
        { st with
          bestS := best.1
          bestT := best.2.1
          bestEst := best.2.2
          E' := E'_1
          peakEdges := max st.peakEdges (st.E'.card + E_A.card)
          phase := .readSample H₁ x ∅ E_A.card }
    else
      { st with
        E' := E'_1
        peakEdges := max st.peakEdges (st.E'.card + E_A.card)
        phase := .absorb }

/-- **Edge-by-edge `Cslib.Streaming.Algorithm` instantiation of Algorithm 4 (`alg:random`)**:
processes a stream `s : List (V × V)` of length `m` in a single pass (`List.foldl update init s`),
using per-iteration internal random coin oracles `(coinH1, coinX)` and outputting `(S*, T*)`. -/
noncomputable def algRandomOnlineAlg (c ε : ℝ) (m : ℕ)
    (coinH1 : ℕ → Finset (V × V) → ℝ → Finset (V × V))
    (coinX : ℕ → ℕ → ℝ → ℕ) :
    Cslib.Streaming.Algorithm (SinglePassOnlineState V) (V × V) (Finset V × Finset V) where
  init :=
    let n := Fintype.card V
    let initPhase :=
      if m ≤ tailThresh n ε then SinglePassOnlinePhase.absorb
      else SinglePassOnlinePhase.readBatch (sampleBatchSize n ε) ∅
    { iter := 0, remStream := m, S := Finset.univ, T := Finset.univ,
      bestS := Finset.univ, bestT := Finset.univ, bestEst := 0,
      E' := ∅, peakEdges := 0, phase := initPhase }
  update st e :=
    let n := Fintype.card V
    let n_A := sampleBatchSize n ε
    let st' := { st with remStream := st.remStream - 1 }
    match st.phase with
    | .done => st'
    | .absorb =>
      let E'_new := if e.1 ∈ st.S ∧ e.2 ∈ st.T then insert e st.E' else st.E'
      { st' with E' := E'_new, peakEdges := max st.peakEdges E'_new.card }
    | .readBatch rem buf =>
      let buf' := insert e buf
      if rem ≤ 1 then
        finishBatch c ε coinH1 coinX st' buf' (st'.remStream + n_A)
      else
        { st' with
          phase := .readBatch (rem - 1) buf'
          peakEdges := max st.peakEdges (st.E'.card + buf'.card) }
    | .readSample H₁ remRel buf batchCard =>
      if e.1 ∈ st.S ∧ e.2 ∈ st.T then
        let buf' := insert e buf
        if remRel ≤ 1 then
          let H := H₁ ∪ buf'
          let next := vsetsUpdate (digraphOfEdges H) c ε st.S st.T
          let E'_new := (st.E' ∪ buf').filter fun x ↦ x.1 ∈ next.1 ∧ x.2 ∈ next.2
          let peak := max st.peakEdges (st.E'.card + buf'.card)
          let nextPhase :=
            if next.1 = ∅ ∨ next.2 = ∅ then SinglePassOnlinePhase.done
            else if st'.remStream ≤ tailThresh n ε then SinglePassOnlinePhase.absorb
            else SinglePassOnlinePhase.readBatch n_A ∅
          { st' with
            iter := st.iter + 1
            S := next.1
            T := next.2
            E' := E'_new
            peakEdges := peak
            phase := nextPhase }
        else
          { st' with
            phase := .readSample H₁ (remRel - 1) buf' batchCard
            peakEdges := max st.peakEdges (st.E'.card + buf'.card) }
      else st'
  output st :=
    match st.phase with
    | .absorb =>
      let sol := bestSubgraphWithin (digraphOfEdges st.E') st.S st.T
      let d_sol := density (digraphOfEdges st.E') sol.1 sol.2
      if d_sol > st.bestEst then sol else (st.bestS, st.bestT)
    | _ => (st.bestS, st.bestT)

/-- On any graph with `|E_G| ≤ tailThresh |V| ε`, the online `Cslib.Streaming.Algorithm`
`algRandomOnlineAlg` enters `.absorb` immediately, collects all edges of `s` in a single pass,
and outputs an exact densest subgraph of `G`. -/
theorem algRandomOnlineAlg_small_exact [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ)
    (coinH1 : ℕ → Finset (V × V) → ℝ → Finset (V × V))
    (coinX : ℕ → ℕ → ℝ → ℕ)
    (hsmall : (edgeFinset G).card ≤ tailThresh (Fintype.card V) ε)
    {s : List (V × V)} (hs : s.toFinset = edgeFinset G) :
    IsDensestSubgraph G
      ((algRandomOnlineAlg c ε (edgeFinset G).card coinH1 coinX).run s).1
      ((algRandomOnlineAlg c ε (edgeFinset G).card coinH1 coinX).run s).2 := by
  let A := algRandomOnlineAlg c ε (edgeFinset G).card coinH1 coinX
  have hfold : ∀ (l : List (V × V)) (q : SinglePassOnlineState V),
      q.phase = .absorb → q.S = Finset.univ → q.T = Finset.univ →
      (A.stateFrom q l).phase = .absorb ∧
      (A.stateFrom q l).S = Finset.univ ∧
      (A.stateFrom q l).T = Finset.univ ∧
      (A.stateFrom q l).bestEst = q.bestEst ∧
      (A.stateFrom q l).bestS = q.bestS ∧
      (A.stateFrom q l).bestT = q.bestT ∧
      (A.stateFrom q l).E' = q.E' ∪ l.toFinset := by
    intro l
    induction l with
    | nil =>
      intro q hp hS hT
      simp [Cslib.Streaming.Algorithm.stateFrom_nil, hp, hS, hT]
    | cons e l ih =>
      intro q hp hS hT
      rw [Cslib.Streaming.Algorithm.stateFrom_cons]
      let q' : SinglePassOnlineState V :=
        { q with
          remStream := q.remStream - 1
          E' := insert e q.E'
          peakEdges := max q.peakEdges (insert e q.E').card }
      have hupd : A.update q e = q' := by
        simp [A, algRandomOnlineAlg, q', hp, hS, hT]
      rw [hupd]
      rcases ih q' hp hS hT with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
      rw [h7, List.toFinset_cons]
      ext x; simp [q']
  have hinit_phase : A.init.phase = .absorb := by simp [A, algRandomOnlineAlg, hsmall]
  have hinit_S : A.init.S = Finset.univ := rfl
  have hinit_T : A.init.T = Finset.univ := rfl
  rcases hfold s A.init hinit_phase hinit_S hinit_T with ⟨hp, hS, hT, hest, hbS, hbT, hE'⟩
  set q := A.state s
  have hp' : q.phase = .absorb := hp
  have hS' : q.S = Finset.univ := hS
  have hT' : q.T = Finset.univ := hT
  have hE'_eq : q.E' = edgeFinset G := by
    simpa [q, Cslib.Streaming.Algorithm.state, A, algRandomOnlineAlg, hs] using hE'
  have hdens_eq : ∀ X Y : Finset V, density (digraphOfEdges q.E') X Y = density G X Y := by
    intro X Y
    rw [density_eq_div, density_eq_div]
    have hcard : (edgesBetween (digraphOfEdges q.E') X Y).card = (edgesBetween G X Y).card := by
      congr 1; ext ⟨u, v⟩
      simp [mem_edgesBetween, digraphOfEdges_adj, hE'_eq, mem_edgeFinset]
    rw [hcard]
  have hbestEst : q.bestEst = 0 := hest
  change IsDensestSubgraph G (A.output q).1 (A.output q).2
  have hout : A.output q =
      let sol := bestSubgraphWithin (digraphOfEdges q.E') q.S q.T
      let d_sol := density (digraphOfEdges q.E') sol.1 sol.2
      if d_sol > q.bestEst then sol else (q.bestS, q.bestT) := by
    change (match q.phase with | .absorb => _ | _ => _) = _
    rw [hp']
  rw [hout, hS', hT', hbestEst]
  set G' := digraphOfEdges q.E'
  set sol := bestSubgraphWithin G' Finset.univ Finset.univ
  have hsol_spec := bestSubgraphWithin_spec G' Finset.univ Finset.univ
  have hmax_eq : maxDensityWithin G' Finset.univ Finset.univ = maxDensity G := by
    have hle1 : maxDensityWithin G' Finset.univ Finset.univ ≤ maxDensity G := by
      rw [← hsol_spec.2.2, hdens_eq]
      exact density_le_maxDensity G sol.1 sol.2
    have hle2 : maxDensity G ≤ maxDensityWithin G' Finset.univ Finset.univ := by
      obtain ⟨Sopt, Topt, hopt⟩ := exists_isDensestSubgraph G
      rw [← hopt.density_eq_maxDensity, ← hdens_eq]
      exact density_le_maxDensityWithin (G := G')
        (Finset.subset_univ Sopt) (Finset.subset_univ Topt)
    exact le_antisymm hle1 hle2
  have hd_nn : 0 ≤ density G' sol.1 sol.2 := density_nonneg G' sol.1 sol.2
  by_cases hgt : density G' sol.1 sol.2 > 0
  · rw [ite_eq_left hgt]
    have hS1 : sol.1.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty.1 h0, density_empty_left] at hgt
      linarith
    have hT1 : sol.2.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty.1 h0, density_empty_right] at hgt
      linarith
    refine ⟨hS1, hT1, fun S' T' ↦ ?_⟩
    rw [← hdens_eq sol.1 sol.2, hsol_spec.2.2, hmax_eq]
    exact density_le_maxDensity G S' T'
  · rw [ite_eq_right hgt]
    have hd0 : density G' sol.1 sol.2 = 0 := le_antisymm (le_of_not_gt hgt) hd_nn
    have hmax0 : maxDensity G = 0 := by rw [← hmax_eq, ← hsol_spec.2.2, hd0]
    have hqS : q.bestS = Finset.univ := hbS
    have hqT : q.bestT = Finset.univ := hbT
    refine ⟨hqS ▸ Finset.univ_nonempty, hqT ▸ Finset.univ_nonempty, fun S' T' ↦ ?_⟩
    exact (density_le_maxDensity G S' T').trans (hmax0.trans_le (density_nonneg G _ _))

end OnlineStreamingMachine

end Papers.arxiv_2311_10924

end
