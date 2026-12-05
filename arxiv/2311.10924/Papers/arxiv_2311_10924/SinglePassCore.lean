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
public import Papers.arxiv_2311_10924.Defs
public import Papers.arxiv_2311_10924.SinglePassStream
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_10924.DigraphConcentration
import Papers.arxiv_2311_10924.MultiPass
import Papers.arxiv_2311_10924.SetSample
import Papers.arxiv_2311_10924.SinglePassLemmas

/-!
# Single-Pass Trace Invariants and Core Step Lemmas

Core trace-enriched definitions, stream-to-`Set-Sample` marginal coupling, one-step `Set-Sample`
concentration, absorption preservation, and deterministic bound extraction supporting the
analysis of Algorithm 4 (`alg:random`) in `SinglePass.lean`.

## Main definitions

* `Papers.arxiv_2311_10924.SinglePassTrace`, `singlePassTraceRunPMF`, `GoodSinglePassTrace`:
  trace-enriched Markov chain and good-trace invariant for Algorithm 4.

## Main results

* `Papers.arxiv_2311_10924.singlePassTraceRunPMF_map_toState`: trace projection equals
  `algRandomRunPMF`.
* `Papers.arxiv_2311_10924.stream_setSample_marginal`: exact marginal equivalence between
  `splitAfterCount` on `uniformStreamPMF` and `setSamplePMF`.
* `Papers.arxiv_2311_10924.singlePass_setSample_step_fail_le`: one-step degree and cardinality
  concentration bound for `Set-Sample` in Algorithm 4.
* `Papers.arxiv_2311_10924.goodSinglePassTrace_extend_absorb`,
  `goodSinglePassTrace_implies_bounds`: absorption preservation and peeling-trace extraction.
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal unitInterval

section SinglePassCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Trace-enriched state of Algorithm 4 recording step index `step`, vertex-set
history `(histS, histT)` and halt history `haltedAt`. -/
structure SinglePassTrace (V : Type*) where
  /-- Current iteration index. -/
  step : ℕ
  /-- History of source vertex sets `S_t`. -/
  histS : ℕ → Finset V
  /-- History of target vertex sets `T_t`. -/
  histT : ℕ → Finset V
  /-- History of halt flags. -/
  haltedAt : ℕ → Bool
  /-- Best source set found so far. -/
  bestS : Finset V
  /-- Best target set found so far. -/
  bestT : Finset V
  /-- 1-pass density lower-bound estimate for `(bestS, bestT)`. -/
  bestEst : ℝ
  /-- Stored relevant edges `E'`. -/
  E' : Finset (V × V)
  /-- Remaining unread edges `E_rem`. -/
  E_rem : Finset (V × V)
  /-- Peak number of edges stored simultaneously. -/
  peakEdges : ℕ

/-- Project a trace to its current `SinglePassState`. -/
@[expose, simps] def SinglePassTrace.toState (tr : SinglePassTrace V) : SinglePassState V where
  S := tr.histS tr.step
  T := tr.histT tr.step
  bestS := tr.bestS
  bestT := tr.bestT
  bestEst := tr.bestEst
  E' := tr.E'
  E_rem := tr.E_rem
  peakEdges := tr.peakEdges
  halted := tr.haltedAt tr.step

/-- Initial trace of Algorithm 4 on digraph `G`. -/
@[expose, simps] def singlePassTraceInit (G : Digraph V) [DecidableRel G.Adj] :
    SinglePassTrace V where
  step := 0
  histS := fun _ ↦ Finset.univ
  histT := fun _ ↦ Finset.univ
  haltedAt := fun _ ↦ false
  bestS := Finset.univ
  bestT := Finset.univ
  bestEst := 0
  E' := ∅
  E_rem := edgeFinset G
  peakEdges := 0

/-- Extend a trace by one `SinglePassState` transition. -/
@[expose] def SinglePassTrace.extend (tr : SinglePassTrace V) (st' : SinglePassState V) :
    SinglePassTrace V where
  step := tr.step + 1
  histS := fun i ↦ if i = tr.step + 1 then st'.S else tr.histS i
  histT := fun i ↦ if i = tr.step + 1 then st'.T else tr.histT i
  haltedAt := fun i ↦ if i = tr.step + 1 then st'.halted else tr.haltedAt i
  bestS := st'.bestS
  bestT := st'.bestT
  bestEst := st'.bestEst
  E' := st'.E'
  E_rem := st'.E_rem
  peakEdges := st'.peakEdges

omit [Fintype V] [DecidableEq V] in
/-- Projecting an extended trace recovers the new state. -/
theorem SinglePassTrace.extend_toState (tr : SinglePassTrace V) (st' : SinglePassState V) :
    (tr.extend st').toState = st' := by
  ext <;> simp [SinglePassTrace.extend, SinglePassTrace.toState]

/-- One step of the trace-enriched Algorithm 4 Markov chain. -/
@[expose] noncomputable def singlePassTraceStepPMF (c ε : ℝ) (tr : SinglePassTrace V) :
    PMF (SinglePassTrace V) :=
  (algRandomStepPMF c ε tr.toState).map tr.extend

/-- Map characterization of `singlePassTraceStepPMF`. -/
theorem singlePassTraceStepPMF_eq_map (c ε : ℝ) (tr : SinglePassTrace V) :
    singlePassTraceStepPMF c ε tr = (algRandomStepPMF c ε tr.toState).map tr.extend := rfl

/-- `k` steps of the trace-enriched Algorithm 4 Markov chain. -/
@[expose] noncomputable def singlePassTraceRunPMF (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) :
    ℕ → PMF (SinglePassTrace V)
  | 0 => PMF.pure (singlePassTraceInit G)
  | k + 1 => (singlePassTraceRunPMF G c ε k).bind (singlePassTraceStepPMF c ε)

/-- Base step (`k = 0`) of `singlePassTraceRunPMF`. -/
@[simp]
theorem singlePassTraceRunPMF_zero (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) :
    singlePassTraceRunPMF G c ε 0 = PMF.pure (singlePassTraceInit G) := rfl

/-- Recursive step (`k + 1`) of `singlePassTraceRunPMF`. -/
@[simp]
theorem singlePassTraceRunPMF_succ (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) (k : ℕ) :
    singlePassTraceRunPMF G c ε (k + 1) =
      (singlePassTraceRunPMF G c ε k).bind (singlePassTraceStepPMF c ε) := rfl

/-- Projecting the trace-enriched execution recovers `algRandomRunPMF`. -/
theorem singlePassTraceRunPMF_map_toState (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ)
    (k : ℕ) :
    (singlePassTraceRunPMF G c ε k).map SinglePassTrace.toState = algRandomRunPMF G c ε k := by
  induction k with
  | zero =>
    simp only [singlePassTraceRunPMF_zero, algRandomRunPMF_zero, PMF.map, PMF.pure_bind,
      Function.comp_def]
    rfl
  | succ k ih =>
    rw [singlePassTraceRunPMF_succ, algRandomRunPMF_succ, PMF.map_bind, ← ih, PMF.bind_map]
    congr 1; funext tr
    simp only [Function.comp_apply, singlePassTraceStepPMF, PMF.map_comp]
    have hcomp : SinglePassTrace.toState ∘ tr.extend = id := funext tr.extend_toState
    rw [hcomp, PMF.map_id]

/-- Helper: `splitAfterCount` on a nodup listing of `E_rem1 ⊆ edgeFinset G` produces the exact
same prefix/suffix split for `S ×ˢ T` as for `A₁ = E_rem1 ∩ edgesBetween G S T`. -/
private theorem splitAfterCount_prod_eq_inter (G : Digraph V) [DecidableRel G.Adj]
    (S T : Finset V) {E_rem1 : Finset (V × V)} (hsub : E_rem1 ⊆ edgeFinset G)
    (x : ℕ) {s : List (V × V)} (hs : ∀ e ∈ s, e ∈ E_rem1) :
    splitAfterCount (S ×ˢ T) x s = splitAfterCount (E_rem1 ∩ edgesBetween G S T) x s :=
  splitAfterCount_congr x fun a ha ↦ by
    have haE : a ∈ E_rem1 := hs a ha
    have haG : G.Adj a.1 a.2 := mem_edgeFinset.1 (hsub haE)
    simp only [Finset.mem_product, Finset.mem_inter, mem_edgesBetween, haE, haG, true_and, and_true]

/-- **Exact Stream-to-`Set-Sample` Marginal Coupling**: drawing `H₁ ← bernoulliSubsetPMF E'_1 p`,
`x ← Bin(n_est, p)`, and reading `H₂` via `splitAfterCount (S ×ˢ T) x` from
`uniformStreamPMF E_rem1` yields `H = H₁ ∪ H₂` with the exact distribution
`setSamplePMF E'_1 (E_rem1 ∩ edgesBetween G S T) n_est p`. -/
theorem stream_setSample_marginal (G : Digraph V) [DecidableRel G.Adj]
    {S T : Finset V} {E'_1 E_rem1 : Finset (V × V)} (hsub : E_rem1 ⊆ edgeFinset G)
    (n_est : ℕ) (p : I) :
    ((bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
      (poissonBinomial (List.replicate n_est p)).bind fun x ↦
        (uniformStreamPMF E_rem1).map fun s₁ ↦
          H₁ ∪ ((splitAfterCount (S ×ˢ T) x s₁).1.filter fun e ↦ decide (e ∈ S ×ˢ T)).toFinset) =
      setSamplePMF E'_1 (E_rem1 ∩ edgesBetween G S T) n_est p := by
  set A₁ := E_rem1 ∩ edgesBetween G S T
  rw [setSamplePMF_eq_bind]
  simp_rw [setSampleStreamPMF_eq_bind]
  congr 1; funext H₁
  rw [PMF.map_bind]
  congr 1; funext x
  rw [← uniformStreamPMF_splitAfterCount_subset E_rem1 A₁ Finset.inter_subset_left x, PMF.map_comp]
  ext H
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun s₁ ↦ ?_
  by_cases hs : s₁ ∈ (uniformStreamPMF E_rem1).support
  · have hsf : s₁.toFinset = E_rem1 := ((mem_support_uniformStreamPMF _).1 hs).2
    have hmem : ∀ e ∈ s₁, e ∈ E_rem1 := fun e he ↦ hsf ▸ List.mem_toFinset.2 he
    have hsp := splitAfterCount_prod_eq_inter G S T hsub x hmem
    have hfilt : ((splitAfterCount (S ×ˢ T) x s₁).1.filter fun e ↦ decide (e ∈ S ×ˢ T)) =
        ((splitAfterCount A₁ x s₁).1.filter fun e ↦ decide (e ∈ A₁)) := by
      rw [hsp]
      have hsub1 : ∀ e ∈ (splitAfterCount A₁ x s₁).1, e ∈ E_rem1 := fun e he ↦ by
        have happ := splitAfterCount_append A₁ x s₁
        exact hmem e (happ ▸ List.mem_append_left _ he)
      refine List.filter_congr fun e he ↦ ?_
      have heE : e ∈ E_rem1 := hsub1 e he
      have heG : G.Adj e.1 e.2 := mem_edgeFinset.1 (hsub heE)
      simp only [A₁, Finset.mem_product, Finset.mem_inter, mem_edgesBetween,
        heE, heG, true_and, and_true]
    simp only [Function.comp_apply, hfilt]
    split_ifs <;> rfl
  · rw [(PMF.apply_eq_zero_iff _ _).2 hs, ite_self, ite_self]

/-- Algebraic helper: `((1 + ε/12)^5 / (1 - ε/12)^3) ≤ 1 + ε` for all `ε ∈ (0, 1)`. -/
theorem singlePass_rescale_factor_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 + ε / 12) ^ 5 / (1 - ε / 12) ^ 3 ≤ 1 + ε := by
  set x := ε / 12 with hx_def
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 / 12 := by rw [hx_def]; linarith
  have h1mx : 0 < 1 - x := by linarith
  have hden : 0 < (1 - x) ^ 3 := pow_pos h1mx 3
  rw [div_le_iff₀ hden]
  have hε_eq : ε = 12 * x := by ring
  rw [hε_eq]
  have hpoly : (1 + 12 * x) * (1 - x) ^ 3 - (1 + x) ^ 5 =
      x * (4 - 43 * x + 25 * x ^ 2 - 17 * x ^ 3 - x ^ 4) := by ring
  have hpos : 0 < 4 - 43 * x + 25 * x ^ 2 - 17 * x ^ 3 - x ^ 4 := by
    have h43 : 43 * x < 43 / 12 := by linarith
    have hx2 : x ^ 2 < 1 / 144 := by nlinarith
    have hx3 : x ^ 3 < 1 / 1728 := by nlinarith
    have hx4 : x ^ 4 < 1 / 20736 := by nlinarith
    nlinarith
  nlinarith

/-- One-step concentration bound for Branch 4 (`Set-Sample` step): given a valid partition
`E'_1 ∪ A₁ = edgesBetween G S T` with `1 ≤ n_est ≤ |A₁|`, `n_est / |A₁| ≥ (1 - ε)² / (1 + ε)`,
and `s_est ∈ [((1 - ε)/(1 + ε)) |E_G(S, T)|, |E_G(S, T)|]`, the sampled graph
`H ← setSamplePMF E'_1 A₁ n_est p` satisfies both the `((1 + ε)⁴ / (1 - ε)²)` peeled-degree
bounds and the `(1 + ε)² n ξ / (1 - ε)²` edge-count bound except with probability
`≤ 2 / n^6 + 1 / n^7`. -/
theorem singlePass_setSample_step_fail_le (G : Digraph V) [DecidableRel G.Adj]
    {S T : Finset V} (hSne : S.Nonempty) (hTne : T.Nonempty)
    {E'_1 A₁ : Finset (V × V)} (hdisj : Disjoint E'_1 A₁)
    (hpart : E'_1 ∪ A₁ = edgesBetween G S T)
    {n_est : ℕ} (hn_pos : 0 < n_est) (hn_le : n_est ≤ A₁.card)
    {ε s_est : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V)
    (hs_pos : 0 < s_est)
    (hs_lo : ((1 - ε) / (1 + ε)) * ((edgesBetween G S T).card : ℝ) ≤ s_est)
    (hs_hi : s_est ≤ ((edgesBetween G S T).card : ℝ))
    (hfrac : (1 - ε) ^ 2 / (1 + ε) * (A₁.card : ℝ) ≤ (n_est : ℝ))
    (p : I) (hp_eq : (p : ℝ) = (Fintype.card V : ℝ) * threshold (Fintype.card V) ε /
      ((1 - ε) * s_est)) :
    let n := Fintype.card V
    let ξ := threshold n ε
    let E := edgesBetween G S T
    ((setSamplePMF E'_1 A₁ n_est p).toOuterMeasure
      {H | ¬ (
        (H.card : ℝ) ≤ (1 + ε) ^ 2 * ((n : ℝ) * ξ / (1 - ε) ^ 2) ∧
        (∀ u ∈ peelSetS (digraphOfEdges H) ε S T,
          (outDegIn G u T : ℝ) ≤
            ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((E.card : ℝ) / (S.card : ℝ))) ∧
        (∀ v ∈ peelSetT (digraphOfEdges H) ε S T,
          (inDegIn G S v : ℝ) ≤
            ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((E.card : ℝ) / (T.card : ℝ))))}).toReal ≤
      2 / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 7 := by
  intro n ξ E
  have h1ε : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hSne.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.2 hTne.card_pos
  have hS_le_n : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_univ S
  have hT_le_n : (T.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_univ T
  have hxi_pos : 0 < ξ := threshold_pos hn2 hε0
  have hp_pos : 0 < (p : ℝ) := by rw [hp_eq]; positivity
  have hA1_pos : (0 : ℝ) < (A₁.card : ℝ) := Nat.cast_pos.2 (hn_pos.trans_le hn_le)
  set q : ℝ := ((n_est : ℝ) / (A₁.card : ℝ)) * (p : ℝ)
  have hq_pos : 0 < q := mul_pos (div_pos (Nat.cast_pos.2 hn_pos) hA1_pos) hp_pos
  have hqp : q ≤ (p : ℝ) := by
    have hle1 : (n_est : ℝ) / (A₁.card : ℝ) ≤ 1 := (div_le_one hA1_pos).2 (Nat.cast_le.2 hn_le)
    nlinarith
  have hq_lo : ((1 - ε) ^ 2 / (1 + ε)) * (p : ℝ) ≤ q := by
    have h1 : (1 - ε) ^ 2 / (1 + ε) ≤ (n_est : ℝ) / (A₁.card : ℝ) :=
      (le_div_iff₀ hA1_pos).2 hfrac
    exact mul_le_mul_of_nonneg_right h1 hp_pos.le
  set μ := setSamplePMF E'_1 A₁ n_est p
  have hsupp : ∀ H ∈ μ.support, H ⊆ E'_1 ∪ A₁ := fun _ hH ↦ subset_of_mem_support_setSamplePMF hH
  have hprob : ∀ e ∈ E'_1 ∪ A₁,
      q ≤ (μ.toOuterMeasure {H | e ∈ H}).toReal ∧
      (μ.toOuterMeasure {H | e ∈ H}).toReal ≤ (p : ℝ) := by
    intro e he
    rcases Finset.mem_union.1 he with he1 | he2
    · rw [(setSamplePMF_prob_mem hdisj hn_le p).1 he1]; exact ⟨hqp, le_rfl⟩
    · rw [(setSamplePMF_prob_mem hdisj hn_le p).2 he2]; exact ⟨le_rfl, hqp⟩
  have hdeg_fail := negCorr_digraph_degree_bounds (E'_1 ∪ A₁) hsupp
    (setSamplePMF_negativelyCorrelated hdisj hn_le p) hq_pos hqp hε0 hε1 hn2 hprob
  have hm_xi : ξ ≤ (p : ℝ) * ((E'_1 ∪ A₁).card : ℝ) := by
    rw [hpart, hp_eq]
    have h1 : (1 - ε) * s_est ≤ (n : ℝ) * (E.card : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    have h2 : ξ * ((1 - ε) * s_est) ≤ ((n : ℝ) * ξ) * (E.card : ℝ) := by nlinarith
    calc ξ ≤ ((n : ℝ) * ξ) * (E.card : ℝ) / ((1 - ε) * s_est) :=
          (le_div_iff₀ (mul_pos h1ε hs_pos)).2 h2
      _ = (n : ℝ) * ξ / ((1 - ε) * s_est) * (E.card : ℝ) := by ring
  have hcard_fail := (negCorr_card_upper_tail (E'_1 ∪ A₁) hsupp
    (setSamplePMF_negativelyCorrelated hdisj hn_le p).1 hε0 hε1 hn2
    (fun e he ↦ (hprob e he).2) (m := (p : ℝ) * (E.card : ℝ))
    (by rwa [hpart] at hm_xi) (by rw [hpart])).trans (inv_pow20_le_inv_pow7 (by omega))
  let B_deg : Set (Finset (V × V)) :=
    {H | ¬ ∀ v : V,
      (ξ / q ≤ (inDeg (digraphOfEdges (E'_1 ∪ A₁)) v : ℝ) →
        q * (inDeg (digraphOfEdges (E'_1 ∪ A₁)) v : ℝ) ≤
          (1 + ε) * (inDeg (digraphOfEdges H) v : ℝ)) ∧
      ((inDeg (digraphOfEdges (E'_1 ∪ A₁)) v : ℝ) < ξ / (p : ℝ) →
        (inDeg (digraphOfEdges H) v : ℝ) < 2 * ξ) ∧
      (ξ / q ≤ (outDeg (digraphOfEdges (E'_1 ∪ A₁)) v : ℝ) →
        q * (outDeg (digraphOfEdges (E'_1 ∪ A₁)) v : ℝ) ≤
          (1 + ε) * (outDeg (digraphOfEdges H) v : ℝ)) ∧
      ((outDeg (digraphOfEdges (E'_1 ∪ A₁)) v : ℝ) < ξ / (p : ℝ) →
        (outDeg (digraphOfEdges H) v : ℝ) < 2 * ξ)}
  let B_card : Set (Finset (V × V)) := {H | (1 + ε) * ((p : ℝ) * (E.card : ℝ)) ≤ (H.card : ℝ)}
  have hcov : ∀ H ∈ μ.support,
      H ∈ {H | ¬ (
        (H.card : ℝ) ≤ (1 + ε) ^ 2 * ((n : ℝ) * ξ / (1 - ε) ^ 2) ∧
        (∀ u ∈ peelSetS (digraphOfEdges H) ε S T,
          (outDegIn G u T : ℝ) ≤
            ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((E.card : ℝ) / (S.card : ℝ))) ∧
        (∀ v ∈ peelSetT (digraphOfEdges H) ε S T,
          (inDegIn G S v : ℝ) ≤
            ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((E.card : ℝ) / (T.card : ℝ))))} →
      H ∈ B_deg ∪ B_card := by
    intro H hH hbad
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hdeg_ok := not_not.1 hnot.1
    have hcard_ok : (H.card : ℝ) < (1 + ε) * ((p : ℝ) * (E.card : ℝ)) := lt_of_not_ge hnot.2
    have hHE : H ⊆ E := by dsimp only [E]; rw [← hpart]; exact hsupp H hH
    have hEH : edgesBetween (digraphOfEdges H) S T = H := by
      ext ⟨u, v⟩
      simp only [mem_edgesBetween, digraphOfEdges_adj]
      exact ⟨fun h ↦ h.2.2, fun h ↦
        ⟨(mem_edgesBetween.1 (hHE h)).1, (mem_edgesBetween.1 (hHE h)).2.1, h⟩⟩
    have hcard_bound : (H.card : ℝ) ≤ (1 + ε) ^ 2 * ((n : ℝ) * ξ / (1 - ε) ^ 2) := by
      have hE_le : (E.card : ℝ) ≤ ((1 + ε) / (1 - ε)) * s_est := by
        have h1 : (1 - ε) * (E.card : ℝ) ≤ (1 + ε) * s_est := by
          have := (mul_le_mul_iff_left₀ h1p).2 hs_lo
          have hcancel : (1 - ε) / (1 + ε) * (E.card : ℝ) * (1 + ε) = (1 - ε) * (E.card : ℝ) := by
            field_simp [h1p.ne']
          linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ h1ε]; linarith
      calc (H.card : ℝ)
          ≤ (1 + ε) * ((p : ℝ) * (E.card : ℝ)) := hcard_ok.le
        _ ≤ (1 + ε) * ((p : ℝ) * (((1 + ε) / (1 - ε)) * s_est)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE_le hp_pos.le) h1p.le
        _ = (1 + ε) ^ 2 * ((n : ℝ) * ξ / (1 - ε) ^ 2) := by
            rw [hp_eq]; dsimp only [n, ξ]; field_simp [h1ε.ne', hs_pos.ne']
    have hxi_q_le : ξ / q ≤ ((1 + ε) / (1 - ε)) * (s_est / (n : ℝ)) := by
      have hq_lo' : ((1 - ε) / (1 + ε)) * ((n : ℝ) * ξ / s_est) ≤ q := by
        have heq : ((1 - ε) ^ 2 / (1 + ε)) * ((n : ℝ) * ξ / ((1 - ε) * s_est)) =
            ((1 - ε) / (1 + ε)) * ((n : ℝ) * ξ / s_est) := by
          field_simp [h1ε.ne', h1p.ne', hs_pos.ne']
        rwa [hp_eq, heq] at hq_lo
      rw [div_le_iff₀ hq_pos]
      have hmul := mul_le_mul_of_nonneg_left hq_lo'
        (show 0 ≤ ((1 + ε) / (1 - ε)) * (s_est / (n : ℝ)) by positivity)
      have hcancel : ((1 + ε) / (1 - ε)) * (s_est / (n : ℝ)) *
          (((1 - ε) / (1 + ε)) * ((n : ℝ) * ξ / s_est)) = ξ := by
        field_simp [h1ε.ne', h1p.ne', hn_pos'.ne', hs_pos.ne']
      linarith
    have hfac_ge : (1 + ε) / (1 - ε) ≤ (1 + ε) ^ 4 / (1 - ε) ^ 2 := by
      rw [div_le_div_iff₀ h1ε (sq_pos_of_pos h1ε)]
      have h1 : 1 ≤ (1 + ε) ^ 3 := one_le_pow₀ (by linarith)
      have h2 : (1 - ε) ^ 2 ≤ (1 - ε) := by
        rw [sq]; exact mul_le_of_le_one_right h1ε.le (by linarith)
      calc (1 + ε) * (1 - ε) ^ 2
          ≤ (1 + ε) * (1 - ε) := mul_le_mul_of_nonneg_left h2 h1p.le
        _ ≤ (1 + ε) * (1 + ε) ^ 3 * (1 - ε) :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h1p.le h1) h1ε.le
        _ = (1 + ε) ^ 4 * (1 - ε) := by ring
    have hpq_le : (p : ℝ) / q ≤ (1 + ε) / (1 - ε) ^ 2 := by
      rw [div_le_iff₀ hq_pos]
      have hmul := mul_le_mul_of_nonneg_left hq_lo (show 0 ≤ (1 + ε) / (1 - ε) ^ 2 by positivity)
      have hcancel : (1 + ε) / (1 - ε) ^ 2 * ((1 - ε) ^ 2 / (1 + ε) * (p : ℝ)) = (p : ℝ) := by
        field_simp [h1ε.ne', h1p.ne']
      linarith
    apply hbad
    refine ⟨hcard_bound, ?_, ?_⟩
    · intro u hu
      have hu_spec := (mem_peelSetS_iff hSne).1 hu
      have huS : u ∈ S := hu_spec.1
      have hdegH_le : (outDegIn (digraphOfEdges H) u T : ℝ) ≤
          (1 + ε) * ((H.card : ℝ) / (S.card : ℝ)) := by
        simpa only [hEH, mul_div_assoc] using hu_spec.2
      have hout_E : outDeg (digraphOfEdges (E'_1 ∪ A₁)) u = outDegIn G u T := by
        rw [hpart]
        simp only [outDeg_eq_outDegIn, outDegIn_eq_card_filter, digraphOfEdges_adj,
          mem_edgesBetween]
        congr 1; ext v; simp [huS]
      have hout_H : outDeg (digraphOfEdges H) u = outDegIn (digraphOfEdges H) u T := by
        simp only [outDeg_eq_outDegIn, outDegIn_eq_card_filter, digraphOfEdges_adj]
        congr 1; ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨(mem_edgesBetween.1 (hHE h)).2.1, h⟩, fun h ↦ h.2⟩
      by_cases hge : ξ / q ≤ (outDegIn G u T : ℝ)
      · have h1 := (hdeg_ok u).2.2.1 (by rwa [hout_E])
        rw [hout_E, hout_H] at h1
        have h2 : q * (outDegIn G u T : ℝ) ≤
            (1 + ε) ^ 3 * (p : ℝ) * ((E.card : ℝ) / (S.card : ℝ)) := by
          calc q * (outDegIn G u T : ℝ)
              ≤ (1 + ε) * (outDegIn (digraphOfEdges H) u T : ℝ) := h1
            _ ≤ (1 + ε) * ((1 + ε) * ((H.card : ℝ) / (S.card : ℝ))) :=
                mul_le_mul_of_nonneg_left hdegH_le h1p.le
            _ ≤ (1 + ε) * ((1 + ε) * (((1 + ε) * ((p : ℝ) * (E.card : ℝ))) / (S.card : ℝ))) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ h1p.le) h1p.le
                exact div_le_div_of_nonneg_right hcard_ok.le hSpos.le
            _ = (1 + ε) ^ 3 * (p : ℝ) * ((E.card : ℝ) / (S.card : ℝ)) := by ring
        calc (outDegIn G u T : ℝ)
            ≤ (1 + ε) ^ 3 * ((p : ℝ) / q) * ((E.card : ℝ) / (S.card : ℝ)) := by
              have : (outDegIn G u T : ℝ) ≤
                  (1 + ε) ^ 3 * (p : ℝ) * ((E.card : ℝ) / (S.card : ℝ)) / q :=
                (le_div_iff₀ hq_pos).2 (by linarith)
              calc (outDegIn G u T : ℝ)
                  ≤ (1 + ε) ^ 3 * (p : ℝ) * ((E.card : ℝ) / (S.card : ℝ)) / q := this
                _ = (1 + ε) ^ 3 * ((p : ℝ) / q) * ((E.card : ℝ) / (S.card : ℝ)) := by ring
          _ ≤ (1 + ε) ^ 3 * ((1 + ε) / (1 - ε) ^ 2) * ((E.card : ℝ) / (S.card : ℝ)) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpq_le (by positivity)) (by positivity)
          _ = ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((E.card : ℝ) / (S.card : ℝ)) := by ring
      · have hlt : (outDegIn G u T : ℝ) < ξ / q := lt_of_not_ge hge
        have hsn : s_est / (n : ℝ) ≤ (E.card : ℝ) / (S.card : ℝ) := by
          calc s_est / (n : ℝ) ≤ (E.card : ℝ) / (n : ℝ) :=
                div_le_div_of_nonneg_right hs_hi hn_pos'.le
            _ ≤ (E.card : ℝ) / (S.card : ℝ) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) hSpos hS_le_n
        calc (outDegIn G u T : ℝ) ≤ ξ / q := hlt.le
          _ ≤ ((1 + ε) / (1 - ε)) * (s_est / (n : ℝ)) := hxi_q_le
          _ ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((E.card : ℝ) / (S.card : ℝ)) :=
              mul_le_mul hfac_ge hsn (by positivity) (by positivity)
    · intro v hv
      have hv_spec := (mem_peelSetT_iff hTne).1 hv
      have hvT : v ∈ T := hv_spec.1
      have hdegH_le : (inDegIn (digraphOfEdges H) S v : ℝ) ≤
          (1 + ε) * ((H.card : ℝ) / (T.card : ℝ)) := by
        simpa only [hEH, mul_div_assoc] using hv_spec.2
      have hin_E : inDeg (digraphOfEdges (E'_1 ∪ A₁)) v = inDegIn G S v := by
        rw [hpart]
        simp only [inDeg_eq_inDegIn, inDegIn_eq_card_filter, digraphOfEdges_adj, mem_edgesBetween]
        congr 1; ext u; simp [hvT]
      have hin_H : inDeg (digraphOfEdges H) v = inDegIn (digraphOfEdges H) S v := by
        simp only [inDeg_eq_inDegIn, inDegIn_eq_card_filter, digraphOfEdges_adj]
        congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨(mem_edgesBetween.1 (hHE h)).1, h⟩, fun h ↦ h.2⟩
      by_cases hge : ξ / q ≤ (inDegIn G S v : ℝ)
      · have h1 := (hdeg_ok v).1 (by rwa [hin_E])
        rw [hin_E, hin_H] at h1
        have h2 : q * (inDegIn G S v : ℝ) ≤
            (1 + ε) ^ 3 * (p : ℝ) * ((E.card : ℝ) / (T.card : ℝ)) := by
          calc q * (inDegIn G S v : ℝ)
              ≤ (1 + ε) * (inDegIn (digraphOfEdges H) S v : ℝ) := h1
            _ ≤ (1 + ε) * ((1 + ε) * ((H.card : ℝ) / (T.card : ℝ))) :=
                mul_le_mul_of_nonneg_left hdegH_le h1p.le
            _ ≤ (1 + ε) * ((1 + ε) * (((1 + ε) * ((p : ℝ) * (E.card : ℝ))) / (T.card : ℝ))) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ h1p.le) h1p.le
                exact div_le_div_of_nonneg_right hcard_ok.le hTpos.le
            _ = (1 + ε) ^ 3 * (p : ℝ) * ((E.card : ℝ) / (T.card : ℝ)) := by ring
        calc (inDegIn G S v : ℝ)
            ≤ (1 + ε) ^ 3 * ((p : ℝ) / q) * ((E.card : ℝ) / (T.card : ℝ)) := by
              have : (inDegIn G S v : ℝ) ≤
                  (1 + ε) ^ 3 * (p : ℝ) * ((E.card : ℝ) / (T.card : ℝ)) / q :=
                (le_div_iff₀ hq_pos).2 (by linarith)
              calc (inDegIn G S v : ℝ)
                  ≤ (1 + ε) ^ 3 * (p : ℝ) * ((E.card : ℝ) / (T.card : ℝ)) / q := this
                _ = (1 + ε) ^ 3 * ((p : ℝ) / q) * ((E.card : ℝ) / (T.card : ℝ)) := by ring
          _ ≤ (1 + ε) ^ 3 * ((1 + ε) / (1 - ε) ^ 2) * ((E.card : ℝ) / (T.card : ℝ)) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpq_le (by positivity)) (by positivity)
          _ = ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((E.card : ℝ) / (T.card : ℝ)) := by ring
      · have hlt : (inDegIn G S v : ℝ) < ξ / q := lt_of_not_ge hge
        have htn : s_est / (n : ℝ) ≤ (E.card : ℝ) / (T.card : ℝ) := by
          calc s_est / (n : ℝ) ≤ (E.card : ℝ) / (n : ℝ) :=
                div_le_div_of_nonneg_right hs_hi hn_pos'.le
            _ ≤ (E.card : ℝ) / (T.card : ℝ) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) hTpos hT_le_n
        calc (inDegIn G S v : ℝ) ≤ ξ / q := hlt.le
          _ ≤ ((1 + ε) / (1 - ε)) * (s_est / (n : ℝ)) := hxi_q_le
          _ ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((E.card : ℝ) / (T.card : ℝ)) :=
              mul_le_mul hfac_ge htn (by positivity) (by positivity)
  have hmono := toOuterMeasure_toReal_le_of_support_subset μ hcov
  have hunion := toOuterMeasure_union_toReal_le μ B_deg B_card
  linarith

/-- Full good-trace invariant for Algorithm 4 (`alg:random`) after `k` iterations. -/
@[expose] def GoodSinglePassTrace (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) (k : ℕ)
    (tr : SinglePassTrace V) : Prop :=
  let n := Fintype.card V
  tr.step = k ∧
  tr.histS 0 = Finset.univ ∧ tr.histT 0 = Finset.univ ∧
  (∀ t < k, tr.histS (t + 1) ⊆ tr.histS t ∧ tr.histT (t + 1) ⊆ tr.histT t) ∧
  (∀ t < k, tr.haltedAt t = true → tr.haltedAt (t + 1) = true) ∧
  (∀ t < k, tr.haltedAt (t + 1) = true →
    tr.histS (t + 1) = tr.histS t ∧ tr.histT (t + 1) = tr.histT t) ∧
  (∀ t < k, tr.haltedAt (t + 1) = false → (tr.histS t).Nonempty → (tr.histT t).Nonempty →
    (((tr.histS (t + 1)).card * (tr.histT (t + 1)).card : ℕ) : ℝ) <
      (((tr.histS t).card * (tr.histT t).card : ℕ) : ℝ) / (1 + ε)) ∧
  tr.E' ⊆ edgesBetween G (tr.histS k) (tr.histT k) ∧
  tr.E_rem ⊆ edgeFinset G ∧
  Disjoint tr.E' tr.E_rem ∧
  tr.E' ∪ (tr.E_rem ∩ edgesBetween G (tr.histS k) (tr.histT k)) =
    edgesBetween G (tr.histS k) (tr.histT k) ∧
  0 ≤ tr.bestEst ∧ tr.bestEst ≤ density G tr.bestS tr.bestT ∧
  (tr.haltedAt k = true → maxDensityWithin G (tr.histS k) (tr.histT k) ≤ tr.bestEst) ∧
  (∀ t < k, tr.haltedAt (t + 1) = false →
    ((1 - ε) / (1 + ε)) * density G (tr.histS t) (tr.histT t) ≤ tr.bestEst) ∧
  (∀ t < k,
    (tr.histT (t + 1) = tr.histT t ∧ ∀ u ∈ tr.histS t, u ∉ tr.histS (t + 1) →
      Real.sqrt c * (outDegIn G u (tr.histT t) : ℝ) ≤
        ((1 + ε) ^ 4 / (1 - ε) ^ 2) * density G (tr.histS t) (tr.histT t)) ∨
    (tr.histS (t + 1) = tr.histS t ∧ ∀ v ∈ tr.histT t, v ∉ tr.histT (t + 1) →
      (1 / Real.sqrt c) * (inDegIn G (tr.histS t) v : ℝ) ≤
        ((1 + ε) ^ 4 / (1 - ε) ^ 2) * density G (tr.histS t) (tr.histT t))) ∧
  (tr.haltedAt k = false →
    (tr.E'.card : ℝ) ≤ (k : ℝ) * (6 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2)) ∧
  (tr.peakEdges : ℝ) ≤ 2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2)

/-- Helper: stuttering a halted or empty trace preserves `GoodSinglePassTrace`. -/
theorem goodSinglePassTrace_extend_halt (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} {k : ℕ} {tr : SinglePassTrace V} (htr : GoodSinglePassTrace G c ε k tr)
    (hhalt : tr.toState.halted ∨ tr.toState.S = ∅ ∨ tr.toState.T = ∅) :
    GoodSinglePassTrace G c ε (k + 1) (tr.extend { tr.toState with halted := true }) := by
  rcases htr with ⟨hstep, h0S, h0T, hsub, hhm, hheq, hshrink, hE'sub, hEremsub, hdisj, hpart,
    hbest0, hbest_le, hhalt_end, hbest_t, hdeg, _, hpeak0⟩
  set S := tr.histS k
  set T := tr.histT k
  have htoS : tr.toState.S = S := by simp [SinglePassTrace.toState, hstep, S]
  have htoT : tr.toState.T = T := by simp [SinglePassTrace.toState, hstep, T]
  have htoH : tr.toState.halted = tr.haltedAt k := by simp [SinglePassTrace.toState, hstep]
  have hend_le : maxDensityWithin G S T ≤ tr.bestEst := by
    rcases hhalt with hh | hS0 | hT0
    · exact hhalt_end (by rwa [← htoH])
    · rw [htoS] at hS0
      have : maxDensityWithin G S T = 0 := by
        have hs := bestSubgraphWithin_spec G S T
        have h1 : (bestSubgraphWithin G S T).1 = ∅ := Finset.subset_empty.1 (hS0 ▸ hs.1)
        rw [← hs.2.2, h1, density_empty_left]
      linarith
    · rw [htoT] at hT0
      have : maxDensityWithin G S T = 0 := by
        have hs := bestSubgraphWithin_spec G S T
        have h1 : (bestSubgraphWithin G S T).2 = ∅ := Finset.subset_empty.1 (hT0 ▸ hs.2.1)
        rw [← hs.2.2, h1, density_empty_right]
      linarith
  refine ⟨by simp [SinglePassTrace.extend, hstep],
    by simp [SinglePassTrace.extend, hstep, h0S],
    by simp [SinglePassTrace.extend, hstep, h0T],
    ?_, ?_, ?_, ?_,
    by simp only [SinglePassTrace.extend, hstep, ite_true, SinglePassTrace.toState]; exact hE'sub,
    hEremsub, hdisj,
    by simp only [SinglePassTrace.extend, hstep, ite_true, SinglePassTrace.toState]; exact hpart,
    hbest0, hbest_le,
    by intro _; simp only [SinglePassTrace.extend, hstep, ite_true, SinglePassTrace.toState]
       exact hend_le,
    ?_, ?_,
    by intro h; simp [SinglePassTrace.extend, hstep] at h,
    hpeak0⟩
  · intro t ht
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | rfl
    · simp only [SinglePassTrace.extend, hstep, show t + 1 ≠ k + 1 by omega,
        show t ≠ k + 1 by omega, ite_false]; exact hsub t htk
    · simp [SinglePassTrace.extend, hstep, SinglePassTrace.toState]
  · intro t ht hht
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | rfl
    · simp only [SinglePassTrace.extend, hstep, show t + 1 ≠ k + 1 by omega,
        show t ≠ k + 1 by omega, ite_false] at hht ⊢; exact hhm t htk hht
    · simp [SinglePassTrace.extend, hstep]
  · intro t ht hht
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | rfl
    · simp only [SinglePassTrace.extend, hstep, show t + 1 ≠ k + 1 by omega,
        show t ≠ k + 1 by omega, ite_false] at hht ⊢; exact hheq t htk hht
    · simp [SinglePassTrace.extend, hstep, SinglePassTrace.toState]
  · intro t ht hnf hSt hTt
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | rfl
    · simp only [SinglePassTrace.extend, hstep, show t + 1 ≠ k + 1 by omega,
        show t ≠ k + 1 by omega, ite_false] at hnf hSt hTt ⊢
      exact hshrink t htk hnf hSt hTt
    · simp [SinglePassTrace.extend, hstep] at hnf
  · intro t ht hnf
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | rfl
    · simp only [SinglePassTrace.extend, hstep, show t + 1 ≠ k + 1 by omega,
        show t ≠ k + 1 by omega, ite_false] at hnf ⊢; exact hbest_t t htk hnf
    · simp [SinglePassTrace.extend, hstep] at hnf
  · intro t ht
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | rfl
    · simp only [SinglePassTrace.extend, hstep, show t + 1 ≠ k + 1 by omega,
        show t ≠ k + 1 by omega, ite_false]; exact hdeg t htk
    · left
      simp only [SinglePassTrace.extend, hstep, ite_true, show t ≠ t + 1 by omega,
        ite_false, SinglePassTrace.toState]
      exact ⟨trivial, fun _ hu hnot ↦ (hnot hu).elim⟩

/-- Helper: absorbing all remaining relevant edges via `algRandomAbsorb` preserves
`GoodSinglePassTrace` whenever the new peak count stays within the `2800 n (log n)² / (ε³ (1-ε)²)`
budget. -/
theorem goodSinglePassTrace_extend_absorb (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} {k : ℕ} {tr : SinglePassTrace V} (htr : GoodSinglePassTrace G c ε k tr)
    (extraPeak : ℕ)
    (hpeak : ((tr.E'.card + extraPeak +
        (tr.E_rem.filter fun e ↦ e.1 ∈ tr.histS k ∧ e.2 ∈ tr.histT k).card : ℕ) : ℝ) ≤
      2800 * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 /
        (ε ^ 3 * (1 - ε) ^ 2)) :
    GoodSinglePassTrace G c ε (k + 1) (tr.extend (algRandomAbsorb tr.toState extraPeak)) := by
  rcases htr with ⟨hstep, h0S, h0T, hsub, hhm, hheq, hshrink, hE'sub, hEremsub, hdisj, hpart,
    hbest0, hbest_le, hhalt_end, hbest_t, hdeg, hE'card, hpeak0⟩
  set S := tr.histS k
  set T := tr.histT k
  have htoS : tr.toState.S = S := by simp [SinglePassTrace.toState, hstep, S]
  have htoT : tr.toState.T = T := by simp [SinglePassTrace.toState, hstep, T]
  have hEadd_eq : (tr.E_rem.filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ T) =
      tr.E_rem ∩ edgesBetween G S T := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_inter, mem_edgesBetween]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, mem_edgeFinset.1 (hEremsub h1)⟩,
      fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩⟩
  set E'_fin := tr.E' ∪ (tr.E_rem.filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ T)
  have hE'fin_eq : E'_fin = edgesBetween G S T := by
    dsimp only [E'_fin]; rw [hEadd_eq]; exact hpart
  have hdens_eq : ∀ X Y : Finset V, X ⊆ S → Y ⊆ T →
      density (digraphOfEdges E'_fin) X Y = density G X Y := by
    intro X Y hXS hYT
    rw [density_eq_div, density_eq_div]
    have hcard : (edgesBetween (digraphOfEdges E'_fin) X Y).card = (edgesBetween G X Y).card := by
      congr 1; ext ⟨u, v⟩
      simp only [mem_edgesBetween, digraphOfEdges_adj, hE'fin_eq]
      exact ⟨fun ⟨h1, h2, _, _, h3⟩ ↦ ⟨h1, h2, h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hXS h1, hYT h2, h3⟩⟩
    rw [hcard]
  set sol := bestSubgraphWithin (digraphOfEdges E'_fin) S T
  have hsol_spec := bestSubgraphWithin_spec (digraphOfEdges E'_fin) S T
  have hsol_dens : density (digraphOfEdges E'_fin) sol.1 sol.2 = density G sol.1 sol.2 :=
    hdens_eq sol.1 sol.2 hsol_spec.1 hsol_spec.2.1
  have hmax_eq : maxDensityWithin (digraphOfEdges E'_fin) S T = maxDensityWithin G S T := by
    have h1 : maxDensityWithin (digraphOfEdges E'_fin) S T ≤ maxDensityWithin G S T := by
      rw [← hsol_spec.2.2, hsol_dens]
      exact density_le_maxDensityWithin (G := G) hsol_spec.1 hsol_spec.2.1
    have h2 : maxDensityWithin G S T ≤ maxDensityWithin (digraphOfEdges E'_fin) S T := by
      set solG := bestSubgraphWithin G S T
      have hg := bestSubgraphWithin_spec G S T
      rw [← hg.2.2, ← hdens_eq solG.1 solG.2 hg.1 hg.2.1]
      exact density_le_maxDensityWithin (G := digraphOfEdges E'_fin) hg.1 hg.2.1
    exact le_antisymm h1 h2
  set d_sol := density (digraphOfEdges E'_fin) sol.1 sol.2
  have hd_sol_eq : d_sol = maxDensityWithin G S T := hsol_spec.2.2.trans hmax_eq
  set st' := algRandomAbsorb tr.toState extraPeak
  have hst'S : st'.S = S := htoS
  have hst'T : st'.T = T := htoT
  have hst'halt : st'.halted = true := algRandomAbsorb_halted _ _
  have hst'E' : st'.E' = E'_fin := by
    rw [show st' = algRandomAbsorb tr.toState extraPeak from rfl, algRandomAbsorb_E']
    simp only [SinglePassTrace.toState_S, SinglePassTrace.toState_T, SinglePassTrace.toState_E',
      SinglePassTrace.toState_E_rem, hstep, E'_fin, S, T]
  have hst'Erem : st'.E_rem = ∅ := algRandomAbsorb_E_rem _ _
  have hbest_spec := algRandomAbsorb_best_eq tr.toState extraPeak
  simp only [SinglePassTrace.toState_S, SinglePassTrace.toState_T, SinglePassTrace.toState_E',
    SinglePassTrace.toState_E_rem, SinglePassTrace.toState_bestS, SinglePassTrace.toState_bestT,
    SinglePassTrace.toState_bestEst, hstep] at hbest_spec
  have hbest_ge_old : tr.bestEst ≤ st'.bestEst := by
    rw [show st'.bestEst = _ from hbest_spec.2.2]; split_ifs <;> linarith
  have hbest_ge_sol : d_sol ≤ st'.bestEst := by
    rw [show st'.bestEst = _ from hbest_spec.2.2]; split_ifs <;> linarith
  have hbest_le_dens : st'.bestEst ≤ density G st'.bestS st'.bestT := by
    rw [show st'.bestEst = _ from hbest_spec.2.2, show st'.bestS = _ from hbest_spec.1,
      show st'.bestT = _ from hbest_spec.2.1]
    split_ifs
    · exact hsol_dens.le
    · exact hbest_le
  have hpeak_le : (st'.peakEdges : ℝ) ≤
      2800 * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 /
        (ε ^ 3 * (1 - ε) ^ 2) := by
    have hpeq : st'.peakEdges = max tr.peakEdges
        (tr.E'.card + extraPeak + (tr.E_rem.filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ T).card) := by
      rw [show st' = algRandomAbsorb tr.toState extraPeak from rfl, algRandomAbsorb_peakEdges]
      simp only [SinglePassTrace.toState_S, SinglePassTrace.toState_T, SinglePassTrace.toState_E',
        SinglePassTrace.toState_E_rem, SinglePassTrace.toState_peakEdges, hstep, S, T]
    rw [hpeq, Nat.cast_max]
    exact max_le hpeak0 hpeak
  refine ⟨by simp [SinglePassTrace.extend, hstep],
    by simp [SinglePassTrace.extend, hstep, h0S],
    by simp [SinglePassTrace.extend, hstep, h0T],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hbest0.trans hbest_ge_old, hbest_le_dens, ?_, ?_, ?_, ?_, hpeak_le⟩
  · intro t ht
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | rfl
    · simp only [SinglePassTrace.extend, hstep, show t + 1 ≠ k + 1 by omega,
        show t ≠ k + 1 by omega, ite_false]
      exact hsub t htk
    · simp only [SinglePassTrace.extend, hstep, ite_true, show t ≠ t + 1 by omega, ite_false,
        hst'S, hst'T]
      exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  · intro t ht hht
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | rfl
    · simp only [SinglePassTrace.extend, hstep, show t + 1 ≠ k + 1 by omega,
        show t ≠ k + 1 by omega, ite_false] at hht ⊢
      exact hhm t htk hht
    · simp [SinglePassTrace.extend, hstep, hst'halt]
  · intro t ht hht
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | rfl
    · simp only [SinglePassTrace.extend, hstep, show t + 1 ≠ k + 1 by omega,
        show t ≠ k + 1 by omega, ite_false] at hht ⊢
      exact hheq t htk hht
    · simp only [SinglePassTrace.extend, hstep, ite_true, show t ≠ t + 1 by omega, ite_false,
        hst'S, hst'T]
      exact ⟨rfl, rfl⟩
  · intro t ht hnf hSt hTt
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | rfl
    · simp only [SinglePassTrace.extend, hstep, show t + 1 ≠ k + 1 by omega,
        show t ≠ k + 1 by omega, ite_false] at hnf hSt hTt ⊢
      exact hshrink t htk hnf hSt hTt
    · simp only [SinglePassTrace.extend, hstep, ite_true, hst'halt] at hnf
      cases hnf
  · simp only [SinglePassTrace.extend, hstep, ite_true, hst'S, hst'T, hst'E', hE'fin_eq]
    exact Finset.Subset.refl _
  · simp [SinglePassTrace.extend, hst'Erem]
  · simp [SinglePassTrace.extend, hst'Erem]
  · simp [SinglePassTrace.extend, hstep, hst'S, hst'T, hst'E', hst'Erem, hE'fin_eq]
  · intro _
    simp only [SinglePassTrace.extend, hstep, ite_true, hst'S, hst'T]
    exact hd_sol_eq.symm.trans_le hbest_ge_sol
  · intro t ht hnf
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | rfl
    · simp only [SinglePassTrace.extend, hstep, show t + 1 ≠ k + 1 by omega,
        show t ≠ k + 1 by omega, ite_false] at hnf ⊢
      exact (hbest_t t htk hnf).trans hbest_ge_old
    · simp only [SinglePassTrace.extend, hstep, ite_true, hst'halt] at hnf
      cases hnf
  · intro t ht
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | rfl
    · simp only [SinglePassTrace.extend, hstep, show t + 1 ≠ k + 1 by omega,
        show t ≠ k + 1 by omega, ite_false]
      exact hdeg t htk
    · left
      simp only [SinglePassTrace.extend, hstep, ite_true, show t ≠ t + 1 by omega, ite_false,
        hst'S, hst'T]
      exact ⟨rfl, fun _ hu hnot ↦ (hnot hu).elim⟩
  · intro hnf
    simp only [SinglePassTrace.extend, hstep, ite_true, hst'halt] at hnf
    cases hnf

/-- Deterministic Branch-4 trace extension helper for `GoodSinglePassTrace`:
given a good trace `tr` at step `k` and a sampled `H = H₁ ∪ H₂` satisfying the degree and
cardinality bounds, extending `tr` by one `vsetsUpdate` step preserves `GoodSinglePassTrace`. -/
theorem goodSinglePassTrace_extend_peel (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) {k : ℕ} {tr : SinglePassTrace V}
    (htr : GoodSinglePassTrace G c ε k tr)
    (hnf_k : tr.haltedAt k = false)
    (hSne : (tr.histS k).Nonempty) (hTne : (tr.histT k).Nonempty)
    {E_A H₁ : Finset (V × V)} {x : ℕ} {s₁ : List (V × V)}
    {best : Finset V × Finset V × ℝ}
    (hEA_sub : E_A ⊆ tr.E_rem)
    (hEA_le : (E_A.card : ℝ) ≤
      2 * (Fintype.card V : ℝ) * threshold (Fintype.card V) ε / (1 - ε) ^ 2)
    (hk1_mem : ((k + 1 : ℕ) : ℝ) *
        (6 * (Fintype.card V : ℝ) * threshold (Fintype.card V) ε / (1 - ε) ^ 2) ≤
      2800 * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2))
    (hs1n : s₁.Nodup) (hs1f : s₁.toFinset = tr.E_rem \ E_A)
    (hbest_ge_old : tr.bestEst ≤ best.2.2)
    (hbest_ge_dens : ((1 - ε) / (1 + ε)) * density G (tr.histS k) (tr.histT k) ≤ best.2.2)
    (hbest_le_dens : best.2.2 ≤ density G best.1 best.2.1)
    (hHcard : ((H₁ ∪ ((splitAfterCount (tr.histS k ×ˢ tr.histT k) x s₁).1.filter
        fun e ↦ decide (e ∈ tr.histS k ×ˢ tr.histT k)).toFinset).card : ℝ) ≤
      (1 + ε) ^ 2 * ((Fintype.card V : ℝ) * threshold (Fintype.card V) ε / (1 - ε) ^ 2))
    (hHS : ∀ u ∈ peelSetS (digraphOfEdges (H₁ ∪
        ((splitAfterCount (tr.histS k ×ˢ tr.histT k) x s₁).1.filter
          fun e ↦ decide (e ∈ tr.histS k ×ˢ tr.histT k)).toFinset)) ε (tr.histS k) (tr.histT k),
      (outDegIn G u (tr.histT k) : ℝ) ≤
        ((1 + ε) ^ 4 / (1 - ε) ^ 2) *
          (((edgesBetween G (tr.histS k) (tr.histT k)).card : ℝ) / ((tr.histS k).card : ℝ)))
    (hHT : ∀ v ∈ peelSetT (digraphOfEdges (H₁ ∪
        ((splitAfterCount (tr.histS k ×ˢ tr.histT k) x s₁).1.filter
          fun e ↦ decide (e ∈ tr.histS k ×ˢ tr.histT k)).toFinset)) ε (tr.histS k) (tr.histT k),
      (inDegIn G (tr.histS k) v : ℝ) ≤
        ((1 + ε) ^ 4 / (1 - ε) ^ 2) *
          (((edgesBetween G (tr.histS k) (tr.histT k)).card : ℝ) / ((tr.histT k).card : ℝ))) :
    let S := tr.histS k
    let T := tr.histT k
    let E'_1 := tr.E' ∪ (E_A ∩ (tr.E_rem ∩ edgesBetween G S T))
    let sp := splitAfterCount (S ×ˢ T) x s₁
    let H₂ := (sp.1.filter fun e ↦ decide (e ∈ S ×ˢ T)).toFinset
    let H := H₁ ∪ H₂
    let next := vsetsUpdate (digraphOfEdges H) c ε S T
    GoodSinglePassTrace G c ε (k + 1)
      (tr.extend
        { S := next.1, T := next.2, bestS := best.1, bestT := best.2.1, bestEst := best.2.2,
          E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
          E_rem := sp.2.toFinset,
          peakEdges := max tr.peakEdges (tr.E'.card + E_A.card + H₂.card),
          halted := false }) := by
  intro S T E'_1 sp H₂ H next
  rcases htr with ⟨hstep, h0S, h0T, hsub, hhm, hheq, hshrink, hE'sub, hEremsub, hdisj, hpart,
    hbest0, _, _, hbest_t, hdeg, hE'card, hpeak0⟩
  set n := Fintype.card V
  have h1ε : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hSne.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.2 hTne.card_pos
  have hsqrt_pos : 0 < Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) :=
    Real.sqrt_pos.2 (mul_pos hSpos hTpos)
  have hE'k : (tr.E'.card : ℝ) ≤ (k : ℝ) * (6 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) :=
    hE'card hnf_k
  have hErem1_sub : tr.E_rem \ E_A ⊆ edgeFinset G := Finset.sdiff_subset.trans hEremsub
  have hpart1 : E'_1 ∪ ((tr.E_rem \ E_A) ∩ edgesBetween G S T) = edgesBetween G S T := by
    ext e
    simp only [Finset.mem_union, E'_1, Finset.mem_inter, Finset.mem_sdiff]
    rw [← hpart]
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  have hnext_sub := vsetsUpdate_subset (digraphOfEdges H) c ε S T
  have happ := splitAfterCount_append (S ×ˢ T) x s₁
  have hda := List.nodup_append.1 (happ.symm ▸ hs1n)
  have hsp2_sub : sp.2.toFinset ⊆ tr.E_rem \ E_A := fun e he ↦
    hs1f ▸ List.mem_toFinset.2 (happ ▸ List.mem_append_right _ (List.mem_toFinset.1 he))
  have hH2_sub_sp1 : H₂ ⊆ sp.1.toFinset := fun e he ↦
    List.mem_toFinset.2 (List.mem_of_mem_filter (List.mem_toFinset.1 he))
  have hsp1_disj_sp2 : Disjoint sp.1.toFinset sp.2.toFinset := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact hda.2.2 e (List.mem_toFinset.1 h1) e (List.mem_toFinset.1 h2) rfl
  have hH2_sub_E : H₂ ⊆ edgesBetween G S T := fun e he ↦ by
    have hm := List.mem_filter.1 (List.mem_toFinset.1 he)
    have he1 : e ∈ tr.E_rem \ E_A := hs1f ▸ List.mem_toFinset.2 (happ ▸ List.mem_append_left _ hm.1)
    have hprod := Finset.mem_product.1 (of_decide_eq_true hm.2)
    exact mem_edgesBetween.2 ⟨hprod.1, hprod.2, mem_edgeFinset.1 (hErem1_sub he1)⟩
  have hE'1_sub_E : E'_1 ⊆ edgesBetween G S T :=
    Finset.union_subset hE'sub (Finset.inter_subset_right.trans Finset.inter_subset_right)
  have hE'new_sub : ((E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2) ⊆
      edgesBetween G next.1 next.2 := by
    intro e he
    rcases Finset.mem_filter.1 he with ⟨h1, h2, h3⟩
    have heE : e ∈ edgesBetween G S T := Finset.union_subset hE'1_sub_E hH2_sub_E h1
    exact mem_edgesBetween.2 ⟨h2, h3, (mem_edgesBetween.1 heE).2.2⟩
  have hdisj_new : Disjoint ((E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2)
      sp.2.toFinset := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have h1' := (Finset.mem_filter.1 h1).1
    rcases Finset.mem_union.1 h1' with hE1 | hH2
    · have he_rem1 : e ∈ tr.E_rem \ E_A := hsp2_sub h2
      rcases Finset.mem_union.1 hE1 with hE' | hEA
      · exact Finset.disjoint_left.1 hdisj hE' (Finset.mem_sdiff.1 he_rem1).1
      · exact (Finset.mem_sdiff.1 he_rem1).2 (Finset.mem_inter.1 hEA).1
    · exact Finset.disjoint_left.1 hsp1_disj_sp2 (hH2_sub_sp1 hH2) h2
  have hpart_new : ((E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2) ∪
      (sp.2.toFinset ∩ edgesBetween G next.1 next.2) = edgesBetween G next.1 next.2 := by
    refine Finset.Subset.antisymm (Finset.union_subset hE'new_sub Finset.inter_subset_right) ?_
    intro e he
    rcases mem_edgesBetween.1 he with ⟨h1, h2, h3⟩
    have heST : e ∈ edgesBetween G S T := mem_edgesBetween.2 ⟨hnext_sub.1 h1, hnext_sub.2 h2, h3⟩
    rw [← hpart1, Finset.mem_union] at heST
    rcases heST with hE1 | hA1
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hE1, h1, h2⟩)
    · have he_s1 : e ∈ s₁ := List.mem_toFinset.1 (hs1f.symm ▸ (Finset.mem_inter.1 hA1).1)
      rw [← happ, List.mem_append] at he_s1
      rcases he_s1 with hsp1 | hsp2
      · have heH2 : e ∈ H₂ := List.mem_toFinset.2 (List.mem_filter.2
          ⟨hsp1, decide_eq_true (Finset.mem_product.2 ⟨hnext_sub.1 h1, hnext_sub.2 h2⟩)⟩)
        exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_union_right _ heH2, h1, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨List.mem_toFinset.2 hsp2, he⟩)
  have hH2_le_H : (H₂.card : ℝ) ≤ (H.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.subset_union_right
  have hH2_le : (H₂.card : ℝ) ≤ 4 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by
    have h1p2 : (1 + ε) ^ 2 ≤ 4 := by
      calc (1 + ε) ^ 2 = (1 + ε) * (1 + ε) := sq _
        _ ≤ 2 * 2 := mul_le_mul (by linarith) (by linarith) h1p.le (by norm_num)
        _ = 4 := by norm_num
    have hxi_nn : 0 ≤ threshold n ε :=
      threshold_nonneg (hSne.card_pos.trans_le (Finset.card_le_univ S))
    calc (H₂.card : ℝ)
        ≤ (1 + ε) ^ 2 * ((n : ℝ) * threshold n ε / (1 - ε) ^ 2) := hH2_le_H.trans hHcard
      _ ≤ 4 * ((n : ℝ) * threshold n ε / (1 - ε) ^ 2) :=
          mul_le_mul_of_nonneg_right h1p2 (by positivity)
      _ = 4 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by ring
  have hstep_sum : (tr.E'.card : ℝ) + (E_A.card : ℝ) + (H₂.card : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * (6 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) := by
    have hadd6 : 2 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 +
        4 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 =
        6 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by ring
    push_cast; linarith
  have hE'new_card : (((E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2).card : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * (6 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) := by
    have hE'1_card : E'_1.card = tr.E'.card + (E_A ∩ (tr.E_rem ∩ edgesBetween G S T)).card :=
      Finset.card_union_of_disjoint
        (Finset.disjoint_of_subset_right (Finset.inter_subset_left.trans hEA_sub) hdisj)
    have hle_nat : ((E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2).card ≤
        tr.E'.card + E_A.card + H₂.card := by
      have h1 := Finset.card_filter_le (E'_1 ∪ H₂) (fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2)
      have h2 := Finset.card_union_le E'_1 H₂
      have h3 : (E_A ∩ (tr.E_rem ∩ edgesBetween G S T)).card ≤ E_A.card :=
        Finset.card_le_card Finset.inter_subset_left
      omega
    exact (Nat.cast_le.2 hle_nat).trans (by rw [Nat.cast_add, Nat.cast_add]; exact hstep_sum)
  have hpeak_new : ((max tr.peakEdges (tr.E'.card + E_A.card + H₂.card) : ℕ) : ℝ) ≤
      2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
    rw [Nat.cast_max]
    exact max_le hpeak0 (by rw [Nat.cast_add, Nat.cast_add]; exact hstep_sum.trans hk1_mem)
  refine ⟨by simp [SinglePassTrace.extend, hstep],
    by simp [SinglePassTrace.extend, hstep, h0S],
    by simp [SinglePassTrace.extend, hstep, h0T],
    ?_, ?_, ?_, ?_,
    by simp [SinglePassTrace.extend, hstep, hE'new_sub],
    hsp2_sub.trans hErem1_sub,
    by simp [SinglePassTrace.extend, hdisj_new],
    by simp [SinglePassTrace.extend, hstep, hpart_new],
    hbest0.trans hbest_ge_old, hbest_le_dens,
    (fun h ↦ by simp [SinglePassTrace.extend, hstep] at h),
    ?_, ?_,
    (fun _ ↦ hE'new_card),
    hpeak_new⟩
  · intro t ht
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | rfl
    · simp only [SinglePassTrace.extend, hstep, show t + 1 ≠ k + 1 by omega,
        show t ≠ k + 1 by omega, ite_false]; exact hsub t htk
    · simp only [SinglePassTrace.extend, hstep, ite_true, show t ≠ t + 1 by omega, ite_false]
      exact hnext_sub
  · intro t ht hht
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | rfl
    · simp only [SinglePassTrace.extend, hstep, show t + 1 ≠ k + 1 by omega,
        show t ≠ k + 1 by omega, ite_false] at hht ⊢; exact hhm t htk hht
    · simp only [SinglePassTrace.extend, hstep, show t ≠ t + 1 by omega, ite_false, hnf_k] at hht
      cases hht
  · intro t ht hht
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | rfl
    · simp only [SinglePassTrace.extend, hstep, show t + 1 ≠ k + 1 by omega,
        show t ≠ k + 1 by omega, ite_false] at hht ⊢; exact hheq t htk hht
    · simp [SinglePassTrace.extend, hstep] at hht
  · intro t ht hnf hSt hTt
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | rfl
    · simp only [SinglePassTrace.extend, hstep, show t + 1 ≠ k + 1 by omega,
        show t ≠ k + 1 by omega, ite_false] at hnf hSt hTt ⊢
      exact hshrink t htk hnf hSt hTt
    · simp only [SinglePassTrace.extend, hstep, ite_true, show t ≠ t + 1 by omega, ite_false]
      exact vsetsUpdate_prod_card_lt (digraphOfEdges H) hε0 hSne hTne
  · intro t ht hnf
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | rfl
    · simp only [SinglePassTrace.extend, hstep, show t + 1 ≠ k + 1 by omega,
        show t ≠ k + 1 by omega, ite_false] at hnf ⊢
      exact (hbest_t t htk hnf).trans hbest_ge_old
    · simp only [SinglePassTrace.extend, hstep, show t ≠ t + 1 by omega, ite_false]
      exact hbest_ge_dens
  · intro t ht
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | rfl
    · simp only [SinglePassTrace.extend, hstep, show t + 1 ≠ k + 1 by omega,
        show t ≠ k + 1 by omega, ite_false]; exact hdeg t htk
    · simp only [SinglePassTrace.extend, hstep, ite_true, show t ≠ t + 1 by omega, ite_false]
      by_cases hge : (S.card : ℝ) ≥ c * (T.card : ℝ)
      · left
        have hupd := vsetsUpdate_of_ge (digraphOfEdges H) (ε := ε) hge
        refine ⟨by dsimp only [next]; rw [hupd], fun u huS huNot ↦ ?_⟩
        rw [show next.1 = S \ peelSetS (digraphOfEdges H) ε S T by
          dsimp only [next]; rw [hupd]] at huNot
        have hpeel : u ∈ peelSetS (digraphOfEdges H) ε S T := by
          by_contra h; exact huNot (Finset.mem_sdiff.2 ⟨huS, h⟩)
        have hdeg_u := hHS u hpeel
        have hsq : Real.sqrt c * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤ (S.card : ℝ) := by
          rw [← Real.sqrt_mul hc.le, Real.sqrt_le_left hSpos.le]
          calc c * ((S.card : ℝ) * (T.card : ℝ)) = (S.card : ℝ) * (c * (T.card : ℝ)) := by ring
            _ ≤ (S.card : ℝ) * (S.card : ℝ) := mul_le_mul_of_nonneg_left hge hSpos.le
            _ = (S.card : ℝ) ^ 2 := (sq _).symm
        calc Real.sqrt c * (outDegIn G u T : ℝ)
            ≤ Real.sqrt c * (((1 + ε) ^ 4 / (1 - ε) ^ 2) *
                (((edgesBetween G S T).card : ℝ) / (S.card : ℝ))) :=
              mul_le_mul_of_nonneg_left hdeg_u (Real.sqrt_nonneg c)
          _ = ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((edgesBetween G S T).card : ℝ) *
                (Real.sqrt c / (S.card : ℝ)) := by ring
          _ ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((edgesBetween G S T).card : ℝ) *
                (1 / Real.sqrt ((S.card : ℝ) * (T.card : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [div_le_div_iff₀ hSpos hsqrt_pos, one_mul]; exact hsq
          _ = ((1 + ε) ^ 4 / (1 - ε) ^ 2) * density G S T := by rw [density_eq_div]; ring
      · right
        have hlt : (S.card : ℝ) < c * (T.card : ℝ) := lt_of_not_ge hge
        have hupd := vsetsUpdate_of_lt (digraphOfEdges H) (ε := ε) hlt
        refine ⟨by dsimp only [next]; rw [hupd], fun v hvT hvNot ↦ ?_⟩
        rw [show next.2 = T \ peelSetT (digraphOfEdges H) ε S T by
          dsimp only [next]; rw [hupd]] at hvNot
        have hpeel : v ∈ peelSetT (digraphOfEdges H) ε S T := by
          by_contra h; exact hvNot (Finset.mem_sdiff.2 ⟨hvT, h⟩)
        have hdeg_v := hHT v hpeel
        have hsq : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤ Real.sqrt c * (T.card : ℝ) := by
          calc Real.sqrt ((S.card : ℝ) * (T.card : ℝ))
              ≤ Real.sqrt (c * (T.card : ℝ) * (T.card : ℝ)) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hlt.le hTpos.le)
            _ = Real.sqrt c * (T.card : ℝ) := by
                rw [mul_assoc, Real.sqrt_mul hc.le, Real.sqrt_mul_self hTpos.le]
        calc (1 / Real.sqrt c) * (inDegIn G S v : ℝ)
            ≤ (1 / Real.sqrt c) * (((1 + ε) ^ 4 / (1 - ε) ^ 2) *
                (((edgesBetween G S T).card : ℝ) / (T.card : ℝ))) :=
              mul_le_mul_of_nonneg_left hdeg_v (by positivity)
          _ = ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((edgesBetween G S T).card : ℝ) *
                (1 / (Real.sqrt c * (T.card : ℝ))) := by ring
          _ ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((edgesBetween G S T).card : ℝ) *
                (1 / Real.sqrt ((S.card : ℝ) * (T.card : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact one_div_le_one_div_of_le hsqrt_pos hsq
          _ = ((1 + ε) ^ 4 / (1 - ε) ^ 2) * density G S T := by rw [density_eq_div]; ring


/-- Deterministic extraction: any good trace at `K = maxPeelSteps n ε` yields the full memory,
1-pass estimate, and `2 ((1 + ε)⁵ / (1 - ε)³) √δ` approximation guarantees. -/
theorem goodSinglePassTrace_implies_bounds (G : Digraph V) [DecidableRel G.Adj]
    {c ε δ : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 1 ≤ δ)
    {tr : SinglePassTrace V}
    (htr : GoodSinglePassTrace G c ε (maxPeelSteps (Fintype.card V) ε) tr) :
    let n := Fintype.card V
    let st := tr.toState
    (st.peakEdges : ℝ) ≤ 2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) ∧
    0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
    ∀ {St Tt : Finset V}, St.Nonempty → Tt.Nonempty →
      c / δ ≤ (St.card : ℝ) / (Tt.card : ℝ) → (St.card : ℝ) / (Tt.card : ℝ) ≤ δ * c →
      density G St Tt ≤ 2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt δ * st.bestEst := by
  intro n st
  set K := maxPeelSteps n ε
  rcases htr with ⟨hstep, h0S, h0T, hsub, hhm, hheq, hshrink, _, _, _, _,
    hbest0, hbest_le, hhalt_end, hbest_t, hdeg, _, hpeak⟩
  have h1ε : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hγ_nn : 0 ≤ (1 + ε) ^ 5 / (1 - ε) ^ 3 := by positivity
  have hγ_ge1 : 1 ≤ (1 + ε) ^ 5 / (1 - ε) ^ 3 := by
    rw [one_le_div (pow_pos h1ε 3)]
    have h1 : (1 - ε) ^ 3 ≤ 1 := pow_le_one₀ h1ε.le (by linarith)
    have h2 : 1 ≤ (1 + ε) ^ 5 := one_le_pow₀ (by linarith)
    linarith
  have hend : maxDensityWithin G (tr.histS K) (tr.histT K) ≤
      ((1 + ε) ^ 5 / (1 - ε) ^ 3) * tr.bestEst := by
    by_cases hh : tr.haltedAt K = true
    · exact (hhalt_end hh).trans (le_mul_of_one_le_left hbest0 hγ_ge1)
    · have hnfK : tr.haltedAt K = false := Bool.eq_false_iff.2 hh
      have hall_nf : ∀ t ≤ K, tr.haltedAt t = false := by
        intro t ht
        by_contra hne
        have htrue : tr.haltedAt t = true := Bool.eq_true_of_not_eq_false hne
        have hreach : ∀ d, t + d ≤ K → tr.haltedAt (t + d) = true := by
          intro d
          induction d with
          | zero => intro _; simpa using htrue
          | succ d ih =>
            intro hd
            exact hhm (t + d) (by omega) (ih (by omega))
        have hKtrue := hreach (K - t) (by omega)
        rw [Nat.add_sub_cancel' ht] at hKtrue
        exact Bool.false_ne_true (hnfK.symm.trans hKtrue)
      have hemp := empty_of_peel_shrink tr.histS tr.histT hε0 h0S h0T
        (fun t ht ↦ (hsub t ht).1) (fun t ht ↦ (hsub t ht).2)
        (fun t ht ↦ hshrink t ht (hall_nf (t + 1) (Nat.succ_le_of_lt ht)))
      have hmax0 : maxDensityWithin G (tr.histS K) (tr.histT K) = 0 := by
        have hs := bestSubgraphWithin_spec G (tr.histS K) (tr.histT K)
        rcases hemp with hS0 | hT0
        · have h1 : (bestSubgraphWithin G (tr.histS K) (tr.histT K)).1 = ∅ :=
            Finset.subset_empty.1 (hS0 ▸ hs.1)
          rw [← hs.2.2, h1, density_empty_left]
        · have h1 : (bestSubgraphWithin G (tr.histS K) (tr.histT K)).2 = ∅ :=
            Finset.subset_empty.1 (hT0 ▸ hs.2.1)
          rw [← hs.2.2, h1, density_empty_right]
      rw [hmax0]; positivity
  refine ⟨hpeak, hbest0, hbest_le, ?_⟩
  intro St Tt hSt hTt hlo hhi
  refine peeling_trace_approx G hc hδ hγ_nn hbest0 K tr.histS tr.histT h0S h0T
    (fun t ht ↦ (hsub t ht).1) (fun t ht ↦ (hsub t ht).2) ?_ hend hSt hTt hlo hhi
  intro t ht
  by_cases hht : tr.haltedAt (t + 1) = true
  · left
    refine ⟨(hheq t ht hht).2, fun u hu hnot ↦ ?_⟩
    rw [(hheq t ht hht).1] at hnot
    exact (hnot hu).elim
  · have hnf : tr.haltedAt (t + 1) = false := Bool.eq_false_iff.2 hht
    have hdens_le : density G (tr.histS t) (tr.histT t) ≤ ((1 + ε) / (1 - ε)) * tr.bestEst := by
      have h1 := hbest_t t ht hnf
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 + ε) / (1 - ε) by positivity)
      have hc : (1 + ε) / (1 - ε) * (((1 - ε) / (1 + ε)) * density G (tr.histS t) (tr.histT t)) =
          density G (tr.histS t) (tr.histT t) := by field_simp [h1ε.ne', h1p.ne']
      linarith
    have hprod_eq : ((1 + ε) ^ 4 / (1 - ε) ^ 2) * (((1 + ε) / (1 - ε)) * tr.bestEst) =
        ((1 + ε) ^ 5 / (1 - ε) ^ 3) * tr.bestEst := by field_simp [h1ε.ne']
    rcases hdeg t ht with ⟨hTeq, hu⟩ | ⟨hSeq, hv⟩
    · left
      refine ⟨hTeq, fun u huS huNot ↦ ?_⟩
      calc Real.sqrt c * (outDegIn G u (tr.histT t) : ℝ)
          ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) * density G (tr.histS t) (tr.histT t) := hu u huS huNot
        _ ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) * (((1 + ε) / (1 - ε)) * tr.bestEst) :=
            mul_le_mul_of_nonneg_left hdens_le (by positivity)
        _ = ((1 + ε) ^ 5 / (1 - ε) ^ 3) * tr.bestEst := hprod_eq
    · right
      refine ⟨hSeq, fun v hvT hvNot ↦ ?_⟩
      calc (1 / Real.sqrt c) * (inDegIn G (tr.histS t) v : ℝ)
          ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) * density G (tr.histS t) (tr.histT t) := hv v hvT hvNot
        _ ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) * (((1 + ε) / (1 - ε)) * tr.bestEst) :=
            mul_le_mul_of_nonneg_left hdens_le (by positivity)
        _ = ((1 + ε) ^ 5 / (1 - ε) ^ 3) * tr.bestEst := hprod_eq

/-- Failure-probability bound for `K = maxPeelSteps n ε` steps: `0` for `n ≤ 30`, and
`≤ 9 log_{1+ε} n / n^6 ≤ log_{1+ε} n / n^4` for `n ≥ 31`. -/
theorem singlePass_fail_le_div_pow6 {n : ℕ} {ε : ℝ} (hn2 : 2 ≤ n) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    (maxPeelSteps n ε : ℝ) * (if n ≤ 30 then 0 else 3 / (n : ℝ) ^ 6) ≤
      if n ≤ 30 then 0 else 9 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6 := by
  by_cases hn30 : n ≤ 30
  · simp [hn30]
  · rw [ite_eq_right hn30, ite_eq_right hn30]
    have hK := maxPeelSteps_le_three_logb hn2 hε0 hε1.le
    calc (maxPeelSteps n ε : ℝ) * (3 / (n : ℝ) ^ 6)
        ≤ (3 * Real.logb (1 + ε) (n : ℝ)) * (3 / (n : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 9 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6 := by ring

end SinglePassCore

end Papers.arxiv_2311_10924

end
