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
public import CslibFrontier.Probability.PMF.Coin
public import Papers.arxiv_2311_10924.Defs
public import Papers.arxiv_2311_10924.DigraphConcentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Pass Semi-Streaming Algorithm (Section 4.1)

Formalizes Algorithm 2 (`alg:first`, `main.tex:327-348`), Lemma 4.2 (`firstmem`,
`main.tex:383-390`), and Theorem 4.3 (`theorem:approx`, `main.tex:391-428`) of `arXiv:2311.10924`.

## Main definitions

* `Papers.arxiv_2311_10924.MultiPassState`, `multiPassProb`, `multiPassInit`,
  `multiPassStepPMF`, `multiPassRunPMF`, `algFirstPMF`: Algorithm 2 (`alg:first`).

## Main results

* `Papers.arxiv_2311_10924.empty_of_peel_shrink`: general `maxPeelSteps n ε` termination lemma
  for shrinking peeling traces.
* `Papers.arxiv_2311_10924.lemma_firstmem`, `lemma_firstmem_uniform`:
  Lemma 4.2 (`firstmem`, `main.tex:383-390`).
* `Papers.arxiv_2311_10924.theorem_approx_cubed`, `theorem_approx`:
  Theorem 4.3 (`theorem:approx`, `main.tex:391-428`).
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal unitInterval

section AlgFirst

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sampling probability `min(n ξ / ((1 - ε) m), 1)` on line 3 of Algorithm 2 (`alg:first`,
`main.tex:336`), clamped to `[0, 1]` (`1` when `m = 0`). -/
noncomputable def multiPassProb (n : ℕ) (ε : ℝ) (m : ℕ) : I :=
  if h : 1 ≤ n ∧ 0 < ε ∧ ε < 1 ∧ 0 < m then
    ⟨min ((n : ℝ) * threshold n ε / ((1 - ε) * (m : ℝ))) 1, by
      refine le_min ?_ zero_le_one
      have hxi : 0 ≤ threshold n ε := threshold_nonneg h.1
      have h1ε : 0 < 1 - ε := by linarith [h.2.2.1]
      have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 h.2.2.2
      positivity, min_le_right _ _⟩
  else 1

/-- State maintained by Algorithm 2 (`alg:first`, `main.tex:327-348`): current vertex sets `(S, T)`,
best pair `(bestS, bestT)`, total number of sampled edges stored across passes (`totalEdges`), and
peak single-pass sample size (`peakPassEdges`). -/
@[ext]
structure MultiPassState (V : Type*) where
  /-- Current source vertex subset `S`. -/
  S : Finset V
  /-- Current target vertex subset `T`. -/
  T : Finset V
  /-- Best source subset `S*` found so far. -/
  bestS : Finset V
  /-- Best target subset `T*` found so far. -/
  bestT : Finset V
  /-- Cumulative number of edges sampled across all passes so far. -/
  totalEdges : ℕ
  /-- Peak number of edges sampled in any single pass so far. -/
  peakPassEdges : ℕ

/-- Initial state of Algorithm 2: `S = T = S* = T* = V` and `0` sampled edges. -/
def multiPassInit : MultiPassState V where
  S := Finset.univ
  T := Finset.univ
  bestS := Finset.univ
  bestT := Finset.univ
  totalEdges := 0
  peakPassEdges := 0

/-- One iteration (pass) of the `while` loop of Algorithm 2 (`alg:first`, `main.tex:334-344`). -/
noncomputable def multiPassStepPMF (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ)
    (st : MultiPassState V) : PMF (MultiPassState V) :=
  if st.S = ∅ ∨ st.T = ∅ then
    PMF.pure st
  else
    let E := edgesBetween G st.S st.T
    let p := multiPassProb (Fintype.card V) ε E.card
    (bernoulliSubsetPMF E p).map fun H ↦
      let next := vsetsUpdate (digraphOfEdges H) c ε st.S st.T
      let best := if density G next.1 next.2 > density G st.bestS st.bestT
                  then next else (st.bestS, st.bestT)
      { S := next.1
        T := next.2
        bestS := best.1
        bestT := best.2
        totalEdges := st.totalEdges + H.card
        peakPassEdges := max st.peakPassEdges H.card }

/-- `k` iterations of Algorithm 2 starting from `multiPassInit`. -/
noncomputable def multiPassRunPMF (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) :
    ℕ → PMF (MultiPassState V)
  | 0 => PMF.pure multiPassInit
  | k + 1 => (multiPassRunPMF G c ε k).bind (multiPassStepPMF G c ε)

/-- **Algorithm 2 (`alg:first`, `main.tex:327-348`)**: runs `maxPeelSteps n ε` passes of
`multiPassStepPMF` (which is sufficient for the `while` loop to terminate by Lemma 3.1). -/
noncomputable def algFirstPMF (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) :
    PMF (MultiPassState V) :=
  multiPassRunPMF G c ε (maxPeelSteps (Fintype.card V) ε)

/-- Trace-enriched state used internally to track the peeling history across passes. -/
private structure MultiPassTrace (V : Type*) where
  step : ℕ
  histS : ℕ → Finset V
  histT : ℕ → Finset V
  bestS : Finset V
  bestT : Finset V
  totalEdges : ℕ
  peakPassEdges : ℕ

private def MultiPassTrace.toState (tr : MultiPassTrace V) : MultiPassState V where
  S := tr.histS tr.step
  T := tr.histT tr.step
  bestS := tr.bestS
  bestT := tr.bestT
  totalEdges := tr.totalEdges
  peakPassEdges := tr.peakPassEdges

private def multiPassTraceInit : MultiPassTrace V where
  step := 0
  histS := fun _ ↦ Finset.univ
  histT := fun _ ↦ Finset.univ
  bestS := Finset.univ
  bestT := Finset.univ
  totalEdges := 0
  peakPassEdges := 0

private noncomputable def multiPassTraceStepPMF (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ)
    (tr : MultiPassTrace V) : PMF (MultiPassTrace V) :=
  let S := tr.histS tr.step
  let T := tr.histT tr.step
  if S = ∅ ∨ T = ∅ then
    PMF.pure
      { tr with
        step := tr.step + 1
        histS := fun i ↦ if i = tr.step + 1 then S else tr.histS i
        histT := fun i ↦ if i = tr.step + 1 then T else tr.histT i }
  else
    let E := edgesBetween G S T
    let p := multiPassProb (Fintype.card V) ε E.card
    (bernoulliSubsetPMF E p).map fun H ↦
      let next := vsetsUpdate (digraphOfEdges H) c ε S T
      let best := if density G next.1 next.2 > density G tr.bestS tr.bestT
                  then next else (tr.bestS, tr.bestT)
      { step := tr.step + 1
        histS := fun i ↦ if i = tr.step + 1 then next.1 else tr.histS i
        histT := fun i ↦ if i = tr.step + 1 then next.2 else tr.histT i
        bestS := best.1
        bestT := best.2
        totalEdges := tr.totalEdges + H.card
        peakPassEdges := max tr.peakPassEdges H.card }

private noncomputable def multiPassTraceRunPMF (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) :
    ℕ → PMF (MultiPassTrace V)
  | 0 => PMF.pure multiPassTraceInit
  | k + 1 => (multiPassTraceRunPMF G c ε k).bind (multiPassTraceStepPMF G c ε)

/-- Projecting the trace-enriched execution recovers `multiPassRunPMF` identically. -/
private theorem multiPassTraceRunPMF_map_toState (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ)
    (k : ℕ) : (multiPassTraceRunPMF G c ε k).map MultiPassTrace.toState =
      multiPassRunPMF G c ε k := by
  induction k with
  | zero =>
    simp only [multiPassTraceRunPMF, multiPassRunPMF, PMF.map, PMF.pure_bind, Function.comp_def]
    rfl
  | succ k ih =>
    rw [multiPassTraceRunPMF, multiPassRunPMF, PMF.map_bind, ← ih, PMF.bind_map]
    congr 1
    funext tr
    simp only [Function.comp_apply]
    unfold multiPassTraceStepPMF multiPassStepPMF MultiPassTrace.toState
    dsimp only
    by_cases h : tr.histS tr.step = ∅ ∨ tr.histT tr.step = ∅
    · rw [ite_eq_left h, ite_eq_left h]
      simp only [PMF.map, PMF.pure_bind, Function.comp_def, ite_true]
    · rw [ite_eq_right h, ite_eq_right h, PMF.map_comp]
      congr 1
      funext H
      simp [Function.comp_apply]

omit [DecidableEq V] in
/-- Single-pass memory tail bound: in every pass of Algorithm 2, the number of sampled edges `|H|`
exceeds `(1 + ε) · n ξ / (1 - ε)` with probability at most `1 / n^20` (and `0` if `n ≤ 30`). -/
private theorem multiPass_single_mem_fail_le (G : Digraph V) [DecidableRel G.Adj]
    (S T : Finset V) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V) :
    let n := Fintype.card V
    let E := edgesBetween G S T
    let p := multiPassProb n ε E.card
    ((bernoulliSubsetPMF E p).toOuterMeasure
      {H | (1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)) < (H.card : ℝ)}).toReal ≤
      if n ≤ 30 then 0 else 1 / (n : ℝ) ^ 20 := by
  classical
  intro n E p
  have hn1 : 1 ≤ n := by omega
  have h1ε : 0 < 1 - ε := by linarith
  have hxi_nn : 0 ≤ threshold n ε := threshold_nonneg hn1
  have hE_le_sq : (E.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (Finset.card_le_card (edgesBetween_subset_edgeFinset G S T)).trans
      (card_edgeFinset_le_sq G)
  by_cases hn30 : n ≤ 30
  · rw [ite_eq_left hn30]
    have hE_le : (E.card : ℝ) ≤ (n : ℝ) * threshold n ε / (1 - ε) :=
      hE_le_sq.trans (sq_le_mul_threshold_div_of_le_thirty hn2 hn30 hε0 hε1)
    have h0 : (bernoulliSubsetPMF E p).toOuterMeasure
        {H | (1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)) < (H.card : ℝ)} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro H hH hgt
      have hHE : (H.card : ℝ) ≤ (E.card : ℝ) :=
        Nat.cast_le.2 (Finset.card_le_card (subset_of_mem_support_bernoulliSubsetPMF hH))
      have hgt' : (1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)) < (H.card : ℝ) := hgt
      have hnn : 0 ≤ (n : ℝ) * threshold n ε / (1 - ε) := by positivity
      nlinarith
    rw [h0, ENNReal.toReal_zero]
  · rw [ite_eq_right hn30]
    by_cases hE0 : E.card = 0
    · have h0 : (bernoulliSubsetPMF E p).toOuterMeasure
          {H | (1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)) < (H.card : ℝ)} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro H hH hgt
        have hH0 : H.card = 0 := by
          have := Finset.card_le_card (subset_of_mem_support_bernoulliSubsetPMF hH)
          omega
        have hgt' : (1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)) < (H.card : ℝ) := hgt
        rw [hH0, Nat.cast_zero] at hgt'
        have : 0 ≤ (1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)) := by positivity
        linarith
      rw [h0, ENNReal.toReal_zero]
      positivity
    · have hEpos : 0 < E.card := Nat.pos_of_ne_zero hE0
      have hEposR : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.2 hEpos
      have hp_le : (p : ℝ) ≤ (n : ℝ) * threshold n ε / ((1 - ε) * (E.card : ℝ)) := by
        unfold p multiPassProb
        rw [dite_eq_left ⟨hn1, hε0, hε1, hEpos⟩]
        exact min_le_left _ _
      have hpm : (p : ℝ) * (E.card : ℝ) ≤ (n : ℝ) * threshold n ε / (1 - ε) := by
        calc (p : ℝ) * (E.card : ℝ)
            ≤ ((n : ℝ) * threshold n ε / ((1 - ε) * (E.card : ℝ))) * (E.card : ℝ) :=
              mul_le_mul_of_nonneg_right hp_le hEposR.le
          _ = (n : ℝ) * threshold n ε / (1 - ε) := by field_simp [h1ε.ne', hEposR.ne']
      have hm_xi : threshold n ε ≤ (n : ℝ) * threshold n ε / (1 - ε) := by
        rw [le_div_iff₀ h1ε]
        have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith
      refine (toOuterMeasure_toReal_le_of_support_subset _ fun H _ hgt ↦
        le_of_lt (show (1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)) < (H.card : ℝ) from hgt)).trans
        (negCorr_card_upper_tail E
          (fun H hH ↦ subset_of_mem_support_bernoulliSubsetPMF hH)
          (bernoulliSubsetPMF_negativelyCorrelated E p).1 hε0 hε1 hn2
          (fun e he ↦ by rw [bernoulliSubsetPMF_prob_mem E p he]) hm_xi hpm)

/-- Single-pass peeling & memory good-event failure bound for Algorithm 2:
with failure probability at most `0` (for `n ≤ 30`) or `3 / n^6` (for `n ≥ 31`), the sampled edge
set `H` satisfies both `|H| ≤ (1 + ε) · n ξ / (1 - ε)` and the `(1 + ε)^3` degree bounds on all
peeled vertices of `peelSetS` and `peelSetT`. -/
private theorem multiPass_single_step_fail_le (G : Digraph V) [DecidableRel G.Adj]
    {S T : Finset V} (hS : S.Nonempty) (hT : T.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hn2 : 2 ≤ Fintype.card V) :
    let n := Fintype.card V
    let E := edgesBetween G S T
    let p := multiPassProb n ε E.card
    ((bernoulliSubsetPMF E p).toOuterMeasure {H | ¬ (
      (H.card : ℝ) ≤ (1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)) ∧
      (∀ u ∈ peelSetS (digraphOfEdges H) ε S T,
        (outDegIn G u T : ℝ) ≤ (1 + ε) ^ 3 * ((E.card : ℝ) / (S.card : ℝ))) ∧
      (∀ v ∈ peelSetT (digraphOfEdges H) ε S T,
        (inDegIn G S v : ℝ) ≤ (1 + ε) ^ 3 * ((E.card : ℝ) / (T.card : ℝ))))}).toReal ≤
      if n ≤ 30 then 0 else 3 / (n : ℝ) ^ 6 := by
  intro n E p
  have hn1 : 1 ≤ n := by omega
  have h1ε : 0 < 1 - ε := by linarith
  have hxi_nn : 0 ≤ threshold n ε := threshold_nonneg hn1
  have h13_add : 1 + ε ≤ (1 + ε) ^ 3 := by
    have hsq : 1 ≤ (1 + ε) ^ 2 := by nlinarith
    nlinarith
  have h13_sub : 1 - ε ≤ (1 + ε) ^ 3 := by linarith
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hS.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.2 hT.card_pos
  have hSne_le : (S.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (Finset.card_le_univ S)
  have hTne_le : (T.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (Finset.card_le_univ T)
  have hE_le_sq : (E.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (Finset.card_le_card (edgesBetween_subset_edgeFinset G S T)).trans
      (card_edgeFinset_le_sq G)
  have hdeg_out_E : ∀ u ∈ S, outDeg (digraphOfEdges E) u = outDegIn G u T := fun u hu ↦ by
    rw [outDeg_eq_outDegIn, outDegIn_eq_card_filter, outDegIn_eq_card_filter]
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, digraphOfEdges_adj, E,
      mem_edgesBetween, hu]
  have hdeg_in_E : ∀ v ∈ T, inDeg (digraphOfEdges E) v = inDegIn G S v := fun v hv ↦ by
    rw [inDeg_eq_inDegIn, inDegIn_eq_card_filter, inDegIn_eq_card_filter]
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, digraphOfEdges_adj, E,
      mem_edgesBetween, hv]
  have hdeg_out_H : ∀ {H : Finset (V × V)}, H ⊆ E → ∀ u : V,
      outDeg (digraphOfEdges H) u = outDegIn (digraphOfEdges H) u T := fun hHE u ↦ by
    rw [outDeg_eq_outDegIn, outDegIn_eq_card_filter, outDegIn_eq_card_filter]
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, digraphOfEdges_adj]
    exact ⟨fun h ↦ ⟨(mem_edgesBetween.1 (hHE h)).2.1, h⟩, fun h ↦ h.2⟩
  have hdeg_in_H : ∀ {H : Finset (V × V)}, H ⊆ E → ∀ v : V,
      inDeg (digraphOfEdges H) v = inDegIn (digraphOfEdges H) S v := fun hHE v ↦ by
    rw [inDeg_eq_inDegIn, inDegIn_eq_card_filter, inDegIn_eq_card_filter]
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, digraphOfEdges_adj]
    exact ⟨fun h ↦ ⟨(mem_edgesBetween.1 (hHE h)).1, h⟩, fun h ↦ h.2⟩
  have hEB_H : ∀ {H : Finset (V × V)}, H ⊆ E →
      edgesBetween (digraphOfEdges H) S T = H := fun hHE ↦ by
    rw [edgesBetween_digraphOfEdges]
    ext e
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro he
    have := mem_edgesBetween.1 (hHE he)
    exact ⟨this.1, this.2.1⟩
  have hdet : (p : ℝ) = 1 →
      ((bernoulliSubsetPMF E p).toOuterMeasure {H | ¬ (
        (H.card : ℝ) ≤ (1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)) ∧
        (∀ u ∈ peelSetS (digraphOfEdges H) ε S T,
          (outDegIn G u T : ℝ) ≤ (1 + ε) ^ 3 * ((E.card : ℝ) / (S.card : ℝ))) ∧
        (∀ v ∈ peelSetT (digraphOfEdges H) ε S T,
          (inDegIn G S v : ℝ) ≤ (1 + ε) ^ 3 * ((E.card : ℝ) / (T.card : ℝ))))}).toReal = 0 := by
    intro hp1
    have hp_eq : p = 1 := Subtype.ext hp1
    rw [hp_eq, bernoulliSubsetPMF_one_eq_pure]
    have hE_le : (E.card : ℝ) ≤ (n : ℝ) * threshold n ε / (1 - ε) := by
      rcases Nat.eq_zero_or_pos E.card with h0 | hpos
      · rw [h0, Nat.cast_zero]; positivity
      · have hp_def : (p : ℝ) = min ((n : ℝ) * threshold n ε / ((1 - ε) * (E.card : ℝ))) 1 := by
          unfold p multiPassProb
          rw [dite_eq_left ⟨hn1, hε0, hε1, hpos⟩]
        have hmin : min ((n : ℝ) * threshold n ε / ((1 - ε) * (E.card : ℝ))) 1 = 1 :=
          hp_def.symm.trans hp1
        have hge1 : 1 ≤ (n : ℝ) * threshold n ε / ((1 - ε) * (E.card : ℝ)) :=
          (min_eq_right_iff.1 hmin)
        have hEposR : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.2 hpos
        rw [le_div_iff₀ h1ε]
        have := (le_div_iff₀ (mul_pos h1ε hEposR)).1 hge1
        linarith
    have hgood : E ∉ {H | ¬ (
        (H.card : ℝ) ≤ (1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)) ∧
        (∀ u ∈ peelSetS (digraphOfEdges H) ε S T,
          (outDegIn G u T : ℝ) ≤ (1 + ε) ^ 3 * ((E.card : ℝ) / (S.card : ℝ))) ∧
        (∀ v ∈ peelSetT (digraphOfEdges H) ε S T,
          (inDegIn G S v : ℝ) ≤ (1 + ε) ^ 3 * ((E.card : ℝ) / (T.card : ℝ))))} := by
      simp only [Set.mem_ofPred_eq, not_not]
      refine ⟨by nlinarith [show 0 ≤ (n : ℝ) * threshold n ε / (1 - ε) by positivity],
        fun u hu ↦ ?_, fun v hv ↦ ?_⟩
      · have hu' := (mem_peelSetS_iff hS).1 hu
        have hdeg := hu'.2
        rw [hEB_H (Finset.Subset.refl E), ← hdeg_out_H (Finset.Subset.refl E) u,
          hdeg_out_E u hu'.1] at hdeg
        have hnn : 0 ≤ (E.card : ℝ) / (S.card : ℝ) := by positivity
        calc (outDegIn G u T : ℝ) ≤ (1 + ε) * (E.card : ℝ) / (S.card : ℝ) := hdeg
          _ = (1 + ε) * ((E.card : ℝ) / (S.card : ℝ)) := by ring
          _ ≤ (1 + ε) ^ 3 * ((E.card : ℝ) / (S.card : ℝ)) :=
              mul_le_mul_of_nonneg_right h13_add hnn
      · have hv' := (mem_peelSetT_iff hT).1 hv
        have hdeg := hv'.2
        rw [hEB_H (Finset.Subset.refl E), ← hdeg_in_H (Finset.Subset.refl E) v,
          hdeg_in_E v hv'.1] at hdeg
        have hnn : 0 ≤ (E.card : ℝ) / (T.card : ℝ) := by positivity
        calc (inDegIn G S v : ℝ) ≤ (1 + ε) * (E.card : ℝ) / (T.card : ℝ) := hdeg
          _ = (1 + ε) * ((E.card : ℝ) / (T.card : ℝ)) := by ring
          _ ≤ (1 + ε) ^ 3 * ((E.card : ℝ) / (T.card : ℝ)) :=
              mul_le_mul_of_nonneg_right h13_add hnn
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right hgood, ENNReal.toReal_zero]
  by_cases hn30 : n ≤ 30
  · rw [ite_eq_left hn30]
    have hp1 : (p : ℝ) = 1 := by
      rcases Nat.eq_zero_or_pos E.card with h0 | hpos
      · unfold p multiPassProb; rw [dite_eq_right (by omega)]; rfl
      · unfold p multiPassProb; rw [dite_eq_left ⟨hn1, hε0, hε1, hpos⟩]
        have hEposR : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.2 hpos
        have hle := hE_le_sq.trans (sq_le_mul_threshold_div_of_le_thirty hn2 hn30 hε0 hε1)
        have hge1 : 1 ≤ (n : ℝ) * threshold n ε / ((1 - ε) * (E.card : ℝ)) := by
          rw [le_div_iff₀ (mul_pos h1ε hEposR)]
          have := (le_div_iff₀ h1ε).1 hle
          linarith
        exact min_eq_right hge1
    rw [hdet hp1]
  · rw [ite_eq_right hn30]
    by_cases hp1 : (p : ℝ) = 1
    · rw [hdet hp1]; positivity
    · have hEpos : 0 < E.card := by
        by_contra h0
        apply hp1
        unfold p multiPassProb
        rw [dite_eq_right (by omega)]; rfl
      have hEposR : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.2 hEpos
      have hp_val : (p : ℝ) = (n : ℝ) * threshold n ε / ((1 - ε) * (E.card : ℝ)) := by
        have hdef : (p : ℝ) = min ((n : ℝ) * threshold n ε / ((1 - ε) * (E.card : ℝ))) 1 := by
          unfold p multiPassProb; rw [dite_eq_left ⟨hn1, hε0, hε1, hEpos⟩]
        rcases le_total ((n : ℝ) * threshold n ε / ((1 - ε) * (E.card : ℝ))) 1 with hle | hge
        · rw [hdef, min_eq_left hle]
        · exact absurd (hdef.trans (min_eq_right hge)) hp1
      have hp_pos : 0 < (p : ℝ) := by
        rw [hp_val]
        have hxi := threshold_pos hn2 hε0
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        positivity
      have hpE : (p : ℝ) * (E.card : ℝ) = (n : ℝ) * threshold n ε / (1 - ε) := by
        rw [hp_val]; field_simp [h1ε.ne', hEposR.ne']
      let B_deg : Set (Finset (V × V)) := {H | ¬ ∀ v : V,
        (threshold n ε / (p : ℝ) ≤ (inDeg (digraphOfEdges E) v : ℝ) →
          (p : ℝ) * (inDeg (digraphOfEdges E) v : ℝ) ≤
            (1 + ε) * (inDeg (digraphOfEdges H) v : ℝ)) ∧
        ((inDeg (digraphOfEdges E) v : ℝ) < threshold n ε / (p : ℝ) →
          (inDeg (digraphOfEdges H) v : ℝ) < 2 * threshold n ε) ∧
        (threshold n ε / (p : ℝ) ≤ (outDeg (digraphOfEdges E) v : ℝ) →
          (p : ℝ) * (outDeg (digraphOfEdges E) v : ℝ) ≤
            (1 + ε) * (outDeg (digraphOfEdges H) v : ℝ)) ∧
        ((outDeg (digraphOfEdges E) v : ℝ) < threshold n ε / (p : ℝ) →
          (outDeg (digraphOfEdges H) v : ℝ) < 2 * threshold n ε)}
      let B_mem : Set (Finset (V × V)) :=
        {H | (1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)) < (H.card : ℝ)}
      have hcov : ∀ H ∈ (bernoulliSubsetPMF E p).support,
          H ∉ B_deg → H ∉ B_mem →
          (H.card : ℝ) ≤ (1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)) ∧
          (∀ u ∈ peelSetS (digraphOfEdges H) ε S T,
            (outDegIn G u T : ℝ) ≤ (1 + ε) ^ 3 * ((E.card : ℝ) / (S.card : ℝ))) ∧
          (∀ v ∈ peelSetT (digraphOfEdges H) ε S T,
            (inDegIn G S v : ℝ) ≤ (1 + ε) ^ 3 * ((E.card : ℝ) / (T.card : ℝ))) := by
        intro H hH hnd hnm
        have hHE : H ⊆ E := subset_of_mem_support_bernoulliSubsetPMF hH
        simp only [B_deg, Set.mem_ofPred_eq, not_not] at hnd
        simp only [B_mem, Set.mem_ofPred_eq, not_lt] at hnm
        have hH_le_pE : (H.card : ℝ) ≤ (1 + ε) * ((p : ℝ) * (E.card : ℝ)) := by rwa [hpE]
        refine ⟨hnm, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
        · have hu' := (mem_peelSetS_iff hS).1 hu
          by_cases hbig : threshold n ε / (p : ℝ) ≤ (outDegIn G u T : ℝ)
          · have h1 := (hnd u).2.2.1 (by rwa [hdeg_out_E u hu'.1])
            rw [hdeg_out_E u hu'.1, hdeg_out_H hHE u] at h1
            have h2 := hu'.2
            rw [hEB_H hHE] at h2
            calc (outDegIn G u T : ℝ)
                ≤ (1 + ε) * (outDegIn (digraphOfEdges H) u T : ℝ) / (p : ℝ) := by
                  rw [le_div_iff₀ hp_pos, mul_comm]; exact h1
              _ ≤ (1 + ε) * ((1 + ε) * (H.card : ℝ) / (S.card : ℝ)) / (p : ℝ) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by linarith)) hp_pos.le
              _ ≤ (1 + ε) * ((1 + ε) * ((1 + ε) * ((p : ℝ) * (E.card : ℝ))) / (S.card : ℝ)) /
                    (p : ℝ) := by
                  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith))
                    hp_pos.le
                  exact div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hH_le_pE (by linarith)) hSpos.le
              _ = (1 + ε) ^ 3 * ((E.card : ℝ) / (S.card : ℝ)) := by
                  field_simp [hp_pos.ne', hSpos.ne']
          · push Not at hbig
            have hxi_div : threshold n ε / (p : ℝ) = (1 - ε) * (E.card : ℝ) / (n : ℝ) := by
              rw [hp_val]
              have hxi_ne : threshold n ε ≠ 0 := (threshold_pos hn2 hε0).ne'
              have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
              field_simp [h1ε.ne', hEposR.ne', hxi_ne, hn_ne]
            have hle1 : (1 - ε) * (E.card : ℝ) / (n : ℝ) ≤
                (1 - ε) * ((E.card : ℝ) / (S.card : ℝ)) := by
              rw [mul_div_assoc]
              exact mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hSpos hSne_le) h1ε.le
            exact (hbig.le.trans_eq hxi_div).trans
              (hle1.trans (mul_le_mul_of_nonneg_right h13_sub (by positivity)))
        · have hv' := (mem_peelSetT_iff hT).1 hv
          by_cases hbig : threshold n ε / (p : ℝ) ≤ (inDegIn G S v : ℝ)
          · have h1 := (hnd v).1 (by rwa [hdeg_in_E v hv'.1])
            rw [hdeg_in_E v hv'.1, hdeg_in_H hHE v] at h1
            have h2 := hv'.2
            rw [hEB_H hHE] at h2
            calc (inDegIn G S v : ℝ)
                ≤ (1 + ε) * (inDegIn (digraphOfEdges H) S v : ℝ) / (p : ℝ) := by
                  rw [le_div_iff₀ hp_pos, mul_comm]; exact h1
              _ ≤ (1 + ε) * ((1 + ε) * (H.card : ℝ) / (T.card : ℝ)) / (p : ℝ) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by linarith)) hp_pos.le
              _ ≤ (1 + ε) * ((1 + ε) * ((1 + ε) * ((p : ℝ) * (E.card : ℝ))) / (T.card : ℝ)) /
                    (p : ℝ) := by
                  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith))
                    hp_pos.le
                  exact div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hH_le_pE (by linarith)) hTpos.le
              _ = (1 + ε) ^ 3 * ((E.card : ℝ) / (T.card : ℝ)) := by
                  field_simp [hp_pos.ne', hTpos.ne']
          · push Not at hbig
            have hxi_div : threshold n ε / (p : ℝ) = (1 - ε) * (E.card : ℝ) / (n : ℝ) := by
              rw [hp_val]
              have hxi_ne : threshold n ε ≠ 0 := (threshold_pos hn2 hε0).ne'
              have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
              field_simp [h1ε.ne', hEposR.ne', hxi_ne, hn_ne]
            have hle1 : (1 - ε) * (E.card : ℝ) / (n : ℝ) ≤
                (1 - ε) * ((E.card : ℝ) / (T.card : ℝ)) := by
              rw [mul_div_assoc]
              exact mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hTpos hTne_le) h1ε.le
            exact (hbig.le.trans_eq hxi_div).trans
              (hle1.trans (mul_le_mul_of_nonneg_right h13_sub (by positivity)))
      have hmono : ((bernoulliSubsetPMF E p).toOuterMeasure {H | ¬ (
          (H.card : ℝ) ≤ (1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)) ∧
          (∀ u ∈ peelSetS (digraphOfEdges H) ε S T,
            (outDegIn G u T : ℝ) ≤ (1 + ε) ^ 3 * ((E.card : ℝ) / (S.card : ℝ))) ∧
          (∀ v ∈ peelSetT (digraphOfEdges H) ε S T,
            (inDegIn G S v : ℝ) ≤ (1 + ε) ^ 3 * ((E.card : ℝ) / (T.card : ℝ))))}).toReal ≤
          ((bernoulliSubsetPMF E p).toOuterMeasure (B_deg ∪ B_mem)).toReal :=
        toOuterMeasure_toReal_le_of_support_subset _ fun H hH hbad ↦ by
          by_contra hnot
          rw [Set.mem_union, not_or] at hnot
          exact hbad (hcov H hH hnot.1 hnot.2)
      have hunion := toOuterMeasure_union_toReal_le (bernoulliSubsetPMF E p) B_deg B_mem
      have hdeg_le := negCorr_digraph_degree_bounds E
        (fun H hH ↦ subset_of_mem_support_bernoulliSubsetPMF hH)
        (bernoulliSubsetPMF_negativelyCorrelated E p) hp_pos le_rfl hε0 hε1 hn2
        (fun e he ↦ by rw [bernoulliSubsetPMF_prob_mem E p he]; exact ⟨le_rfl, le_rfl⟩)
      have hmem_le := multiPass_single_mem_fail_le G S T hε0 hε1 hn2
      dsimp only at hmem_le
      rw [ite_eq_right hn30] at hmem_le
      have hpow20 : 1 / (n : ℝ) ^ 20 ≤ 1 / (n : ℝ) ^ 6 := by
        have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        exact one_div_le_one_div_of_le (pow_pos (by linarith) 6) (pow_le_pow_right₀ hnR (by omega))
      have h213 : (2 : ℝ) / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 6 = 3 / (n : ℝ) ^ 6 := by ring
      linarith

/-- Good-trace predicate for `k` passes of Algorithm 2. -/
private def GoodMultiPassTrace (G : Digraph V) [DecidableRel G.Adj] (c ε : ℝ) (k : ℕ)
    (tr : MultiPassTrace V) : Prop :=
  tr.step = k ∧
  tr.histS 0 = Finset.univ ∧
  tr.histT 0 = Finset.univ ∧
  (∀ t < k, tr.histS (t + 1) ⊆ tr.histS t ∧ tr.histT (t + 1) ⊆ tr.histT t) ∧
  (∀ t < k, (tr.histS t).Nonempty → (tr.histT t).Nonempty →
    (((tr.histS (t + 1)).card * (tr.histT (t + 1)).card : ℕ) : ℝ) <
      (((tr.histS t).card * (tr.histT t).card : ℕ) : ℝ) / (1 + ε)) ∧
  (∀ t < k,
    (tr.histT (t + 1) = tr.histT t ∧ ∀ u, u ∈ tr.histS t → u ∉ tr.histS (t + 1) →
      Real.sqrt c * (outDegIn G u (tr.histT t) : ℝ) ≤
        (1 + ε) ^ 3 * density G (tr.histS t) (tr.histT t)) ∨
    (tr.histS (t + 1) = tr.histS t ∧ ∀ v, v ∈ tr.histT t → v ∉ tr.histT (t + 1) →
      (1 / Real.sqrt c) * (inDegIn G (tr.histS t) v : ℝ) ≤
        (1 + ε) ^ 3 * density G (tr.histS t) (tr.histT t))) ∧
  (∀ t ≤ k, density G (tr.histS t) (tr.histT t) ≤ density G tr.bestS tr.bestT) ∧
  (tr.totalEdges : ℝ) ≤ (k : ℝ) * ((1 + ε) * ((Fintype.card V : ℝ) *
    threshold (Fintype.card V) ε / (1 - ε)))

/-- Inductive failure bound on `GoodMultiPassTrace` across `k` passes. -/
private theorem multiPassTrace_fail_le (G : Digraph V) [DecidableRel G.Adj] {c ε : ℝ}
    (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V) (k : ℕ) :
    ((multiPassTraceRunPMF G c ε k).toOuterMeasure
      {tr | ¬ GoodMultiPassTrace G c ε k tr}).toReal ≤
      (k : ℝ) * (if Fintype.card V ≤ 30 then 0 else 3 / (Fintype.card V : ℝ) ^ 6) := by
  set n := Fintype.card V
  set perPass : ℝ := if n ≤ 30 then 0 else 3 / (n : ℝ) ^ 6
  have hper_nn : 0 ≤ perPass := by
    dsimp only [perPass]; split_ifs <;> positivity
  induction k with
  | zero =>
    have hgood : GoodMultiPassTrace G c ε 0 multiPassTraceInit := by
      refine ⟨rfl, rfl, rfl, fun t ht ↦ by omega, fun t ht ↦ by omega,
        fun t ht ↦ by omega, fun t ht ↦ ?_, by simp [multiPassTraceInit]⟩
      obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
      exact le_rfl
    rw [multiPassTraceRunPMF, PMF.toOuterMeasure_pure_apply,
      ite_eq_right (show multiPassTraceInit ∉ {tr | ¬ GoodMultiPassTrace G c ε 0 tr} by
        simp [hgood]), ENNReal.toReal_zero, Nat.cast_zero, zero_mul]
  | succ k ih =>
    rw [multiPassTraceRunPMF]
    have hbind := toOuterMeasure_bind_failure_toReal_le (multiPassTraceRunPMF G c ε k)
      (multiPassTraceStepPMF G c ε) {tr | GoodMultiPassTrace G c ε k tr}
      {tr | ¬ GoodMultiPassTrace G c ε (k + 1) tr} hper_nn ?_
    · have hcompl : {tr : MultiPassTrace V | GoodMultiPassTrace G c ε k tr}ᶜ =
          {tr | ¬ GoodMultiPassTrace G c ε k tr} := rfl
      rw [hcompl] at hbind
      calc ((multiPassTraceRunPMF G c ε k |>.bind (multiPassTraceStepPMF G c ε)).toOuterMeasure
              {tr | ¬ GoodMultiPassTrace G c ε (k + 1) tr}).toReal
          ≤ ((multiPassTraceRunPMF G c ε k).toOuterMeasure
              {tr | ¬ GoodMultiPassTrace G c ε k tr}).toReal + perPass := hbind
        _ ≤ (k : ℝ) * perPass + perPass := add_le_add_left ih perPass
        _ = ((k + 1 : ℕ) : ℝ) * perPass := by push_cast; ring
    · intro tr _ htr
      rcases htr with ⟨hstep, h0S, h0T, hsub, hshrink, hdeg, hbest, hmem⟩
      unfold multiPassTraceStepPMF
      set S := tr.histS tr.step
      set T := tr.histT tr.step
      have hSk : S = tr.histS k := by simp only [S, hstep]
      have hTk : T = tr.histT k := by simp only [T, hstep]
      by_cases hemp : S = ∅ ∨ T = ∅
      · rw [ite_eq_left hemp]
        have hgood' : GoodMultiPassTrace G c ε (k + 1)
            { tr with
              step := tr.step + 1
              histS := fun i ↦ if i = tr.step + 1 then S else tr.histS i
              histT := fun i ↦ if i = tr.step + 1 then T else tr.histT i } := by
          refine ⟨by dsimp only; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [hstep, Nat.zero_ne_add_one, ite_false]; exact h0S
          · simp only [hstep, Nat.zero_ne_add_one, ite_false]; exact h0T
          · intro t ht
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | htk_eq
            · simp only [hstep, show t + 1 ≠ k + 1 by omega, show t ≠ k + 1 by omega, ite_false]
              exact hsub t htk
            · rw [htk_eq]
              simp only [hstep, ite_true, show k ≠ k + 1 by omega, ite_false, hSk, hTk]
              exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
          · intro t ht hSt hTt
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | htk_eq
            · simp only [hstep, show t + 1 ≠ k + 1 by omega, show t ≠ k + 1 by omega, ite_false]
                at hSt hTt ⊢
              exact hshrink t htk hSt hTt
            · rw [htk_eq] at hSt hTt
              simp only [hstep, show k ≠ k + 1 by omega, ite_false] at hSt hTt
              rcases hemp with hS0 | hT0
              · rw [hSk] at hS0; exact absurd hS0 hSt.ne_empty
              · rw [hTk] at hT0; exact absurd hT0 hTt.ne_empty
          · intro t ht
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | htk_eq
            · simp only [hstep, show t + 1 ≠ k + 1 by omega, show t ≠ k + 1 by omega, ite_false]
              exact hdeg t htk
            · left
              rw [htk_eq]
              simp only [hstep, ite_true, show k ≠ k + 1 by omega, ite_false, hSk, hTk]
              exact ⟨trivial, fun u hu hnot ↦ (hnot hu).elim⟩
          · intro t ht
            rcases lt_or_eq_of_le ht with htk | htk_eq
            · simp only [hstep, show t ≠ k + 1 by omega, ite_false]
              exact hbest t (Nat.lt_succ_iff.1 htk)
            · rw [htk_eq]
              simp only [hstep, ite_true, hSk, hTk]
              exact hbest k le_rfl
          · have hnn : 0 ≤ (1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)) := by
              have := threshold_nonneg (ε := ε) (by omega : 1 ≤ n)
              have : 0 < 1 - ε := by linarith
              positivity
            calc (tr.totalEdges : ℝ)
                ≤ (k : ℝ) * ((1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε))) := hmem
              _ ≤ ((k + 1 : ℕ) : ℝ) * ((1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε))) := by
                  push_cast; linarith
        rw [PMF.toOuterMeasure_pure_apply,
          ite_eq_right (by simp only [Set.mem_ofPred_eq, not_not]; exact hgood'),
          ENNReal.toReal_zero]
        exact hper_nn
      · rw [ite_eq_right hemp, PMF.toOuterMeasure_map_apply]
        rw [not_or] at hemp
        have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hemp.1
        have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 hemp.2
        have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hSne.card_pos
        have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.2 hTne.card_pos
        have hsqrt_pos : 0 < Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) :=
          Real.sqrt_pos.2 (mul_pos hSpos hTpos)
        refine (toOuterMeasure_toReal_le_of_support_subset _ fun H _ hbad ↦ ?_).trans
          (multiPass_single_step_fail_le G hSne hTne hε0 hε1 hn2)
        intro hgoodH
        apply hbad
        rcases hgoodH with ⟨hHmem, hHS, hHT⟩
        set next := vsetsUpdate (digraphOfEdges H) c ε S T
        set best := if density G next.1 next.2 > density G tr.bestS tr.bestT
                    then next else (tr.bestS, tr.bestT)
        have hbest_ge_old : density G tr.bestS tr.bestT ≤ density G best.1 best.2 := by
          dsimp only [best]; split_ifs with hgt
          · exact hgt.le
          · exact le_rfl
        have hbest_ge_new : density G next.1 next.2 ≤ density G best.1 best.2 := by
          dsimp only [best]; split_ifs with hgt
          · exact le_rfl
          · exact le_of_not_gt hgt
        refine ⟨by dsimp only; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hstep, Nat.zero_ne_add_one, ite_false]; exact h0S
        · simp only [hstep, Nat.zero_ne_add_one, ite_false]; exact h0T
        · intro t ht
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | htk_eq
          · simp only [hstep, show t + 1 ≠ k + 1 by omega, show t ≠ k + 1 by omega, ite_false]
            exact hsub t htk
          · rw [htk_eq]
            simp only [hstep, ite_true, show k ≠ k + 1 by omega, ite_false, ← hSk, ← hTk]
            exact vsetsUpdate_subset (digraphOfEdges H) c ε S T
        · intro t ht hSt hTt
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | htk_eq
          · simp only [hstep, show t + 1 ≠ k + 1 by omega, show t ≠ k + 1 by omega, ite_false]
              at hSt hTt ⊢
            exact hshrink t htk hSt hTt
          · rw [htk_eq]
            simp only [hstep, ite_true, show k ≠ k + 1 by omega, ite_false, ← hSk, ← hTk]
            exact vsetsUpdate_prod_card_lt (digraphOfEdges H) hε0 hSne hTne
        · intro t ht
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with htk | htk_eq
          · simp only [hstep, show t + 1 ≠ k + 1 by omega, show t ≠ k + 1 by omega, ite_false]
            exact hdeg t htk
          · rw [htk_eq]
            simp only [hstep, ite_true, show k ≠ k + 1 by omega, ite_false, ← hSk, ← hTk]
            by_cases hge : (S.card : ℝ) ≥ c * (T.card : ℝ)
            · left
              have hupd := vsetsUpdate_of_ge (digraphOfEdges H) (ε := ε) hge
              refine ⟨by simp [hupd], fun u huS huNot ↦ ?_⟩
              rw [hupd] at huNot
              simp only [Finset.mem_sdiff] at huNot
              have hpeel : u ∈ peelSetS (digraphOfEdges H) ε S T := by
                simpa only [huS, true_and, not_not] using huNot
              have hdeg_u := hHS u hpeel
              have hsq : Real.sqrt c * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤ (S.card : ℝ) := by
                rw [← Real.sqrt_mul hc.le, Real.sqrt_le_left hSpos.le]
                nlinarith
              calc Real.sqrt c * (outDegIn G u T : ℝ)
                  ≤ Real.sqrt c *
                      ((1 + ε) ^ 3 * (((edgesBetween G S T).card : ℝ) / (S.card : ℝ))) :=
                    mul_le_mul_of_nonneg_left hdeg_u (Real.sqrt_nonneg c)
                _ = (1 + ε) ^ 3 * ((edgesBetween G S T).card : ℝ) *
                      (Real.sqrt c / (S.card : ℝ)) := by
                    ring
                _ ≤ (1 + ε) ^ 3 * ((edgesBetween G S T).card : ℝ) *
                      (1 / Real.sqrt ((S.card : ℝ) * (T.card : ℝ))) := by
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    rw [div_le_div_iff₀ hSpos hsqrt_pos, one_mul]
                    exact hsq
                _ = (1 + ε) ^ 3 * density G S T := by rw [density_eq_div]; ring
            · right
              have hlt : (S.card : ℝ) < c * (T.card : ℝ) := lt_of_not_ge hge
              have hupd := vsetsUpdate_of_lt (digraphOfEdges H) (ε := ε) hlt
              refine ⟨by simp [hupd], fun v hvT hvNot ↦ ?_⟩
              rw [hupd] at hvNot
              simp only [Finset.mem_sdiff] at hvNot
              have hpeel : v ∈ peelSetT (digraphOfEdges H) ε S T := by
                simpa only [hvT, true_and, not_not] using hvNot
              have hdeg_v := hHT v hpeel
              have hsq : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤ Real.sqrt c * (T.card : ℝ) := by
                calc Real.sqrt ((S.card : ℝ) * (T.card : ℝ))
                    ≤ Real.sqrt (c * (T.card : ℝ) * (T.card : ℝ)) :=
                      Real.sqrt_le_sqrt (by nlinarith)
                  _ = Real.sqrt c * (T.card : ℝ) := by
                      rw [mul_assoc, Real.sqrt_mul hc.le, Real.sqrt_mul_self hTpos.le]
              calc (1 / Real.sqrt c) * (inDegIn G S v : ℝ)
                  ≤ (1 / Real.sqrt c) * ((1 + ε) ^ 3 * (((edgesBetween G S T).card : ℝ) /
                      (T.card : ℝ))) :=
                    mul_le_mul_of_nonneg_left hdeg_v (by positivity)
                _ = (1 + ε) ^ 3 * ((edgesBetween G S T).card : ℝ) *
                      (1 / (Real.sqrt c * (T.card : ℝ))) := by ring
                _ ≤ (1 + ε) ^ 3 * ((edgesBetween G S T).card : ℝ) *
                      (1 / Real.sqrt ((S.card : ℝ) * (T.card : ℝ))) := by
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    exact one_div_le_one_div_of_le hsqrt_pos hsq
                _ = (1 + ε) ^ 3 * density G S T := by rw [density_eq_div]; ring
        · intro t ht
          rcases lt_or_eq_of_le ht with htk | htk_eq
          · simp only [hstep, show t ≠ k + 1 by omega, ite_false]
            exact (hbest t (Nat.lt_succ_iff.1 htk)).trans hbest_ge_old
          · rw [htk_eq]
            simp only [hstep, ite_true]
            exact hbest_ge_new
        · push_cast
          linarith

omit [DecidableEq V] in
/-- Any peeling trace whose nonempty steps strictly shrink `|S| · |T|` by `> 1 + ε` has at least
one empty set after `maxPeelSteps n ε` steps. -/
theorem empty_of_peel_shrink (S T : ℕ → Finset V) {ε : ℝ} (hε : 0 < ε)
    (h0S : S 0 = Finset.univ) (h0T : T 0 = Finset.univ)
    (hsubS : ∀ t < maxPeelSteps (Fintype.card V) ε, S (t + 1) ⊆ S t)
    (hsubT : ∀ t < maxPeelSteps (Fintype.card V) ε, T (t + 1) ⊆ T t)
    (hshrink : ∀ t < maxPeelSteps (Fintype.card V) ε, (S t).Nonempty → (T t).Nonempty →
      (((S (t + 1)).card * (T (t + 1)).card : ℕ) : ℝ) <
        (((S t).card * (T t).card : ℕ) : ℝ) / (1 + ε)) :
    S (maxPeelSteps (Fintype.card V) ε) = ∅ ∨ T (maxPeelSteps (Fintype.card V) ε) = ∅ := by
  set n := Fintype.card V
  set M := maxPeelSteps n ε
  by_contra hnone
  rw [not_or] at hnone
  have hmonoS : ∀ t m, m ≤ M → t ≤ m → S m ⊆ S t := by
    intro t m
    induction m with
    | zero =>
      intro _ ht
      obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
      exact Finset.Subset.refl _
    | succ m ih =>
      intro hmM ht
      rcases eq_or_lt_of_le ht with rfl | hlt
      · exact Finset.Subset.refl _
      · exact (hsubS m (by omega)).trans (ih (by omega) (by omega))
  have hmonoT : ∀ t m, m ≤ M → t ≤ m → T m ⊆ T t := by
    intro t m
    induction m with
    | zero =>
      intro _ ht
      obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
      exact Finset.Subset.refl _
    | succ m ih =>
      intro hmM ht
      rcases eq_or_lt_of_le ht with rfl | hlt
      · exact Finset.Subset.refl _
      · exact (hsubT m (by omega)).trans (ih (by omega) (by omega))
  have hne : ∀ t ≤ M, (S t).Nonempty ∧ (T t).Nonempty := fun t ht ↦
    ⟨(Finset.nonempty_iff_ne_empty.2 hnone.1).mono (hmonoS t M le_rfl ht),
      (Finset.nonempty_iff_ne_empty.2 hnone.2).mono (hmonoT t M le_rfl ht)⟩
  have h1ε : (1 : ℝ) < 1 + ε := by linarith
  have hprod : ∀ t ≤ M, (((S t).card * (T t).card : ℕ) : ℝ) ≤ ((n : ℝ) ^ 2) / (1 + ε) ^ t := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [h0S, h0T, Finset.card_univ, pow_zero, div_one, Nat.cast_mul, sq]
      exact le_rfl
    | succ k ih =>
      intro hk
      have hstep := hshrink k (by omega) (hne k (by omega)).1 (hne k (by omega)).2
      have hih := ih (by omega)
      calc (((S (k + 1)).card * (T (k + 1)).card : ℕ) : ℝ)
          ≤ (((S k).card * (T k).card : ℕ) : ℝ) / (1 + ε) := hstep.le
        _ ≤ ((n : ℝ) ^ 2 / (1 + ε) ^ k) / (1 + ε) := div_le_div_of_nonneg_right hih (by linarith)
        _ = (n : ℝ) ^ 2 / (1 + ε) ^ (k + 1) := by rw [div_div, ← pow_succ]
  have hMpos : 1 ≤ M := maxPeelSteps_pos n ε
  have hstrict : (((S M).card * (T M).card : ℕ) : ℝ) < ((n : ℝ) ^ 2) / (1 + ε) ^ M := by
    have hk : M - 1 + 1 = M := by omega
    rw [← hk]
    have hstep := hshrink (M - 1) (by omega) (hne (M - 1) (by omega)).1 (hne (M - 1) (by omega)).2
    have hih := hprod (M - 1) (by omega)
    calc (((S (M - 1 + 1)).card * (T (M - 1 + 1)).card : ℕ) : ℝ)
        < (((S (M - 1)).card * (T (M - 1)).card : ℕ) : ℝ) / (1 + ε) := hstep
      _ ≤ ((n : ℝ) ^ 2 / (1 + ε) ^ (M - 1)) / (1 + ε) :=
          div_le_div_of_nonneg_right hih (by linarith)
      _ = (n : ℝ) ^ 2 / (1 + ε) ^ (M - 1 + 1) := by rw [div_div, ← pow_succ]
  have hge1 : (1 : ℝ) ≤ (((S M).card * (T M).card : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (hne M le_rfl).1.card_pos (hne M le_rfl).2.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := (hne 0 (Nat.zero_le _)).1.card_pos.trans_le (Finset.card_le_univ _)
    exact_mod_cast this
  have hlt_pow : (1 + ε) ^ M < (n : ℝ) ^ 2 := by
    have hpos : (0 : ℝ) < (1 + ε) ^ M := pow_pos (by linarith) M
    linarith [(lt_div_iff₀ hpos).1 (hge1.trans_lt hstrict)]
  have hM_gt : 2 * Real.logb (1 + ε) (n : ℝ) < (M : ℝ) := two_mul_logb_lt_maxPeelSteps n ε
  have hpow_ge : (n : ℝ) ^ 2 ≤ (1 + ε) ^ M := by
    have h1 : (n : ℝ) ^ 2 = (1 + ε) ^ (2 * Real.logb (1 + ε) (n : ℝ)) := by
      rw [mul_comm, Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + ε),
        Real.rpow_logb (by linarith) h1ε.ne' hn_pos, Real.rpow_two]
    rw [h1, ← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_left_iff h1ε).2 hM_gt.le
  linarith

/-- Memory-only inductive failure bound for `multiPassRunPMF` (giving the sharp `1 / n^20` per-pass
tail required for Lemma 4.2 `firstmem`). -/
private theorem multiPassRun_mem_fail_le (G : Digraph V) [DecidableRel G.Adj] (c : ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V) (k : ℕ) :
    let n := Fintype.card V
    ((multiPassRunPMF G c ε k).toOuterMeasure
      {st | (k : ℝ) * ((1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε))) <
        (st.totalEdges : ℝ)}).toReal ≤
      (k : ℝ) * (if n ≤ 30 then 0 else 1 / (n : ℝ) ^ 20) := by
  intro n
  set perPass : ℝ := if n ≤ 30 then 0 else 1 / (n : ℝ) ^ 20
  have hper_nn : 0 ≤ perPass := by dsimp only [perPass]; split_ifs <;> positivity
  have hstep_nn : 0 ≤ (1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)) := by
    have := threshold_nonneg (ε := ε) (by omega : 1 ≤ n)
    have : 0 < 1 - ε := by linarith
    positivity
  induction k with
  | zero =>
    rw [multiPassRunPMF, PMF.toOuterMeasure_pure_apply,
      ite_eq_right (by simp [multiPassInit]), ENNReal.toReal_zero, Nat.cast_zero, zero_mul]
  | succ k ih =>
    rw [multiPassRunPMF]
    have hbind := toOuterMeasure_bind_failure_toReal_le (multiPassRunPMF G c ε k)
      (multiPassStepPMF G c ε)
      {st | (st.totalEdges : ℝ) ≤ (k : ℝ) * ((1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)))}
      {st | ((k + 1 : ℕ) : ℝ) * ((1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε))) <
        (st.totalEdges : ℝ)} hper_nn ?_
    · have hcompl : {st : MultiPassState V |
          (st.totalEdges : ℝ) ≤ (k : ℝ) * ((1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)))}ᶜ =
          {st | (k : ℝ) * ((1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε))) <
            (st.totalEdges : ℝ)} := by
        ext st; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      rw [hcompl] at hbind
      calc ((multiPassRunPMF G c ε k |>.bind (multiPassStepPMF G c ε)).toOuterMeasure _).toReal
          ≤ ((multiPassRunPMF G c ε k).toOuterMeasure _).toReal + perPass := hbind
        _ ≤ (k : ℝ) * perPass + perPass := add_le_add_left ih perPass
        _ = ((k + 1 : ℕ) : ℝ) * perPass := by push_cast; ring
    · intro st _ hst
      unfold multiPassStepPMF
      split_ifs with hemp
      · rw [PMF.toOuterMeasure_pure_apply, ite_eq_right ?_, ENNReal.toReal_zero]
        · exact hper_nn
        · simp only [Set.mem_ofPred_eq, not_lt]
          have hst' : (st.totalEdges : ℝ) ≤
              (k : ℝ) * ((1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε))) := hst
          push_cast; linarith
      · rw [PMF.toOuterMeasure_map_apply]
        refine (toOuterMeasure_toReal_le_of_support_subset _ fun H _ hbad ↦ ?_).trans
          (multiPass_single_mem_fail_le G st.S st.T hε0 hε1 hn2)
        have hbad' : ((k + 1 : ℕ) : ℝ) * ((1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε))) <
            ((st.totalEdges + H.card : ℕ) : ℝ) := hbad
        have hst' : (st.totalEdges : ℝ) ≤
            (k : ℝ) * ((1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε))) := hst
        push_cast at hbad'
        change (1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)) < (H.card : ℝ)
        linarith

/-- **Lemma 4.2 (`firstmem`, `main.tex:383-390`)**:
For any `n`-vertex digraph `G`, `c > 0`, and `ε ∈ (0, 1)`, Algorithm 2 (`alg:first`) samples at
most `360 · ((1 + ε) / (1 - ε)) · (n (log n)^2 / ε^3)` total edges across all passes with
probability at least `1 - log_{1+ε} n / n^4`. -/
theorem lemma_firstmem [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (c : ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let n := Fintype.card V
    1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 ≤
      ((algFirstPMF G c ε).toOuterMeasure
        {st | (st.totalEdges : ℝ) ≤
          360 * ((1 + ε) / (1 - ε)) * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3)}).toReal := by
  intro n
  by_cases hn2 : 2 ≤ n
  · have hM_six := maxPeelSteps_le_six_log_div hn2 hε0 hε1.le
    have hM_three := maxPeelSteps_le_three_logb hn2 hε0 hε1.le
    have hmem_fail := multiPassRun_mem_fail_le G c hε0 hε1 hn2 (maxPeelSteps n ε)
    have h1ε : 0 < 1 - ε := by linarith
    have hbound : (maxPeelSteps n ε : ℝ) * ((1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε))) ≤
        360 * ((1 + ε) / (1 - ε)) * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3) := by
      have hnn : 0 ≤ (1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)) := by
        have := threshold_nonneg (ε := ε) (by omega : 1 ≤ n); positivity
      calc (maxPeelSteps n ε : ℝ) * ((1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε)))
          ≤ (6 * Real.log (n : ℝ) / ε) * ((1 + ε) * ((n : ℝ) * threshold n ε / (1 - ε))) :=
            mul_le_mul_of_nonneg_right hM_six hnn
        _ = 360 * ((1 + ε) / (1 - ε)) * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3) := by
            rw [threshold_eq]; field_simp [hε0.ne', h1ε.ne']; ring
    have hprob_le : (maxPeelSteps n ε : ℝ) * (if n ≤ 30 then 0 else 1 / (n : ℝ) ^ 20) ≤
        Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 := by
      split_ifs with hn30
      · rw [mul_zero]
        have hlogb : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
          Real.logb_nonneg (by linarith) (by exact_mod_cast (by omega : 1 ≤ n))
        positivity
      · have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have h3le : (3 : ℝ) ≤ (n : ℝ) ^ 16 := by
          have : (2 : ℝ) ^ 16 ≤ (n : ℝ) ^ 16 := pow_le_pow_left₀ (by norm_num) hnR 16
          linarith [show (3 : ℝ) ≤ (2 : ℝ) ^ 16 by norm_num]
        have hlogb : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
          Real.logb_nonneg (by linarith) (by exact_mod_cast (by omega : 1 ≤ n))
        calc (maxPeelSteps n ε : ℝ) * (1 / (n : ℝ) ^ 20)
            ≤ (3 * Real.logb (1 + ε) (n : ℝ)) * (1 / (n : ℝ) ^ 20) :=
              mul_le_mul_of_nonneg_right hM_three (by positivity)
          _ ≤ ((n : ℝ) ^ 16 * Real.logb (1 + ε) (n : ℝ)) * (1 / (n : ℝ) ^ 20) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right h3le hlogb
          _ = Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 := by
              have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
              field_simp [hn_ne]
    exact one_sub_le_toOuterMeasure_toReal (algFirstPMF G c ε)
      (fun st _ hnot ↦ by
        simp only [Set.mem_ofPred_eq, not_le] at hnot ⊢
        linarith)
      (hmem_fail.trans hprob_le)
  · have hn1 : n = 1 := by have := Fintype.card_pos (α := V); omega
    have hlog1 : Real.log (n : ℝ) = 0 := by rw [hn1, Nat.cast_one, Real.log_one]
    have hlogb1 : Real.logb (1 + ε) (n : ℝ) = 0 := by rw [Real.logb, hlog1, zero_div]
    have hM1 : maxPeelSteps n ε = 1 := by rw [hn1, maxPeelSteps_one]
    have hxi0 : threshold n ε = 0 := by rw [hn1, threshold_one]
    have hprob0 : ∀ m : ℕ, 0 < m → (multiPassProb n ε m : ℝ) = 0 := fun m hm ↦ by
      unfold multiPassProb
      rw [dite_eq_left ⟨by omega, hε0, hε1, hm⟩]
      change min ((n : ℝ) * threshold n ε / ((1 - ε) * (m : ℝ))) 1 = 0
      rw [hxi0, mul_zero, zero_div]
      exact min_eq_left zero_le_one
    have hall0 : ∀ st ∈ (algFirstPMF G c ε).support, st.totalEdges = 0 := by
      intro st hst
      rw [algFirstPMF, hM1, multiPassRunPMF, multiPassRunPMF, PMF.pure_bind] at hst
      unfold multiPassStepPMF at hst
      have hne_u : ¬ ((multiPassInit (V := V)).S = ∅ ∨ (multiPassInit (V := V)).T = ∅) := by
        simp [multiPassInit, Finset.univ_nonempty.ne_empty]
      rw [ite_eq_right hne_u] at hst
      dsimp only [multiPassInit] at hst
      rw [PMF.mem_support_map_iff] at hst
      rcases hst with ⟨H, hH, rfl⟩
      simp only [zero_add]
      rcases Nat.eq_zero_or_pos (edgesBetween G Finset.univ Finset.univ).card with h0 | hpos
      · have := Finset.card_le_card (subset_of_mem_support_bernoulliSubsetPMF hH)
        omega
      · by_contra hHne
        have hHpos : 0 < H.card := Nat.pos_of_ne_zero hHne
        have hsub := subset_of_mem_support_bernoulliSubsetPMF hH
        have hpz := hprob0 _ hpos
        have hreal := bernoulliSubsetPMF_apply_toReal (edgesBetween G Finset.univ Finset.univ)
          (multiPassProb n ε (edgesBetween G Finset.univ Finset.univ).card) H
        rw [ite_eq_left hsub, hpz, zero_pow hHpos.ne', zero_mul] at hreal
        rcases ENNReal.toReal_eq_zero_iff _ |>.1 hreal with h0 | htop
        · exact (PMF.mem_support_iff _ _).1 hH h0
        · exact absurd htop (PMF.apply_ne_top _ _)
    rw [hlogb1, zero_div, sub_zero]
    have h1 : 1 - (0 : ℝ) ≤ ((algFirstPMF G c ε).toOuterMeasure
        {st | (st.totalEdges : ℝ) ≤
          360 * ((1 + ε) / (1 - ε)) * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3)}).toReal := by
      refine one_sub_le_toOuterMeasure_toReal _ (bad := ∅) (fun st hst hnot ↦ ?_) (by simp)
      exfalso
      apply hnot
      change (st.totalEdges : ℝ) ≤ _
      rw [hall0 st hst, hlog1]
      simp
    linarith

/-- Uniform `O(n log² n / ε³)` memory corollary of **Lemma 4.2 (`firstmem`)** for
`ε ∈ (0, 9/10]`. -/
theorem lemma_firstmem_uniform [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (c : ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε9 : ε ≤ 9 / 10) :
    let n := Fintype.card V
    1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 ≤
      ((algFirstPMF G c ε).toOuterMeasure
        {st | (st.totalEdges : ℝ) ≤
          6840 * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3)}).toReal := by
  intro n
  have hε1 : ε < 1 := by linarith
  refine (lemma_firstmem G c hε0 hε1).trans (toOuterMeasure_toReal_le_of_support_subset _ ?_)
  intro st _ hst
  change (st.totalEdges : ℝ) ≤ 6840 * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3)
  have hst' : (st.totalEdges : ℝ) ≤
      360 * ((1 + ε) / (1 - ε)) * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3) := hst
  have hfac : 360 * ((1 + ε) / (1 - ε)) ≤ 6840 := by
    have h1ε : (0 : ℝ) < 1 - ε := by linarith
    have : (1 + ε) / (1 - ε) ≤ 19 := by rw [div_le_iff₀ h1ε]; linarith
    linarith
  have hnn : 0 ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 := by positivity
  exact hst'.trans (mul_le_mul_of_nonneg_right hfac hnn)

omit [Fintype V] [DecidableEq V] in
/-- Helper: `maxDensityWithin G S T = 0` whenever `S = ∅ ∨ T = ∅`. -/
private theorem maxDensityWithin_eq_zero_of_empty (G : Digraph V) [DecidableRel G.Adj]
    {S T : Finset V} (h : S = ∅ ∨ T = ∅) : maxDensityWithin G S T = 0 := by
  obtain ⟨hA, hB, heq⟩ := bestSubgraphWithin_spec G S T
  rw [← heq]
  rcases h with rfl | rfl
  · rw [Finset.subset_empty.1 hA, density_empty_left]
  · rw [Finset.subset_empty.1 hB, density_empty_right]

/-- **Theorem 4.3 (`theorem:approx`, direct unrescaled `2(1 + ε)^3 √δ` form, `main.tex:427`)**:
Running Algorithm 2 (`algFirstPMF G c ε`) with ratio `c` within multiplicative factor `δ ≥ 1` of
the aspect ratio `|S*| / |T*|` of a directed densest subgraph outputs a `2(1 + ε)^3 √δ`-approximate
directed densest subgraph with probability at least `1 - log_{1+ε} n / n^2`. -/
theorem theorem_approx_cubed [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    {c δ ε : ℝ} (hc : 0 < c) (hδ : 1 ≤ δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc_opt : ∃ St Tt : Finset V, IsDensestSubgraph G St Tt ∧
      c / δ ≤ (St.card : ℝ) / (Tt.card : ℝ) ∧ (St.card : ℝ) / (Tt.card : ℝ) ≤ δ * c) :
    let n := Fintype.card V
    1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 ≤
      ((algFirstPMF G c ε).toOuterMeasure
        {st | IsApproxDensest G (2 * (1 + ε) ^ 3 * Real.sqrt δ) st.bestS st.bestT}).toReal := by
  intro n
  rcases hc_opt with ⟨St, Tt, hopt, hc_lo, hc_hi⟩
  by_cases hn2 : 2 ≤ n
  · set M := maxPeelSteps n ε
    rw [algFirstPMF, ← multiPassTraceRunPMF_map_toState G c ε M, PMF.toOuterMeasure_map_apply]
    have hfail := multiPassTrace_fail_le G hc hε0 hε1 hn2 M
    have hM_three := maxPeelSteps_le_three_logb hn2 hε0 hε1.le
    have hprob_le : (M : ℝ) * (if n ≤ 30 then 0 else 3 / (n : ℝ) ^ 6) ≤
        Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 := by
      split_ifs with hn30
      · rw [mul_zero]
        have hlogb : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
          Real.logb_nonneg (by linarith) (by exact_mod_cast (by omega : 1 ≤ n))
        positivity
      · have hn31 : (31 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 31 ≤ n)
        have h9le : (9 : ℝ) ≤ (n : ℝ) ^ 4 := by
          have : (31 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hn31 4
          linarith [show (9 : ℝ) ≤ (31 : ℝ) ^ 4 by norm_num]
        have hlogb : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
          Real.logb_nonneg (by linarith) (by exact_mod_cast (by omega : 1 ≤ n))
        calc (M : ℝ) * (3 / (n : ℝ) ^ 6)
            ≤ (3 * Real.logb (1 + ε) (n : ℝ)) * (3 / (n : ℝ) ^ 6) :=
              mul_le_mul_of_nonneg_right hM_three (by positivity)
          _ = 9 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6 := by ring
          _ ≤ ((n : ℝ) ^ 4 * Real.logb (1 + ε) (n : ℝ)) / (n : ℝ) ^ 6 := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right h9le hlogb
          _ = Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 := by
              have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
              field_simp [hn_ne]
    refine one_sub_le_toOuterMeasure_toReal _ (fun tr _ hnot ↦ ?_) (hfail.trans hprob_le)
    intro hgood
    apply hnot
    change IsApproxDensest G (2 * (1 + ε) ^ 3 * Real.sqrt δ) tr.bestS tr.bestT
    rcases hgood with ⟨_, h0S, h0T, hsub, hshrink, hdeg, hbest, _⟩
    have hemp := empty_of_peel_shrink tr.histS tr.histT hε0 h0S h0T
      (fun t ht ↦ (hsub t ht).1) (fun t ht ↦ (hsub t ht).2) hshrink
    have hρ_nn : 0 ≤ density G tr.bestS tr.bestT := density_nonneg G _ _
    have hbound := peeling_trace_approx G hc hδ (by positivity : 0 ≤ (1 + ε) ^ 3) hρ_nn M
      tr.histS tr.histT h0S h0T
      (fun t ht ↦ (hsub t ht).1) (fun t ht ↦ (hsub t ht).2)
      (fun t ht ↦ by
        rcases hdeg t ht with ⟨hTeq, hS⟩ | ⟨hSeq, hT⟩
        · left
          refine ⟨hTeq, fun u hu1 hu2 ↦ (hS u hu1 hu2).trans ?_⟩
          exact mul_le_mul_of_nonneg_left (hbest t ht.le) (by positivity)
        · right
          refine ⟨hSeq, fun v hv1 hv2 ↦ (hT v hv1 hv2).trans ?_⟩
          exact mul_le_mul_of_nonneg_left (hbest t ht.le) (by positivity))
      (by rw [maxDensityWithin_eq_zero_of_empty G hemp]; positivity) hopt.1 hopt.2.1 hc_lo hc_hi
    rw [isApproxDensest_iff, ← hopt.density_eq_maxDensity]
    exact hbound
  · have hn1 : n = 1 := by have := Fintype.card_pos (α := V); omega
    have hlog1 : Real.log (n : ℝ) = 0 := by rw [hn1, Nat.cast_one, Real.log_one]
    have hlogb1 : Real.logb (1 + ε) (n : ℝ) = 0 := by rw [Real.logb, hlog1, zero_div]
    rw [hlogb1, zero_div, sub_zero]
    have huniv_opt : density G Finset.univ Finset.univ = maxDensity G := by
      have hSt : St = Finset.univ := Finset.eq_univ_of_card St (by
        have := hopt.1.card_pos; have := Finset.card_le_univ St; omega)
      have hTt : Tt = Finset.univ := Finset.eq_univ_of_card Tt (by
        have := hopt.2.1.card_pos; have := Finset.card_le_univ Tt; omega)
      calc density G Finset.univ Finset.univ = density G St Tt := by rw [hSt, hTt]
        _ = maxDensity G := hopt.density_eq_maxDensity
    have hbest_ge : ∀ k, ∀ st ∈ (multiPassRunPMF G c ε k).support,
        density G Finset.univ Finset.univ ≤ density G st.bestS st.bestT := by
      intro k
      induction k with
      | zero =>
        intro st hst
        rw [multiPassRunPMF, PMF.mem_support_pure_iff] at hst
        subst hst; exact le_rfl
      | succ k ih =>
        intro st hst
        rw [multiPassRunPMF, PMF.mem_support_bind_iff] at hst
        rcases hst with ⟨st₀, hst₀, hstep⟩
        refine (ih st₀ hst₀).trans ?_
        unfold multiPassStepPMF at hstep
        split_ifs at hstep
        · rw [PMF.mem_support_pure_iff] at hstep; subst hstep; exact le_rfl
        · rw [PMF.mem_support_map_iff] at hstep
          rcases hstep with ⟨H, _, rfl⟩
          dsimp only
          split_ifs with hgt
          · exact hgt.le
          · exact le_rfl
    have h1 : 1 - (0 : ℝ) ≤ ((algFirstPMF G c ε).toOuterMeasure
        {st | IsApproxDensest G (2 * (1 + ε) ^ 3 * Real.sqrt δ) st.bestS st.bestT}).toReal := by
      refine one_sub_le_toOuterMeasure_toReal _ (bad := ∅) (fun st hst hnot ↦ ?_) (by simp)
      exfalso; apply hnot
      change maxDensity G ≤ 2 * (1 + ε) ^ 3 * Real.sqrt δ * density G st.bestS st.bestT
      have hge := (huniv_opt.symm.le).trans (hbest_ge _ st hst)
      have hge1 : 1 ≤ 2 * (1 + ε) ^ 3 * Real.sqrt δ := by
        have hsqrt1 : 1 ≤ Real.sqrt δ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ
        have h3 : (1 : ℝ) ≤ (1 + ε) ^ 3 := one_le_pow₀ (by linarith)
        nlinarith
      nlinarith [maxDensity_nonneg G]
    linarith

/-- Rescaling helper: for `ε ∈ (0, 1)`, `(1 + ε / 4) ^ 3 ≤ 1 + ε`. -/
private theorem one_add_div_four_cube_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 + ε / 4) ^ 3 ≤ 1 + ε := by
  nlinarith [sq_nonneg ε]

/-- **Theorem 4.3 (`theorem:approx`, exact `2(1 + ε)` statement, `main.tex:391-393`)**:
Running Algorithm 2 (`algFirstPMF`) with rescaled internal parameter `ε' = ε / 4` produces a
`2(1 + ε)`-approximate directed densest subgraph with probability at least
`1 - log_{1+ε} n / n^2`, using `O(n log² n / ε³)` total sampled edges (`ε ≤ 9/10`). -/
theorem theorem_approx [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc_opt : ∃ St Tt : Finset V, IsDensestSubgraph G St Tt ∧
      (St.card : ℝ) / (Tt.card : ℝ) = c) :
    let n := Fintype.card V
    1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 ≤
      ((algFirstPMF G c (ε / 4)).toOuterMeasure
        {st | IsApproxDensest G (2 * (1 + ε)) st.bestS st.bestT}).toReal := by
  intro n
  rcases hc_opt with ⟨St, Tt, hopt, hratio⟩
  set ε' : ℝ := ε / 4
  have hε'0 : 0 < ε' := by dsimp only [ε']; linarith
  have hε'1 : ε' < 1 := by dsimp only [ε']; linarith
  by_cases hn2 : 2 ≤ n
  · set M := maxPeelSteps n ε'
    rw [algFirstPMF, ← multiPassTraceRunPMF_map_toState G c ε' M, PMF.toOuterMeasure_map_apply]
    have hfail := multiPassTrace_fail_le G hc hε'0 hε'1 hn2 M
    have hM_three := maxPeelSteps_le_three_logb hn2 hε'0 hε'1.le
    have hlogb_cmp : Real.logb (1 + ε') (n : ℝ) ≤ 8 * Real.logb (1 + ε) (n : ℝ) := by
      rw [Real.logb, Real.logb]
      have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hlog_ub : Real.log (1 + ε) ≤ ε := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ε)]
      have hlog_lb : ε / 8 ≤ Real.log (1 + ε') := by
        simpa only [ε', show ε / 4 / 2 = ε / 8 by ring] using
          half_le_log_one_add hε'0.le hε'1.le
      have hpos1 : 0 < Real.log (1 + ε') := Real.log_pos (by linarith)
      have hpos2 : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
      rw [mul_div_assoc', div_le_div_iff₀ hpos1 hpos2]
      nlinarith
    have hprob_le : (M : ℝ) * (if n ≤ 30 then 0 else 3 / (n : ℝ) ^ 6) ≤
        Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 := by
      split_ifs with hn30
      · rw [mul_zero]
        have hlogb : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
          Real.logb_nonneg (by linarith) (by exact_mod_cast (by omega : 1 ≤ n))
        positivity
      · have hn31 : (31 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 31 ≤ n)
        have h72le : (72 : ℝ) ≤ (n : ℝ) ^ 4 := by
          have : (31 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hn31 4
          linarith [show (72 : ℝ) ≤ (31 : ℝ) ^ 4 by norm_num]
        have hlogb : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
          Real.logb_nonneg (by linarith) (by exact_mod_cast (by omega : 1 ≤ n))
        calc (M : ℝ) * (3 / (n : ℝ) ^ 6)
            ≤ (3 * (8 * Real.logb (1 + ε) (n : ℝ))) * (3 / (n : ℝ) ^ 6) :=
              mul_le_mul_of_nonneg_right (hM_three.trans (by linarith)) (by positivity)
          _ = 72 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6 := by ring
          _ ≤ ((n : ℝ) ^ 4 * Real.logb (1 + ε) (n : ℝ)) / (n : ℝ) ^ 6 := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right h72le hlogb
          _ = Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 := by
              have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
              field_simp [hn_ne]
    refine one_sub_le_toOuterMeasure_toReal _ (fun tr _ hnot ↦ ?_) (hfail.trans hprob_le)
    intro hgood
    apply hnot
    change IsApproxDensest G (2 * (1 + ε)) tr.bestS tr.bestT
    rcases hgood with ⟨_, h0S, h0T, hsub, hshrink, hdeg, hbest, _⟩
    have hemp := empty_of_peel_shrink tr.histS tr.histT hε'0 h0S h0T
      (fun t ht ↦ (hsub t ht).1) (fun t ht ↦ (hsub t ht).2) hshrink
    have hρ_nn : 0 ≤ density G tr.bestS tr.bestT := density_nonneg G _ _
    have hbound := peeling_trace_approx G hc le_rfl (by positivity : 0 ≤ (1 + ε') ^ 3) hρ_nn M
      tr.histS tr.histT h0S h0T
      (fun t ht ↦ (hsub t ht).1) (fun t ht ↦ (hsub t ht).2)
      (fun t ht ↦ by
        rcases hdeg t ht with ⟨hTeq, hS⟩ | ⟨hSeq, hT⟩
        · left
          refine ⟨hTeq, fun u hu1 hu2 ↦ (hS u hu1 hu2).trans ?_⟩
          exact mul_le_mul_of_nonneg_left (hbest t ht.le) (by positivity)
        · right
          refine ⟨hSeq, fun v hv1 hv2 ↦ (hT v hv1 hv2).trans ?_⟩
          exact mul_le_mul_of_nonneg_left (hbest t ht.le) (by positivity))
      (by rw [maxDensityWithin_eq_zero_of_empty G hemp]; positivity)
      hopt.1 hopt.2.1 (by rw [div_one, hratio]) (by rw [one_mul, hratio])
    rw [isApproxDensest_iff, ← hopt.density_eq_maxDensity]
    rw [Real.sqrt_one, mul_one] at hbound
    have hcube : (1 + ε') ^ 3 ≤ 1 + ε := one_add_div_four_cube_le hε0 hε1
    nlinarith
  · have hcubed := theorem_approx_cubed G hc le_rfl hε'0 hε'1
      ⟨St, Tt, hopt, by rw [div_one, hratio], by rw [one_mul, hratio]⟩
    dsimp only at hcubed
    have hn1 : n = 1 := by have := Fintype.card_pos (α := V); omega
    have hlog1 : Real.log (n : ℝ) = 0 := by rw [hn1, Nat.cast_one, Real.log_one]
    have hlogb1 : Real.logb (1 + ε) (n : ℝ) = 0 := by rw [Real.logb, hlog1, zero_div]
    have hlogb1' : Real.logb (1 + ε') (n : ℝ) = 0 := by rw [Real.logb, hlog1, zero_div]
    rw [hlogb1'] at hcubed
    rw [hlogb1]
    refine hcubed.trans (toOuterMeasure_toReal_le_of_support_subset _ fun st _ hst ↦ ?_)
    change maxDensity G ≤ 2 * (1 + ε) * density G st.bestS st.bestT
    have hst' : maxDensity G ≤ 2 * (1 + ε') ^ 3 * Real.sqrt 1 * density G st.bestS st.bestT := hst
    rw [Real.sqrt_one, mul_one] at hst'
    have hcube : (1 + ε') ^ 3 ≤ 1 + ε := one_add_div_four_cube_le hε0 hε1
    nlinarith [density_nonneg G st.bestS st.bestT]

end AlgFirst

end Papers.arxiv_2311_10924

end
