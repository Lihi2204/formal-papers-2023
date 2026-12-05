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
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_10924.DigraphConcentration
import Papers.arxiv_2311_10924.MultiPass
import Papers.arxiv_2311_10924.SetSample
import Papers.arxiv_2311_10924.SinglePassCore
import Papers.arxiv_2311_10924.SinglePassLemmas

/-!
# Single-Pass Semi-Streaming Analysis: Lemma 4.7 and Theorem 4.8

Analyzes Algorithm 4 (`alg:random`, `main.tex:463-521`) formalized in `SinglePassStream.lean`,
proving Lemma 4.7 (`newmem`, `main.tex:580-608`) and Theorem 4.8 (`theorem:semi-streaming`,
`main.tex:610-615`) of `arXiv:2311.10924` under standard Lean axioms.

## Main results

* `Papers.arxiv_2311_10924.lemma_newmem`, `lemma_newmem_uniform`:
  Lemma 4.7 (`newmem`, `main.tex:580-608`), showing Algorithm 4 stores
  `O(n log² n / (ε³ (1 - ε)²))` edges (uniformly `O(n log² n / ε³)` for `ε ≤ 9/10`) with
  probability at least `1 - log_{1+ε} n / n⁴`.
* `Papers.arxiv_2311_10924.singlePass_joint_guarantee`: joint memory, lower-bound estimate, and
  `2 ((1 + ε)⁵ / (1 - ε)³) √δ`-approximation guarantee for a single run of Algorithm 4 (reused in
  `SinglePassResult.lean` for Lemma 4.9 and Result 1).
* `Papers.arxiv_2311_10924.theorem_semi_streaming_unrescaled`,
  `theorem_semi_streaming`, `theorem_semi_streaming_stream`:
  Theorem 4.8 (`theorem:semi-streaming`, `main.tex:610-615`), proving both the direct unrescaled
  bound and the exact `2 (1 + ε)`-approximation (via `ε' = ε / 12`) with probability at least
  `1 - log_{1+ε} n / n²` for every `n ≥ 1` and `ε ∈ (0, 1)`.
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal unitInterval

section SinglePassAnalysis

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Branch-4 (`Set-Sample`) one-step failure-probability bound extracted from
`singlePass_trace_good_fail_le` for modularity and fast elaboration. -/
private theorem singlePass_step_branch4_fail_le (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V)
    {k : ℕ} {tr : SinglePassTrace V} (htr : GoodSinglePassTrace G c ε k tr)
    (hnf_k : tr.haltedAt k = false)
    (hSne : (tr.histS k).Nonempty) (hTne : (tr.histT k).Nonempty)
    {E_A : Finset (V × V)} (hEA_sub : E_A ⊆ tr.E_rem)
    (hEA_card : E_A.card = sampleBatchSize (Fintype.card V) ε)
    (hEA_le_div : (E_A.card : ℝ) ≤
      2 * (Fintype.card V : ℝ) * threshold (Fintype.card V) ε / (1 - ε) ^ 2)
    (hk1_mem : ((k + 1 : ℕ) : ℝ) *
        (6 * (Fintype.card V : ℝ) * threshold (Fintype.card V) ε / (1 - ε) ^ 2) ≤
      2800 * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2))
    (hpA_lt : (sampleBatchSize (Fintype.card V) ε : ℝ) / (tr.E_rem.card : ℝ) < ε * (1 - ε) / 2)
    (hxi_ge30 : 30 ≤ threshold (Fintype.card V) ε)
    (ha_ge : 2 * threshold (Fintype.card V) ε ≤
      ((E_A ∩ (tr.E_rem ∩ edgesBetween G (tr.histS k) (tr.histT k))).card : ℝ))
    (hAt_lo : (1 - ε) * ((E_A ∩ (tr.E_rem ∩ edgesBetween G (tr.histS k) (tr.histT k))).card : ℝ) /
        ((sampleBatchSize (Fintype.card V) ε : ℝ) / (tr.E_rem.card : ℝ)) ≤
      ((tr.E_rem ∩ edgesBetween G (tr.histS k) (tr.histT k)).card : ℝ))
    (hAt_hi : ((tr.E_rem ∩ edgesBetween G (tr.histS k) (tr.histT k)).card : ℝ) ≤
      (1 + ε) * ((E_A ∩ (tr.E_rem ∩ edgesBetween G (tr.histS k) (tr.histT k))).card : ℝ) /
        ((sampleBatchSize (Fintype.card V) ε : ℝ) / (tr.E_rem.card : ℝ)))
    (hp : let n := Fintype.card V
      let S := tr.histS k; let T := tr.histT k
      let A_t := tr.E_rem ∩ edgesBetween G S T
      let s_est := (1 - ε) * (((E_A ∩ A_t).card : ℝ) / (sampleBatchSize n ε : ℝ)) *
          (tr.E_rem.card : ℝ) + (tr.E'.card : ℝ)
      let p_raw := (n : ℝ) * threshold n ε / ((1 - ε) * s_est)
      p_raw < 1 ∧ 0 ≤ p_raw) :
    let n := Fintype.card V
    let S := tr.histS k; let T := tr.histT k
    let A_t := tr.E_rem ∩ edgesBetween G S T
    let E'_1 := tr.E' ∪ (E_A ∩ A_t)
    let E_rem1 := tr.E_rem \ E_A
    let s_est := (1 - ε) * (((E_A ∩ A_t).card : ℝ) / (sampleBatchSize n ε : ℝ)) *
        (tr.E_rem.card : ℝ) + (tr.E'.card : ℝ)
    let p_raw := (n : ℝ) * threshold n ε / ((1 - ε) * s_est)
    let p : I := ⟨p_raw, hp.2, hp.1.le⟩
    let n_est := Nat.floor (s_est - (E'_1.card : ℝ))
    let est := s_est / Real.sqrt ((S.card : ℝ) * (T.card : ℝ))
    let best := if est > tr.bestEst then (S, T, est) else (tr.bestS, tr.bestT, tr.bestEst)
    (((bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
      (poissonBinomial (List.replicate n_est p)).bind fun x ↦
        (uniformStreamPMF E_rem1).map fun s₁ ↦
          let sp := splitAfterCount (S ×ˢ T) x s₁
          let H₂ := (sp.1.filter fun e ↦ decide (e ∈ S ×ˢ T)).toFinset
          let H := H₁ ∪ H₂
          let next := vsetsUpdate (digraphOfEdges H) c ε S T
          tr.extend
            { S := next.1, T := next.2, bestS := best.1, bestT := best.2.1, bestEst := best.2.2,
              E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
              E_rem := sp.2.toFinset,
              peakEdges := max tr.peakEdges (tr.E'.card + E_A.card + H₂.card),
              halted := false }).toOuterMeasure
      {tr' | ¬ GoodSinglePassTrace G c ε (k + 1) tr'}).toReal ≤
      2 / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 7 := by
  intro n S T A_t E'_1 E_rem1 s_est p_raw p n_est est best
  have htr_copy := htr
  rcases htr with ⟨_, _, _, _, _, _, _, _, hEremsub, hdisj, hpart, _, hbest_le, _, _, _, _, _⟩
  have h1ε : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  set n_A := sampleBatchSize n ε
  have hnA_pos : 0 < n_A := sampleBatchSize_pos n ε
  have hnA_le : n_A ≤ tr.E_rem.card := by rw [← hEA_card]; exact Finset.card_le_card hEA_sub
  have hErem_pos : (0 : ℝ) < (tr.E_rem.card : ℝ) := Nat.cast_pos.2 (hnA_pos.trans_le hnA_le)
  set p_A : ℝ := (n_A : ℝ) / (tr.E_rem.card : ℝ)
  have hpA_pos : 0 < p_A := div_pos (Nat.cast_pos.2 hnA_pos) hErem_pos
  set a : ℝ := ((E_A ∩ A_t).card : ℝ)
  have hs_eq : s_est = (1 - ε) * (a / p_A) + (tr.E'.card : ℝ) := by
    have hnA_ne : (sampleBatchSize n ε : ℝ) ≠ 0 := (Nat.cast_pos.2 hnA_pos).ne'
    dsimp only [s_est, p_A, a, n_A]; field_simp [hErem_pos.ne', hnA_ne]
  have hAR : A_t ⊆ tr.E_rem := Finset.inter_subset_left
  have hE_card_sum : ((edgesBetween G S T).card : ℝ) = (tr.E'.card : ℝ) + (A_t.card : ℝ) := by
    have := Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hAR hdisj)
    rw [hpart] at this
    exact_mod_cast this
  have hs_hi : s_est ≤ ((edgesBetween G S T).card : ℝ) := by
    rw [hs_eq, hE_card_sum]
    have h1 : (1 - ε) * a / p_A ≤ (A_t.card : ℝ) := hAt_lo
    have h2 : (1 - ε) * (a / p_A) = (1 - ε) * a / p_A := by ring
    linarith
  have hs_lo : ((1 - ε) / (1 + ε)) * ((edgesBetween G S T).card : ℝ) ≤ s_est := by
    rw [hs_eq, hE_card_sum]
    have h1 : (A_t.card : ℝ) ≤ (1 + ε) * a / p_A := hAt_hi
    have h2 : ((1 - ε) / (1 + ε)) * (A_t.card : ℝ) ≤ (1 - ε) * (a / p_A) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 - ε) / (1 + ε) by positivity)
      have hc : (1 - ε) / (1 + ε) * ((1 + ε) * a / p_A) = (1 - ε) * (a / p_A) := by
        field_simp [h1p.ne', hpA_pos.ne']
      linarith
    have h3 : ((1 - ε) / (1 + ε)) * (tr.E'.card : ℝ) ≤ (tr.E'.card : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) ((div_le_one h1p).2 (by linarith))
    linarith
  have ha_pos : 0 < a := by linarith
  have hs_pos : 0 < s_est := by
    rw [hs_eq]
    have : 0 < (1 - ε) * (a / p_A) := by positivity
    linarith [show (0 : ℝ) ≤ (tr.E'.card : ℝ) from Nat.cast_nonneg _]
  set A₁ := E_rem1 ∩ edgesBetween G S T
  have hA1_eq : A₁ = A_t \ (E_A ∩ A_t) := by
    ext e; simp only [A₁, E_rem1, A_t, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, fun h ↦ h2 h.1⟩,
      fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨⟨h1, fun heA ↦ h2 ⟨heA, h1, h3⟩⟩, h3⟩⟩
  have hA1_card_add : A₁.card + (E_A ∩ A_t).card = A_t.card := by
    rw [hA1_eq]; exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
  have hE'1_card : E'_1.card = tr.E'.card + (E_A ∩ A_t).card :=
    Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_right (Finset.inter_subset_left.trans hEA_sub) hdisj)
  have hdisj1 : Disjoint E'_1 A₁ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have heA : e ∈ E_rem1 := (Finset.mem_inter.1 he2).1
    rcases Finset.mem_union.1 he1 with h1 | h2
    · exact Finset.disjoint_left.1 hdisj h1 (Finset.mem_sdiff.1 heA).1
    · exact (Finset.mem_sdiff.1 heA).2 (Finset.mem_inter.1 h2).1
  have hpart1 : E'_1 ∪ A₁ = edgesBetween G S T := by
    rw [← hpart]
    ext e; simp only [Finset.mem_union, E'_1, A₁, E_rem1, Finset.mem_inter, Finset.mem_sdiff, A_t]
    constructor
    · rintro ((h | ⟨_, h1, h2⟩) | ⟨⟨h1, _⟩, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · by_cases heA : e ∈ E_A
        · exact Or.inl (Or.inr ⟨heA, h1, h2⟩)
        · exact Or.inr ⟨⟨h1, heA⟩, h2⟩
  have hsub_s : s_est - (E'_1.card : ℝ) = (1 - ε - p_A) * (a / p_A) := by
    rw [hs_eq, hE'1_card, Nat.cast_add]
    have : a = p_A * (a / p_A) := (mul_div_cancel₀ a hpA_pos.ne').symm
    linarith
  have hsub_le_A1 : s_est - (E'_1.card : ℝ) ≤ (A₁.card : ℝ) := by
    have hA1_sub : (A₁.card : ℝ) = (A_t.card : ℝ) - a := by
      have : (A₁.card : ℝ) + a = (A_t.card : ℝ) := by dsimp only [a]; exact_mod_cast hA1_card_add
      linarith
    rw [hA1_sub, hs_eq, hE'1_card, Nat.cast_add]
    have h1 : (1 - ε) * (a / p_A) = (1 - ε) * a / p_A := by ring
    linarith [hAt_lo]
  have hsub_ge : (1 - ε) ^ 2 * (a / p_A) + 1 ≤ s_est - (E'_1.card : ℝ) := by
    rw [hsub_s]
    have h60 : (1 : ℝ) ≤ (ε * (1 - ε) / 2) * (a / p_A) := by
      have hrat : (1 : ℝ) < (ε * (1 - ε) / 2) / p_A := (one_lt_div hpA_pos).2 hpA_lt
      have ha60 : (60 : ℝ) ≤ a := by linarith
      have heq : (ε * (1 - ε) / 2) * (a / p_A) = a * ((ε * (1 - ε) / 2) / p_A) := by ring
      rw [heq]
      calc (1 : ℝ) ≤ 60 * 1 := by norm_num
        _ ≤ a * ((ε * (1 - ε) / 2) / p_A) := mul_le_mul ha60 hrat.le zero_le_one ha_pos.le
    have hcoeff : (1 - ε) ^ 2 + ε * (1 - ε) / 2 ≤ 1 - ε - p_A := by
      have hid : (1 - ε) ^ 2 + ε * (1 - ε) / 2 = 1 - ε - ε * (1 - ε) / 2 := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ a / p_A by positivity)
    have hdist : ((1 - ε) ^ 2 + ε * (1 - ε) / 2) * (a / p_A) =
        (1 - ε) ^ 2 * (a / p_A) + (ε * (1 - ε) / 2) * (a / p_A) := by ring
    linarith
  have hn_est_pos : 0 < n_est :=
    Nat.floor_pos.2 (by linarith [show (0 : ℝ) ≤ (1 - ε) ^ 2 * (a / p_A) by positivity])
  have hn_est_le : n_est ≤ A₁.card := Nat.floor_le_of_le hsub_le_A1
  have hn_est_frac : (1 - ε) ^ 2 / (1 + ε) * (A₁.card : ℝ) ≤ (n_est : ℝ) := by
    have hfl : s_est - (E'_1.card : ℝ) - 1 ≤ (n_est : ℝ) := (Nat.sub_one_lt_floor _).le
    have hA1_le_At : (A₁.card : ℝ) ≤ (A_t.card : ℝ) := by
      have : A₁.card ≤ A_t.card := by omega
      exact_mod_cast this
    have hAt_a : (A_t.card : ℝ) / (1 + ε) ≤ a / p_A := by
      rw [div_le_iff₀ h1p]
      have h1 : (A_t.card : ℝ) ≤ (1 + ε) * a / p_A := hAt_hi
      have : (1 + ε) * a / p_A = a / p_A * (1 + ε) := by ring
      linarith
    calc (1 - ε) ^ 2 / (1 + ε) * (A₁.card : ℝ)
        ≤ (1 - ε) ^ 2 / (1 + ε) * (A_t.card : ℝ) :=
          mul_le_mul_of_nonneg_left hA1_le_At (by positivity)
      _ = (1 - ε) ^ 2 * ((A_t.card : ℝ) / (1 + ε)) := by ring
      _ ≤ (1 - ε) ^ 2 * (a / p_A) := mul_le_mul_of_nonneg_left hAt_a (by positivity)
      _ ≤ (n_est : ℝ) := by linarith
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hSne.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.2 hTne.card_pos
  have hsqrt_pos : 0 < Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) :=
    Real.sqrt_pos.2 (mul_pos hSpos hTpos)
  have hest_le_dens : est ≤ density G S T := by
    dsimp only [est]; rw [density_eq_div]; exact div_le_div_of_nonneg_right hs_hi hsqrt_pos.le
  have hest_ge_dens : ((1 - ε) / (1 + ε)) * density G S T ≤ est := by
    dsimp only [est]; rw [density_eq_div]
    calc ((1 - ε) / (1 + ε)) * (((edgesBetween G S T).card : ℝ) /
            Real.sqrt ((S.card : ℝ) * (T.card : ℝ)))
        = (((1 - ε) / (1 + ε)) * ((edgesBetween G S T).card : ℝ)) /
            Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by ring
      _ ≤ s_est / Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) :=
          div_le_div_of_nonneg_right hs_lo hsqrt_pos.le
  have hbest_ge_old : tr.bestEst ≤ best.2.2 := by dsimp only [best]; split_ifs with hgt <;> linarith
  have hbest_ge_est : est ≤ best.2.2 := by dsimp only [best]; split_ifs with hgt <;> linarith
  have hbest_le_dens : best.2.2 ≤ density G best.1 best.2.1 := by
    dsimp only [best]; split_ifs with hgt
    · exact hest_le_dens
    · exact hbest_le
  have hErem1_sub : E_rem1 ⊆ edgeFinset G := Finset.sdiff_subset.trans hEremsub
  let GoodH : Set (Finset (V × V)) :=
    {H | (H.card : ℝ) ≤ (1 + ε) ^ 2 * ((n : ℝ) * threshold n ε / (1 - ε) ^ 2) ∧
      (∀ u ∈ peelSetS (digraphOfEdges H) ε S T,
        (outDegIn G u T : ℝ) ≤
          ((1 + ε) ^ 4 / (1 - ε) ^ 2) * (((edgesBetween G S T).card : ℝ) / (S.card : ℝ))) ∧
      (∀ v ∈ peelSetT (digraphOfEdges H) ε S T,
        (inDegIn G S v : ℝ) ≤
          ((1 + ε) ^ 4 / (1 - ε) ^ 2) * (((edgesBetween G S T).card : ℝ) / (T.card : ℝ)))}
  let μ_H := (bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
    (poissonBinomial (List.replicate n_est p)).bind fun x ↦
      (uniformStreamPMF E_rem1).map fun s₁ ↦
        H₁ ∪ ((splitAfterCount (S ×ˢ T) x s₁).1.filter fun e ↦ decide (e ∈ S ×ˢ T)).toFinset
  have hfail_H : (μ_H.toOuterMeasure GoodHᶜ).toReal ≤ 2 / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 7 := by
    rw [show μ_H = setSamplePMF E'_1 A₁ n_est p from stream_setSample_marginal G hErem1_sub n_est p]
    exact singlePass_setSample_step_fail_le G hSne hTne hdisj1 hpart1
      hn_est_pos hn_est_le hε0 hε1 hn2 hs_pos hs_lo hs_hi hn_est_frac p rfl
  refine (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_).trans hfail_H
  dsimp only [μ_H]
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun H₁ ↦ mul_le_mul_right ?_ _
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun x ↦ mul_le_mul_right ?_ _
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun s₁ ↦ ?_
  by_cases hs₁ : s₁ ∈ (uniformStreamPMF E_rem1).support
  · rcases (mem_support_uniformStreamPMF _).1 hs₁ with ⟨hs1n, hs1f⟩
    by_cases hbad' : s₁ ∈ (fun s₁ ↦
        let sp := splitAfterCount (S ×ˢ T) x s₁
        let H₂ := (sp.1.filter fun e ↦ decide (e ∈ S ×ˢ T)).toFinset
        let H := H₁ ∪ H₂
        let next := vsetsUpdate (digraphOfEdges H) c ε S T
        tr.extend
          { S := next.1, T := next.2, bestS := best.1, bestT := best.2.1, bestEst := best.2.2,
            E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
            E_rem := sp.2.toFinset,
            peakEdges := max tr.peakEdges (tr.E'.card + E_A.card + H₂.card),
            halted := false }) ⁻¹' {tr' | ¬ GoodSinglePassTrace G c ε (k + 1) tr'}
    · rw [Set.indicator_of_mem hbad']
      have hbadH : s₁ ∈ (fun s₁ ↦ H₁ ∪ ((splitAfterCount (S ×ˢ T) x s₁).1.filter
          fun e ↦ decide (e ∈ S ×ˢ T)).toFinset) ⁻¹' GoodHᶜ := by
        intro hgoodH
        exact hbad' (goodSinglePassTrace_extend_peel G hc hε0 hε1 htr_copy hnf_k hSne hTne
          hEA_sub hEA_le_div hk1_mem hs1n hs1f hbest_ge_old
          (hest_ge_dens.trans hbest_ge_est) hbest_le_dens hgoodH.1 hgoodH.2.1 hgoodH.2.2)
      rw [Set.indicator_of_mem hbadH]
    · rw [Set.indicator_of_notMem hbad']; exact bot_le
  · have h0 : uniformStreamPMF E_rem1 s₁ = 0 := (PMF.apply_eq_zero_iff _ _).2 hs₁
    unfold Set.indicator
    split_ifs <;> simp [h0]

/-- Good-batch (`E_A ∈ GoodEA`) one-step failure-probability bound extracted from
`singlePass_trace_good_fail_le` so each theorem stays compact and fast to elaborate. -/
private theorem singlePass_step_goodEA_fail_le (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V)
    {k : ℕ} {tr : SinglePassTrace V} (htr : GoodSinglePassTrace G c ε k tr)
    (hnf_k : tr.haltedAt k = false)
    (hSne : (tr.histS k).Nonempty) (hTne : (tr.histT k).Nonempty)
    (hxi_ge30 : 30 ≤ threshold (Fintype.card V) ε)
    (hk1_mem : ((k + 1 : ℕ) : ℝ) *
        (6 * (Fintype.card V : ℝ) * threshold (Fintype.card V) ε / (1 - ε) ^ 2) ≤
      2800 * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2))
    {E_A : Finset (V × V)} (hEA_sub : E_A ⊆ tr.E_rem)
    (hEA_card : E_A.card = sampleBatchSize (Fintype.card V) ε)
    (hpA_lt : (sampleBatchSize (Fintype.card V) ε : ℝ) / (tr.E_rem.card : ℝ) < ε * (1 - ε) / 2)
    (hEA_good : let n := Fintype.card V
      let A_t := tr.E_rem ∩ edgesBetween G (tr.histS k) (tr.histT k)
      let p_A := (sampleBatchSize n ε : ℝ) / (tr.E_rem.card : ℝ)
      (((E_A ∩ A_t).card : ℝ) < 2 * threshold n ε →
        (A_t.card : ℝ) ≤ 2 * (1 + ε) * threshold n ε / p_A) ∧
      (2 * threshold n ε ≤ ((E_A ∩ A_t).card : ℝ) →
        (1 - ε) * ((E_A ∩ A_t).card : ℝ) / p_A ≤ (A_t.card : ℝ) ∧
        (A_t.card : ℝ) ≤ (1 + ε) * ((E_A ∩ A_t).card : ℝ) / p_A)) :
    let n := Fintype.card V
    let n_A := sampleBatchSize n ε
    let st := tr.toState
    let E_A_rel := E_A.filter fun e ↦ e.1 ∈ st.S ∧ e.2 ∈ st.T
    let E'_1 := st.E' ∪ E_A_rel
    (((if (E_A_rel.card : ℝ) < 2 * threshold n ε then
        PMF.pure (algRandomAbsorb st E_A.card)
      else
        let s_est := (1 - ε) * ((E_A_rel.card : ℝ) / (n_A : ℝ)) * (st.E_rem.card : ℝ) +
          (st.E'.card : ℝ)
        let p_raw := (n : ℝ) * threshold n ε / ((1 - ε) * s_est)
        if hp : p_raw < 1 ∧ 0 ≤ p_raw then
          let p : I := ⟨p_raw, hp.2, hp.1.le⟩
          let n_est := Nat.floor (s_est - (E'_1.card : ℝ))
          let est := s_est / Real.sqrt ((st.S.card : ℝ) * (st.T.card : ℝ))
          let best := if est > st.bestEst then (st.S, st.T, est)
            else (st.bestS, st.bestT, st.bestEst)
          (bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
            (poissonBinomial (List.replicate n_est p)).bind fun x ↦
              (uniformStreamPMF (st.E_rem \ E_A)).map fun s₁ ↦
                let sp := splitAfterCount (st.S ×ˢ st.T) x s₁
                let H₂ := (sp.1.filter fun e ↦ decide (e ∈ st.S ×ˢ st.T)).toFinset
                let H := H₁ ∪ H₂
                let next := vsetsUpdate (digraphOfEdges H) c ε st.S st.T
                { S := next.1, T := next.2, bestS := best.1, bestT := best.2.1, bestEst := best.2.2,
                  E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
                  E_rem := sp.2.toFinset,
                  peakEdges := max st.peakEdges (st.E'.card + E_A.card + H₂.card),
                  halted := false }
        else PMF.pure (algRandomAbsorb st E_A.card)).map tr.extend).toOuterMeasure
      {tr' | ¬ GoodSinglePassTrace G c ε (k + 1) tr'}).toReal ≤
      2 / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 7 := by
  intro n n_A st E_A_rel E'_1
  have htr_copy := htr
  rcases htr with ⟨hstep, _, _, _, _, _, _, _, hEremsub, hdisj, hpart, _, _, _, _, _, hE'card, _⟩
  set S := tr.histS k
  set T := tr.histT k
  set A_t := tr.E_rem ∩ edgesBetween G S T
  have htoS : st.S = S := by simp [st, hstep, S]
  have htoT : st.T = T := by simp [st, hstep, T]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have h1ε : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hxi_pos : 0 < threshold n ε := by linarith
  have hnA_pos : 0 < n_A := sampleBatchSize_pos n ε
  have hnA_le : n_A ≤ tr.E_rem.card := by
    dsimp only [n_A, n]; rw [← hEA_card]; exact Finset.card_le_card hEA_sub
  have hErem_pos : (0 : ℝ) < (tr.E_rem.card : ℝ) := Nat.cast_pos.2 (hnA_pos.trans_le hnA_le)
  set p_A : ℝ := (n_A : ℝ) / (tr.E_rem.card : ℝ)
  have hpA_pos : 0 < p_A := div_pos (Nat.cast_pos.2 hnA_pos) hErem_pos
  have hnA_ge_nxi : (n : ℝ) * threshold n ε ≤ (n_A : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hnA_le_2nxi : (n_A : ℝ) ≤ 2 * ((n : ℝ) * threshold n ε) :=
    sampleBatchSize_le_two_mul hn2 hε0 hε1
  have hE'k : (tr.E'.card : ℝ) ≤ (k : ℝ) * (6 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) :=
    hE'card hnf_k
  have hq_step : (0 : ℝ) ≤ 2 / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 7 := by positivity
  have hEA_rel_eq : E_A_rel = E_A ∩ A_t := by
    ext ⟨u, v⟩
    simp only [E_A_rel, htoS, htoT, Finset.mem_filter, Finset.mem_inter, A_t, mem_edgesBetween]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, hEA_sub h1, h2, h3, mem_edgeFinset.1 (hEremsub (hEA_sub h1))⟩,
      fun ⟨h1, _, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩⟩
  have hEadd_eq : (tr.E_rem.filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ T) = A_t := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_inter, A_t, mem_edgesBetween]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, mem_edgeFinset.1 (hEremsub h1)⟩,
      fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩⟩
  have h1_le_inv : (1 : ℝ) ≤ 1 / (1 - ε) ^ 2 :=
    (one_le_div (sq_pos_of_pos h1ε)).2 (pow_le_one₀ h1ε.le (by linarith))
  have hEA_le_div : (E_A.card : ℝ) ≤ 2 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by
    rw [hEA_card]
    have h2nn : 0 ≤ 2 * ((n : ℝ) * threshold n ε) :=
      mul_nonneg zero_le_two (mul_nonneg hn_pos.le hxi_pos.le)
    have h2mul : 2 * ((n : ℝ) * threshold n ε) ≤ 2 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by
      calc 2 * ((n : ℝ) * threshold n ε)
          = 2 * ((n : ℝ) * threshold n ε) * 1 := (mul_one _).symm
        _ ≤ 2 * ((n : ℝ) * threshold n ε) * (1 / (1 - ε) ^ 2) :=
            mul_le_mul_of_nonneg_left h1_le_inv h2nn
        _ = 2 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by ring
    exact hnA_le_2nxi.trans h2mul
  simp only [htoS, htoT, hEA_rel_eq]
  by_cases ha_lt : ((E_A ∩ A_t).card : ℝ) < 2 * threshold n ε
  · rw [ite_eq_left ha_lt, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_pure_apply]
    have hAt_le : (A_t.card : ℝ) ≤ 2 * (1 + ε) * (n : ℝ) := by
      have h1 := hEA_good.1 ha_lt
      have hErem_sq : (tr.E_rem.card : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast (Finset.card_le_card hEremsub).trans (card_edgeFinset_le_sq G)
      have hpA_ge : threshold n ε / (n : ℝ) ≤ p_A := by
        dsimp only [p_A]
        rw [div_le_div_iff₀ hn_pos hErem_pos]
        calc threshold n ε * (tr.E_rem.card : ℝ)
            ≤ threshold n ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hErem_sq hxi_pos.le
          _ = (n : ℝ) * threshold n ε * (n : ℝ) := by ring
          _ ≤ (n_A : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hnA_ge_nxi hn_pos.le
      calc (A_t.card : ℝ) ≤ 2 * (1 + ε) * threshold n ε / p_A := h1
        _ ≤ 2 * (1 + ε) * threshold n ε / (threshold n ε / (n : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpA_ge
        _ = 2 * (1 + ε) * (n : ℝ) := by field_simp [hxi_pos.ne', hn_pos.ne']
    have hpeak_ok : ((tr.E'.card + E_A.card +
        (tr.E_rem.filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ T).card : ℕ) : ℝ) ≤
        2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
      rw [hEadd_eq, hEA_card]
      push_cast
      have hadd_step : (n_A : ℝ) + (A_t.card : ℝ) ≤ 6 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by
        have h4n : 2 * (1 + ε) * (n : ℝ) ≤ 4 * (n : ℝ) * threshold n ε := by
          calc 2 * (1 + ε) * (n : ℝ)
              ≤ 4 * (n : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
            _ = 4 * (n : ℝ) * 1 := by ring
            _ ≤ 4 * (n : ℝ) * threshold n ε :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h6le : 6 * (n : ℝ) * threshold n ε ≤ 6 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by
          have := mul_le_mul_of_nonneg_left h1_le_inv
            (show 0 ≤ 6 * (n : ℝ) * threshold n ε by positivity)
          simpa only [mul_one, mul_one_div] using this
        linarith
      have hsum : (tr.E'.card : ℝ) + (n_A : ℝ) + (A_t.card : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) * (6 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) := by
        push_cast; linarith
      exact hsum.trans hk1_mem
    have hgood' := goodSinglePassTrace_extend_absorb G htr_copy E_A.card hpeak_ok
    rw [ite_eq_right
        (by simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_not]; exact hgood'),
      ENNReal.toReal_zero]
    exact hq_step
  · rw [ite_eq_right ha_lt]
    have ha_ge : 2 * threshold n ε ≤ ((E_A ∩ A_t).card : ℝ) := le_of_not_gt ha_lt
    have hAt_bounds := hEA_good.2 ha_ge
    set a : ℝ := ((E_A ∩ A_t).card : ℝ)
    set s_est : ℝ := (1 - ε) * (a / (n_A : ℝ)) * (tr.E_rem.card : ℝ) + (tr.E'.card : ℝ)
    have hs_eq : s_est = (1 - ε) * (a / p_A) + (tr.E'.card : ℝ) := by
      have hnA_ne : (sampleBatchSize n ε : ℝ) ≠ 0 := (Nat.cast_pos.2 hnA_pos).ne'
      dsimp only [s_est, p_A, a, n_A]; field_simp [hErem_pos.ne', hnA_ne]
    have hE_card_sum : ((edgesBetween G S T).card : ℝ) = (tr.E'.card : ℝ) + (A_t.card : ℝ) := by
      have hAR : A_t ⊆ tr.E_rem := Finset.inter_subset_left
      have := Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hAR hdisj)
      rw [hpart] at this; exact_mod_cast this
    have hs_lo : ((1 - ε) / (1 + ε)) * ((edgesBetween G S T).card : ℝ) ≤ s_est := by
      rw [hs_eq, hE_card_sum]
      have h1 : (A_t.card : ℝ) ≤ (1 + ε) * a / p_A := hAt_bounds.2
      have h2 : ((1 - ε) / (1 + ε)) * (A_t.card : ℝ) ≤ (1 - ε) * (a / p_A) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 - ε) / (1 + ε) by positivity)
        have hc : (1 - ε) / (1 + ε) * ((1 + ε) * a / p_A) = (1 - ε) * (a / p_A) := by
          field_simp [h1p.ne', hpA_pos.ne']
        linarith
      have h3 : ((1 - ε) / (1 + ε)) * (tr.E'.card : ℝ) ≤ (tr.E'.card : ℝ) :=
        mul_le_of_le_one_left (Nat.cast_nonneg _) ((div_le_one h1p).2 (by linarith))
      linarith
    have ha_pos : 0 < a := by linarith
    have hs_pos : 0 < s_est := by
      rw [hs_eq]
      have : 0 < (1 - ε) * (a / p_A) := by positivity
      linarith [show (0 : ℝ) ≤ (tr.E'.card : ℝ) from Nat.cast_nonneg _]
    set p_raw : ℝ := (n : ℝ) * threshold n ε / ((1 - ε) * s_est)
    have hp_raw_pos : 0 < p_raw := div_pos (mul_pos hn_pos hxi_pos) (mul_pos h1ε hs_pos)
    by_cases hp : p_raw < 1 ∧ 0 ≤ p_raw
    · have hp' : (Fintype.card V : ℝ) * threshold (Fintype.card V) ε /
          ((1 - ε) * ((1 - ε) * (((E_A ∩ A_t).card : ℝ) /
            (sampleBatchSize (Fintype.card V) ε : ℝ)) * (st.E_rem.card : ℝ) +
            (st.E'.card : ℝ))) < 1 ∧
          0 ≤ (Fintype.card V : ℝ) * threshold (Fintype.card V) ε /
          ((1 - ε) * ((1 - ε) * (((E_A ∩ A_t).card : ℝ) /
            (sampleBatchSize (Fintype.card V) ε : ℝ)) * (st.E_rem.card : ℝ) +
            (st.E'.card : ℝ))) := hp
      rw [dite_eq_left hp']
      have hbr4 := singlePass_step_branch4_fail_le G hc hε0 hε1 hn2 htr_copy hnf_k hSne hTne
        hEA_sub hEA_card hEA_le_div hk1_mem hpA_lt hxi_ge30 ha_ge hAt_bounds.1 hAt_bounds.2 hp
      rw [PMF.map_bind]
      simp_rw [PMF.map_bind, PMF.map_comp, Function.comp_def]
      dsimp only [E'_1]
      simp only [hEA_rel_eq]
      exact hbr4
    · have hp' : ¬ ((Fintype.card V : ℝ) * threshold (Fintype.card V) ε /
          ((1 - ε) * ((1 - ε) * (((E_A ∩ A_t).card : ℝ) /
            (sampleBatchSize (Fintype.card V) ε : ℝ)) * (st.E_rem.card : ℝ) +
            (st.E'.card : ℝ))) < 1 ∧
          0 ≤ (Fintype.card V : ℝ) * threshold (Fintype.card V) ε /
          ((1 - ε) * ((1 - ε) * (((E_A ∩ A_t).card : ℝ) /
            (sampleBatchSize (Fintype.card V) ε : ℝ)) * (st.E_rem.card : ℝ) +
            (st.E'.card : ℝ)))) := hp
      rw [dite_eq_right hp', PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_pure_apply]
      have hp_ge1 : 1 ≤ p_raw := by
        by_contra hlt1
        exact hp ⟨lt_of_not_ge hlt1, hp_raw_pos.le⟩
      have hE_small : ((edgesBetween G S T).card : ℝ) ≤
          (1 + ε) * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by
        have h1 : (1 - ε) * s_est ≤ (n : ℝ) * threshold n ε :=
          (one_le_div (mul_pos h1ε hs_pos)).1 hp_ge1
        have h2 : (1 - ε) * ((edgesBetween G S T).card : ℝ) ≤ (1 + ε) * s_est := by
          have := (mul_le_mul_iff_left₀ h1p).2 hs_lo
          have hc : (1 - ε) / (1 + ε) * ((edgesBetween G S T).card : ℝ) * (1 + ε) =
              (1 - ε) * ((edgesBetween G S T).card : ℝ) := by
            rw [mul_right_comm, div_mul_cancel₀ _ h1p.ne']
          linarith
        rw [le_div_iff₀ (sq_pos_of_pos h1ε)]
        calc ((edgesBetween G S T).card : ℝ) * (1 - ε) ^ 2
            = (1 - ε) * ((1 - ε) * ((edgesBetween G S T).card : ℝ)) := by ring
          _ ≤ (1 - ε) * ((1 + ε) * s_est) := mul_le_mul_of_nonneg_left h2 h1ε.le
          _ = (1 + ε) * ((1 - ε) * s_est) := by ring
          _ ≤ (1 + ε) * ((n : ℝ) * threshold n ε) := mul_le_mul_of_nonneg_left h1 h1p.le
          _ = (1 + ε) * (n : ℝ) * threshold n ε := by ring
      have hAt_le_E : (A_t.card : ℝ) ≤ ((edgesBetween G S T).card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      have hpeak_ok : ((tr.E'.card + E_A.card +
          (tr.E_rem.filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ T).card : ℕ) : ℝ) ≤
          2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
        rw [hEadd_eq]
        have h1ple : (1 + ε) * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 ≤
            4 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg (1 - ε))
          have h14 : 1 + ε ≤ 4 := by linarith only [hε1]
          calc (1 + ε) * (n : ℝ) * threshold n ε
              = (1 + ε) * ((n : ℝ) * threshold n ε) := by ring
            _ ≤ 4 * ((n : ℝ) * threshold n ε) :=
                mul_le_mul_of_nonneg_right h14 (mul_nonneg hn_pos.le hxi_pos.le)
            _ = 4 * (n : ℝ) * threshold n ε := by ring
        have hadd6 : 2 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 +
            4 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 =
            6 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by ring
        have hsum : (tr.E'.card : ℝ) + (E_A.card : ℝ) + (A_t.card : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) * (6 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) := by
          rw [Nat.cast_add, Nat.cast_one]
          linarith only [hE'k, hEA_le_div, hAt_le_E, hE_small, h1ple, hadd6]
        rw [Nat.cast_add, Nat.cast_add]
        exact hsum.trans hk1_mem
      have hgood' := goodSinglePassTrace_extend_absorb G htr_copy E_A.card hpeak_ok
      rw [ite_eq_right
          (by simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_not]; exact hgood'),
        ENNReal.toReal_zero]
      exact hq_step

/-- Core inductive failure-probability bound for Algorithm 4 (`alg:random`): for every `n ≥ 2`,
`ε ∈ (0, 1)`, `c > 0`, and `k ≤ maxPeelSteps n ε`, the trace satisfies `GoodSinglePassTrace`
except with probability at most `0` (for `n ≤ 30`) or `k · (3 / n^6)` (for `n ≥ 31`). -/
private theorem singlePass_trace_good_fail_le (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V) :
    let n := Fintype.card V
    let perStep : ℝ := if n ≤ 30 then 0 else 3 / (n : ℝ) ^ 6
    ∀ k ≤ maxPeelSteps n ε,
      ((singlePassTraceRunPMF G c ε k).toOuterMeasure
        {tr | ¬ GoodSinglePassTrace G c ε k tr}).toReal ≤ (k : ℝ) * perStep := by
  intro n perStep k hk_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have h1ε : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hlog_ge : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hxi_ge30 : 30 ≤ threshold n ε := by
    rw [threshold_eq]
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith
    have hdiv : 60 * Real.log (n : ℝ) ≤ 60 * Real.log (n : ℝ) / ε ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hε0)).2 (by nlinarith)
    linarith
  have hxi_pos : 0 < threshold n ε := by linarith
  have hper_nn : 0 ≤ perStep := by
    dsimp only [perStep]; split_ifs <;> positivity
  have hK_le : (maxPeelSteps n ε : ℝ) ≤ 6 * Real.log (n : ℝ) / ε :=
    maxPeelSteps_le_six_log_div hn2 hε0 hε1.le
  have hstep_mem_eq : 6 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 =
      360 * (n : ℝ) * Real.log (n : ℝ) / (ε ^ 2 * (1 - ε) ^ 2) := by
    rw [threshold_eq]; field_simp [hε0.ne', h1ε.ne']; ring
  have hK_mem : (maxPeelSteps n ε : ℝ) * (6 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) ≤
      2160 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
    rw [hstep_mem_eq]
    calc (maxPeelSteps n ε : ℝ) *
          (360 * (n : ℝ) * Real.log (n : ℝ) / (ε ^ 2 * (1 - ε) ^ 2))
        ≤ (6 * Real.log (n : ℝ) / ε) *
            (360 * (n : ℝ) * Real.log (n : ℝ) / (ε ^ 2 * (1 - ε) ^ 2)) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = 2160 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
          field_simp [hε0.ne', h1ε.ne']; ring
  have htail_mem : (tailThresh n ε : ℝ) ≤
      600 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
    have h5 := tailThresh_le_five_mul hn2 hε0 hε1
    have h2log : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
    have h1m : 1 - ε ≤ 1 := by linarith
    calc (tailThresh n ε : ℝ)
        ≤ 5 * ((n : ℝ) * threshold n ε) / (ε * (1 - ε)) := h5
      _ = 300 * (n : ℝ) * Real.log (n : ℝ) / (ε ^ 3 * (1 - ε)) := by
          rw [threshold_eq]; field_simp [hε0.ne', h1ε.ne']; ring
      _ ≤ 300 * (n : ℝ) * Real.log (n : ℝ) * (2 * Real.log (n : ℝ)) /
            (ε ^ 3 * (1 - ε) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : 300 * (n : ℝ) * Real.log (n : ℝ) * (ε ^ 3 * (1 - ε) ^ 2) ≤
              300 * (n : ℝ) * Real.log (n : ℝ) * (2 * Real.log (n : ℝ)) *
                (ε ^ 3 * (1 - ε)) := by
            have hnn : 0 ≤ 300 * (n : ℝ) * Real.log (n : ℝ) * (ε ^ 3 * (1 - ε)) := by positivity
            have hcmp : 1 - ε ≤ 2 * Real.log (n : ℝ) := by linarith
            calc 300 * (n : ℝ) * Real.log (n : ℝ) * (ε ^ 3 * (1 - ε) ^ 2)
                = 300 * (n : ℝ) * Real.log (n : ℝ) * (ε ^ 3 * (1 - ε)) * (1 - ε) := by ring
              _ ≤ 300 * (n : ℝ) * Real.log (n : ℝ) * (ε ^ 3 * (1 - ε)) *
                    (2 * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hcmp hnn
              _ = 300 * (n : ℝ) * Real.log (n : ℝ) * (2 * Real.log (n : ℝ)) *
                    (ε ^ 3 * (1 - ε)) := by ring
          linarith
      _ = 600 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by ring
  induction k with
  | zero =>
    have hgood0 : GoodSinglePassTrace G c ε 0 (singlePassTraceInit G) := by
      refine ⟨rfl, rfl, rfl, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
        fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
        fun _ h ↦ (Nat.not_lt_zero _ h).elim,
        Finset.empty_subset _, Finset.Subset.refl _, Finset.disjoint_empty_left _, ?_,
        le_rfl, density_nonneg G _ _, (fun h ↦ by cases h),
        fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
        (fun _ ↦ by simp),
        by simp only [singlePassTraceInit_peakEdges, Nat.cast_zero]; positivity⟩
      simp only [singlePassTraceInit_E', singlePassTraceInit_E_rem, singlePassTraceInit_histS,
        singlePassTraceInit_histT, Finset.empty_union]
      exact Finset.inter_eq_right.2 (edgesBetween_subset_edgeFinset G _ _)
    rw [singlePassTraceRunPMF_zero, PMF.toOuterMeasure_pure_apply,
      ite_eq_right (by simp only [Set.mem_ofPred_eq, not_not]; exact hgood0),
      ENNReal.toReal_zero, Nat.cast_zero, zero_mul]
  | succ k ih =>
    have hk_lt : k < maxPeelSteps n ε := Nat.lt_of_succ_le hk_le
    have ih' := ih hk_lt.le
    rw [singlePassTraceRunPMF_succ]
    have hbind := toOuterMeasure_bind_failure_toReal_le (singlePassTraceRunPMF G c ε k)
      (singlePassTraceStepPMF c ε) {tr | GoodSinglePassTrace G c ε k tr}
      {tr | ¬ GoodSinglePassTrace G c ε (k + 1) tr} hper_nn ?_
    · have hcompl : {tr : SinglePassTrace V | GoodSinglePassTrace G c ε k tr}ᶜ =
          {tr | ¬ GoodSinglePassTrace G c ε k tr} := rfl
      rw [hcompl] at hbind
      calc ((singlePassTraceRunPMF G c ε k |>.bind (singlePassTraceStepPMF c ε)).toOuterMeasure
              {tr | ¬ GoodSinglePassTrace G c ε (k + 1) tr}).toReal
          ≤ ((singlePassTraceRunPMF G c ε k).toOuterMeasure
              {tr | ¬ GoodSinglePassTrace G c ε k tr}).toReal + perStep := hbind
        _ ≤ (k : ℝ) * perStep + perStep := add_le_add_left ih' perStep
        _ = ((k + 1 : ℕ) : ℝ) * perStep := by push_cast; ring
    · intro tr _ htr
      have htr_copy := htr
      rcases htr with ⟨hstep, _, _, _, _, _, _, _, hEremsub, _, _, _, _, _, _, _, hE'card, _⟩
      set S := tr.histS k
      set T := tr.histT k
      have htoS : tr.toState.S = S := by simp [hstep, S]
      have htoT : tr.toState.T = T := by simp [hstep, T]
      have htoH : tr.toState.halted = tr.haltedAt k := by simp [hstep]
      rw [singlePassTraceStepPMF_eq_map]
      by_cases hhalt : tr.toState.halted ∨ tr.toState.S = ∅ ∨ tr.toState.T = ∅
      · rw [algRandomStepPMF_of_halted_or_empty c ε hhalt, PMF.toOuterMeasure_map_apply,
          PMF.toOuterMeasure_pure_apply]
        have hgood' := goodSinglePassTrace_extend_halt G htr_copy hhalt
        rw [ite_eq_right
          (by simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_not]; exact hgood'),
          ENNReal.toReal_zero]
        exact hper_nn
      · have hnf_k : tr.haltedAt k = false := by
          have : ¬ tr.toState.halted = true := fun h ↦ hhalt (Or.inl h)
          rw [htoH] at this; exact Bool.eq_false_iff.2 this
        have hSne : S.Nonempty :=
          Finset.nonempty_iff_ne_empty.2 (fun h ↦ hhalt (Or.inr (Or.inl (htoS.trans h))))
        have hTne : T.Nonempty :=
          Finset.nonempty_iff_ne_empty.2 (fun h ↦ hhalt (Or.inr (Or.inr (htoT.trans h))))
        have hE'k : (tr.E'.card : ℝ) ≤ (k : ℝ) * (6 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) :=
          hE'card hnf_k
        have hE'k_le : (tr.E'.card : ℝ) ≤
            2160 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
          have hk_cast : (k : ℝ) ≤ (maxPeelSteps n ε : ℝ) := by exact_mod_cast hk_lt.le
          exact hE'k.trans ((mul_le_mul_of_nonneg_right hk_cast (by positivity)).trans hK_mem)
        by_cases hsmall : tr.toState.E_rem.card ≤ tailThresh n ε
        · rw [algRandomStepPMF_of_le_tailThresh c ε hhalt hsmall, PMF.toOuterMeasure_map_apply,
            PMF.toOuterMeasure_pure_apply]
          have hadd_le : ((tr.E_rem.filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ T).card : ℝ) ≤
              (tailThresh n ε : ℝ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans hsmall
          have hpeak_ok : ((tr.E'.card + 0 +
              (tr.E_rem.filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ T).card : ℕ) : ℝ) ≤
              2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
            push_cast
            have hnum : (2160 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) +
                600 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) ≤
                2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
              have hnn : 0 ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
                positivity
              have h1 : 2160 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) +
                  600 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) =
                  2760 * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2)) := by ring
              have h2 : 2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) =
                  2800 * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2)) := by ring
              linarith
            linarith
          have hgood' := goodSinglePassTrace_extend_absorb G htr_copy 0 hpeak_ok
          rw [ite_eq_right
            (by simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_not]; exact hgood'),
            ENNReal.toReal_zero]
          exact hper_nn
        · rw [algRandomStepPMF_of_gt_tailThresh c ε hhalt hsmall]
          have hn31 : 31 ≤ n := by
            by_contra hlt31
            have hle30 : n ≤ 30 := by omega
            have hcard_le : tr.toState.E_rem.card ≤ tailThresh n ε :=
              (Finset.card_le_card hEremsub).trans ((card_edgeFinset_le_sq G).trans
                (sq_le_tailThresh_of_le_thirty (by omega) hle30 hε0 hε1))
            exact hsmall hcard_le
          have hper_eq : perStep = 3 / (n : ℝ) ^ 6 := by
            dsimp only [perStep]; rw [ite_eq_right (by omega : ¬ n ≤ 30)]
          rw [hper_eq, PMF.map_bind]
          set n_A := sampleBatchSize n ε
          have hnA_pos : 0 < n_A := sampleBatchSize_pos n ε
          have hnA_le : n_A ≤ tr.toState.E_rem.card :=
            (sampleBatchSize_le_tailThresh n ε).trans (le_of_not_ge hsmall)
          set A_t := tr.E_rem ∩ edgesBetween G S T
          have hAR : A_t ⊆ tr.E_rem := Finset.inter_subset_left
          set p_A : ℝ := (n_A : ℝ) / (tr.E_rem.card : ℝ)
          have hErem_gt : (tailThresh n ε : ℝ) < (tr.E_rem.card : ℝ) := by
            exact_mod_cast lt_of_not_ge hsmall
          have hErem_pos : (0 : ℝ) < (tr.E_rem.card : ℝ) :=
            Nat.cast_pos.2 (hnA_pos.trans_le hnA_le)
          have hpA_lt : p_A < ε * (1 - ε) / 2 := by
            have h2le : 2 * (n_A : ℝ) / (ε * (1 - ε)) ≤ (tailThresh n ε : ℝ) :=
              two_mul_sampleBatchSize_div_le_tailThresh n ε
            have hden : 0 < ε * (1 - ε) := mul_pos hε0 h1ε
            have h1 : 2 * (n_A : ℝ) < (tr.E_rem.card : ℝ) * (ε * (1 - ε)) := by
              have := (div_lt_iff₀ hden).1 (h2le.trans_lt hErem_gt); linarith
            rw [div_lt_iff₀ hErem_pos]
            linarith
          let GoodEA : Set (Finset (V × V)) :=
            {E_A | (((E_A ∩ A_t).card : ℝ) < 2 * threshold n ε →
                (A_t.card : ℝ) ≤ 2 * (1 + ε) * threshold n ε / p_A) ∧
              (2 * threshold n ε ≤ ((E_A ∩ A_t).card : ℝ) →
                (1 - ε) * ((E_A ∩ A_t).card : ℝ) / p_A ≤ (A_t.card : ℝ) ∧
                (A_t.card : ℝ) ≤ (1 + ε) * ((E_A ∩ A_t).card : ℝ) / p_A)}
          have hEA_fail : ((uniformSubsetPMF tr.E_rem n_A hnA_le).toOuterMeasure GoodEAᶜ).toReal ≤
              3 / (n : ℝ) ^ 7 := by
            let B1 : Set (Finset (V × V)) :=
              {E_A | ((E_A ∩ A_t).card : ℝ) < 2 * threshold n ε ∧
                2 * (1 + ε) * threshold n ε / p_A < (A_t.card : ℝ)}
            let B2 : Set (Finset (V × V)) :=
              {E_A | 2 * threshold n ε ≤ ((E_A ∩ A_t).card : ℝ) ∧
                ((A_t.card : ℝ) < (1 - ε) * ((E_A ∩ A_t).card : ℝ) / p_A ∨
                  (1 + ε) * ((E_A ∩ A_t).card : ℝ) / p_A < (A_t.card : ℝ))}
            have hcov : ∀ E_A ∈ (uniformSubsetPMF tr.E_rem n_A hnA_le).support,
                E_A ∈ GoodEAᶜ → E_A ∈ B1 ∪ B2 := by
              intro E_A _ hbad
              by_cases hlt : ((E_A ∩ A_t).card : ℝ) < 2 * threshold n ε
              · left; refine ⟨hlt, ?_⟩
                by_contra hle; push Not at hle
                exact hbad ⟨fun _ ↦ hle, fun hge ↦ absurd hlt (not_lt.2 hge)⟩
              · right; refine ⟨le_of_not_gt hlt, ?_⟩
                by_contra hok; push Not at hok
                exact hbad ⟨fun h ↦ absurd h hlt, fun _ ↦ hok⟩
            have h1 := uniformSubset_inter_small_fail_le hAR hnA_pos hnA_le hn2 hε0 hε1
            have h2 := uniformSubset_inter_large_fail_le hAR hnA_pos hnA_le hn2 hε0 hε1
            dsimp only at h1 h2
            have hmono := toOuterMeasure_toReal_le_of_support_subset _ hcov
            have hunion :=
              toOuterMeasure_union_toReal_le (uniformSubsetPMF tr.E_rem n_A hnA_le) B1 B2
            have hadd : (1 : ℝ) / (n : ℝ) ^ 7 + 2 / (n : ℝ) ^ 7 = 3 / (n : ℝ) ^ 7 := by ring
            have hB1 : ((uniformSubsetPMF tr.E_rem n_A hnA_le).toOuterMeasure B1).toReal ≤
                1 / (n : ℝ) ^ 7 := h1
            have hB2 : ((uniformSubsetPMF tr.E_rem n_A hnA_le).toOuterMeasure B2).toReal ≤
                2 / (n : ℝ) ^ 7 := h2
            linarith
          have hq_step : (0 : ℝ) ≤ 2 / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 7 := by positivity
          have hsum_le : 3 / (n : ℝ) ^ 7 + (2 / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 7) ≤
              3 / (n : ℝ) ^ 6 := by
            have h4n : 4 / (n : ℝ) ^ 7 ≤ 1 / (n : ℝ) ^ 6 := by
              rw [div_le_div_iff₀ (pow_pos hn_pos 7) (pow_pos hn_pos 6)]
              have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
              calc 4 * (n : ℝ) ^ 6 ≤ (n : ℝ) * (n : ℝ) ^ 6 :=
                    mul_le_mul_of_nonneg_right hn4 (by positivity)
                _ = 1 * (n : ℝ) ^ 7 := by ring
            have hadd : (3 : ℝ) / (n : ℝ) ^ 7 + (2 / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 7) =
                2 / (n : ℝ) ^ 6 + 4 / (n : ℝ) ^ 7 := by ring
            have h21 : (2 : ℝ) / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 6 = 3 / (n : ℝ) ^ 6 := by ring
            linarith
          have hEA_fail' : ((uniformSubsetPMF tr.toState.E_rem n_A hnA_le).toOuterMeasure
              GoodEAᶜ).toReal ≤ 3 / (n : ℝ) ^ 7 := hEA_fail
          refine (toOuterMeasure_bind_failure_toReal_le
            (uniformSubsetPMF tr.toState.E_rem n_A hnA_le) _ GoodEA
            {tr' | ¬ GoodSinglePassTrace G c ε (k + 1) tr'} hq_step ?_).trans (by linarith)
          · intro E_A hEA_supp hEA_good
            rcases (mem_support_uniformSubsetPMF _).1 hEA_supp with ⟨hEA_sub, hEA_card⟩
            have hk1_mem : ((k + 1 : ℕ) : ℝ) * (6 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) ≤
                2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
              have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (maxPeelSteps n ε : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt hk_lt
              have h1 := (mul_le_mul_of_nonneg_right hk1_le (by positivity)).trans hK_mem
              have h2160 : (2160 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) ≤
                  2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) := by
                have hnn : 0 ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by positivity
                exact div_le_div_of_nonneg_right (by
                  calc 2160 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2
                      = 2160 * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by ring
                    _ ≤ 2800 * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) :=
                        mul_le_mul_of_nonneg_right (by norm_num) hnn
                    _ = 2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring) (by positivity)
              exact h1.trans h2160
            exact singlePass_step_goodEA_fail_le G hc hε0 hε1 hn2 htr_copy hnf_k hSne hTne
              hxi_ge30 hk1_mem hEA_sub hEA_card hpA_lt hEA_good


/-- Joint high-probability guarantee for a single run of Algorithm 4 (`alg:random`):
for every `n = |V| ≥ 2`, `ε ∈ (0, 1)`, `c > 0`, and `δ ≥ 1`, with failure probability at most
`0` (for `n ≤ 30`) or `9 log_{1+ε} n / n^6` (for `n ≥ 31`), the output state `st` simultaneously
satisfies:
1. peak stored edge count `≤ 2800 n (log n)² / (ε³ (1 - ε)²)`;
2. `0 ≤ st.bestEst ≤ density G st.bestS st.bestT`;
3. every nonempty `(St, Tt)` with `c / δ ≤ |St| / |Tt| ≤ δ c` satisfies
   `density G St Tt ≤ 2 ((1 + ε)⁵ / (1 - ε)³) √δ · st.bestEst`. -/
theorem singlePass_joint_guarantee (G : Digraph V) [DecidableRel G.Adj]
    {c ε δ : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 1 ≤ δ)
    (hn2 : 2 ≤ Fintype.card V) :
    let n := Fintype.card V
    ((algRandomPMF G c ε).toOuterMeasure
      {st | ¬ (
        (st.peakEdges : ℝ) ≤
          2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) ∧
        0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
        ∀ {St Tt : Finset V}, St.Nonempty → Tt.Nonempty →
          c / δ ≤ (St.card : ℝ) / (Tt.card : ℝ) → (St.card : ℝ) / (Tt.card : ℝ) ≤ δ * c →
          density G St Tt ≤ 2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt δ * st.bestEst)}).toReal ≤
      if n ≤ 30 then 0 else 9 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6 := by
  intro n
  rw [algRandomPMF_eq_run]
  rw [← singlePassTraceRunPMF_map_toState G c ε (maxPeelSteps n ε), PMF.toOuterMeasure_map_apply]
  have hsub : ∀ tr ∈ (singlePassTraceRunPMF G c ε (maxPeelSteps n ε)).support,
      tr ∈ SinglePassTrace.toState ⁻¹' {st | ¬ (
        (st.peakEdges : ℝ) ≤
          2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) ∧
        0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
        ∀ {St Tt : Finset V}, St.Nonempty → Tt.Nonempty →
          c / δ ≤ (St.card : ℝ) / (Tt.card : ℝ) → (St.card : ℝ) / (Tt.card : ℝ) ≤ δ * c →
          density G St Tt ≤ 2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt δ * st.bestEst)} →
      tr ∈ {tr | ¬ GoodSinglePassTrace G c ε (maxPeelSteps n ε) tr} := by
    intro tr _ hbad hgood
    exact hbad (goodSinglePassTrace_implies_bounds G hc hε0 hε1 hδ hgood)
  exact (toOuterMeasure_toReal_le_of_support_subset _ hsub).trans
    ((singlePass_trace_good_fail_le G hc hε0 hε1 hn2 (maxPeelSteps n ε) le_rfl).trans
      (singlePass_fail_le_div_pow6 hn2 hε0 hε1))

/-- **Lemma 4.7 (`newmem`, `main.tex:580-608`)**:
Algorithm 4 (`alg:random`) uses at most `2800 n (log n)² / (ε³ (1 - ε)²)` edges of memory with
probability at least `1 - log_{1+ε} n / n⁴` (for every `n = |V| ≥ 2`, `ε ∈ (0, 1)`, `c > 0`). -/
theorem lemma_newmem (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V) :
    let n := Fintype.card V
    1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 ≤
      ((algRandomPMF G c ε).toOuterMeasure
        {st | (st.peakEdges : ℝ) ≤
          2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2)}).toReal := by
  intro n
  have hlogb_nn : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
    Real.logb_nonneg (by linarith) (by exact_mod_cast (by omega : 1 ≤ n))
  have hjoint := singlePass_joint_guarantee G hc hε0 hε1 le_rfl hn2
  dsimp only at hjoint
  have hfail_le : ((algRandomPMF G c ε).toOuterMeasure
      {st | (st.peakEdges : ℝ) ≤
        2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2)}ᶜ).toReal ≤
      Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 := by
    have hsub_fail : ∀ st ∈ (algRandomPMF G c ε).support,
        st ∈ {st | (st.peakEdges : ℝ) ≤
          2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2)}ᶜ →
        st ∈ {st | ¬ (
          (st.peakEdges : ℝ) ≤
            2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) ∧
          0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
          ∀ {St Tt : Finset V}, St.Nonempty → Tt.Nonempty →
            c / 1 ≤ (St.card : ℝ) / (Tt.card : ℝ) → (St.card : ℝ) / (Tt.card : ℝ) ≤ 1 * c →
            density G St Tt ≤
              2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt 1 * st.bestEst)} :=
      fun _ _ hbad hok ↦ hbad hok.1
    have hmono := toOuterMeasure_toReal_le_of_support_subset (algRandomPMF G c ε) hsub_fail
    refine (hmono.trans hjoint).trans ?_
    by_cases hn30 : n ≤ 30
    · rw [ite_eq_left hn30]; positivity
    · rw [ite_eq_right hn30]
      have hn31 : (31 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 31 ≤ n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      rw [div_le_div_iff₀ (pow_pos hn_pos 6) (pow_pos hn_pos 4)]
      have h9 : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hpow : (n : ℝ) ^ 6 = (n : ℝ) ^ 4 * (n : ℝ) ^ 2 := by ring
      rw [hpow]
      dsimp only [n] at hlogb_nn h9 hn_pos ⊢
      calc 9 * Real.logb (1 + ε) (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 4
          = Real.logb (1 + ε) (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 4 * 9 := by ring
        _ ≤ Real.logb (1 + ε) (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 4 *
              (Fintype.card V : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left h9 (by positivity)
        _ = Real.logb (1 + ε) (Fintype.card V : ℝ) *
              ((Fintype.card V : ℝ) ^ 4 * (Fintype.card V : ℝ) ^ 2) := by ring
  exact one_sub_le_toOuterMeasure_toReal _ (fun _ _ h ↦ h) hfail_le

/-- Uniform-constant corollary of **Lemma 4.7 (`newmem`, `main.tex:582, 593`)** for `ε ≤ 9/10`:
Algorithm 4 stores at most `280000 n (log n)² / ε³` edges (`O(n log² n / ε³)`) with probability
at least `1 - log_{1+ε} n / n⁴`. -/
theorem lemma_newmem_uniform (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε9 : ε ≤ 9 / 10) (hn2 : 2 ≤ Fintype.card V) :
    let n := Fintype.card V
    1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 ≤
      ((algRandomPMF G c ε).toOuterMeasure
        {st | (st.peakEdges : ℝ) ≤
          280000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3}).toReal := by
  intro n
  have hε1 : ε < 1 := by linarith
  have hbase := lemma_newmem G hc hε0 hε1 hn2
  have hsub : ∀ st ∈ (algRandomPMF G c ε).support,
      st ∈ {st | (st.peakEdges : ℝ) ≤
        2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2)} →
      st ∈ {st | (st.peakEdges : ℝ) ≤
        280000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3} := by
    intro st _ hst
    change (st.peakEdges : ℝ) ≤
      2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) at hst
    change (st.peakEdges : ℝ) ≤ 280000 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3
    have h1ε : (1 : ℝ) / 10 ≤ 1 - ε := by linarith
    have hsq : (1 : ℝ) / 100 ≤ (1 - ε) ^ 2 := by nlinarith
    have hden_pos : 0 < ε ^ 3 * (1 - ε) ^ 2 := by positivity
    refine hst.trans ?_
    rw [div_le_div_iff₀ hden_pos (pow_pos hε0 3)]
    have hnn : 0 ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ 2 * ε ^ 3 := by positivity
    nlinarith
  exact hbase.trans (toOuterMeasure_toReal_le_of_support_subset _ hsub)

/-- Helper: on a 1-vertex graph (`|V| = 1`), `algRandomPMF G c ε` absorbs all `≤ 1` edges on
step 0 deterministically and outputs an exact densest subgraph with probability `1`. -/
private theorem algRandomPMF_card_one_exact (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hn1 : Fintype.card V = 1) :
    ∀ st ∈ (algRandomPMF G c ε).support,
      0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
      maxDensity G ≤ st.bestEst ∧ st.peakEdges ≤ 1 := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hK1 : maxPeelSteps (Fintype.card V) ε = 1 := by
    rw [hn1, maxPeelSteps_one]
  have hE1 : (edgeFinset G).card ≤ 1 := by
    have := card_edgeFinset_le_sq G; rw [hn1] at this; simpa using this
  have hsmall : (edgeFinset G).card ≤ tailThresh (Fintype.card V) ε :=
    hE1.trans (by rw [hn1]; exact sq_le_tailThresh_of_le_thirty le_rfl (by omega) hε0 hε1)
  have hstep1 : algRandomPMF G c ε = PMF.pure (algRandomAbsorb (singlePassInit G) 0) := by
    rw [algRandomPMF_eq_run, hK1, algRandomRunPMF_succ, algRandomRunPMF_zero, PMF.pure_bind]
    have hnh : ¬ ((singlePassInit G).halted ∨ (singlePassInit G).S = ∅ ∨
        (singlePassInit G).T = ∅) := by
      simp [Finset.univ_nonempty.ne_empty]
    exact algRandomStepPMF_of_le_tailThresh c ε hnh (by simpa using hsmall)
  intro st hst
  rw [hstep1, PMF.mem_support_pure_iff] at hst
  subst hst
  have hEadd : ((edgeFinset G).filter fun e ↦ e.1 ∈ (Finset.univ : Finset V) ∧
      e.2 ∈ (Finset.univ : Finset V)) = edgeFinset G := by
    ext e; simp
  have hdens : ∀ X Y : Finset V, density (digraphOfEdges (edgeFinset G)) X Y = density G X Y := by
    intro X Y; rw [density_eq_div, density_eq_div]
    have hc : (edgesBetween (digraphOfEdges (edgeFinset G)) X Y).card =
        (edgesBetween G X Y).card := by
      congr 1; ext ⟨u, v⟩; simp [mem_edgesBetween, digraphOfEdges_adj, mem_edgeFinset]
    rw [hc]
  set sol := bestSubgraphWithin (digraphOfEdges (edgeFinset G)) Finset.univ Finset.univ
  have hsol := bestSubgraphWithin_spec (digraphOfEdges (edgeFinset G)) Finset.univ Finset.univ
  have hmax : maxDensityWithin (digraphOfEdges (edgeFinset G)) Finset.univ Finset.univ =
      maxDensity G := by
    have h1 : maxDensityWithin (digraphOfEdges (edgeFinset G)) Finset.univ Finset.univ ≤
        maxDensity G := by
      rw [← hsol.2.2, hdens]; exact density_le_maxDensity G sol.1 sol.2
    have h2 : maxDensity G ≤
        maxDensityWithin (digraphOfEdges (edgeFinset G)) Finset.univ Finset.univ := by
      obtain ⟨A, B, hAB⟩ := exists_isDensestSubgraph G
      rw [← hAB.density_eq_maxDensity, ← hdens]
      exact density_le_maxDensityWithin (G := digraphOfEdges (edgeFinset G))
        (Finset.subset_univ A) (Finset.subset_univ B)
    exact le_antisymm h1 h2
  have hd_nn : 0 ≤ density (digraphOfEdges (edgeFinset G)) sol.1 sol.2 := density_nonneg _ _ _
  have hd_eq : density (digraphOfEdges (edgeFinset G)) sol.1 sol.2 = maxDensity G :=
    hsol.2.2.trans hmax
  obtain ⟨hbestS, hbestT, hbestEst⟩ := algRandomAbsorb_best_eq (singlePassInit G) 0
  have hpeak_eq := algRandomAbsorb_peakEdges (singlePassInit G) 0
  simp only [singlePassInit_S, singlePassInit_T, singlePassInit_E', singlePassInit_E_rem,
    singlePassInit_bestS, singlePassInit_bestT, singlePassInit_bestEst, singlePassInit_peakEdges,
    hEadd, Finset.empty_union, Finset.card_empty, zero_add] at hbestS hbestT hbestEst hpeak_eq
  rw [hbestS, hbestT, hbestEst, hpeak_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · split_ifs with hgt <;> dsimp only <;> linarith
  · split_ifs with hgt <;> dsimp only
    · rw [hdens]
    · exact density_nonneg G _ _
  · split_ifs with hgt <;> dsimp only
    · exact hd_eq.ge
    · linarith
  · simpa using hE1

/-- **Direct Unrescaled Theorem 4.8 (`theorem:semi-streaming`, `main.tex:610-615`)**:
For every nonempty graph `G`, `ε ∈ (0, 1)`, `c > 0`, `δ ≥ 1`, and densest subgraph `(S*, T*)` with
aspect ratio `c / δ ≤ |S*| / |T*| ≤ δ c`, Algorithm 4 (`algRandomPMF G c ε`) outputs a
`2 ((1 + ε)⁵ / (1 - ε)³) √δ`-approximate directed densest subgraph with probability at least
`1 - log_{1+ε} n / n⁴`. -/
theorem theorem_semi_streaming_unrescaled [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    {c ε δ : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 1 ≤ δ)
    {Sopt Topt : Finset V} (hopt : IsDensestSubgraph G Sopt Topt)
    (hSopt : Sopt.Nonempty) (hTopt : Topt.Nonempty)
    (hc_lo : c / δ ≤ (Sopt.card : ℝ) / (Topt.card : ℝ))
    (hc_hi : (Sopt.card : ℝ) / (Topt.card : ℝ) ≤ δ * c) :
    let n := Fintype.card V
    1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 ≤
      ((algRandomPMF G c ε).toOuterMeasure
        {st | IsApproxDensest G (2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt δ)
          st.bestS st.bestT}).toReal := by
  intro n
  have h1ε : 0 < 1 - ε := by linarith
  by_cases hn2 : 2 ≤ n
  · have hlogb_nn : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
      Real.logb_nonneg (by linarith) (by exact_mod_cast (by omega : 1 ≤ n))
    have hjoint := singlePass_joint_guarantee G hc hε0 hε1 hδ hn2
    dsimp only at hjoint
    have hfail_le : ((algRandomPMF G c ε).toOuterMeasure
        {st | IsApproxDensest G (2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt δ)
          st.bestS st.bestT}ᶜ).toReal ≤ Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 := by
      have hsub_fail : ∀ st ∈ (algRandomPMF G c ε).support,
          st ∈ {st | IsApproxDensest G (2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt δ)
            st.bestS st.bestT}ᶜ →
          st ∈ {st | ¬ (
            (st.peakEdges : ℝ) ≤
              2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε ^ 3 * (1 - ε) ^ 2) ∧
            0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
            ∀ {St Tt : Finset V}, St.Nonempty → Tt.Nonempty →
              c / δ ≤ (St.card : ℝ) / (Tt.card : ℝ) → (St.card : ℝ) / (Tt.card : ℝ) ≤ δ * c →
              density G St Tt ≤
                2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt δ * st.bestEst)} := by
        intro st _ hbad hok
        apply hbad
        change IsApproxDensest G (2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt δ) st.bestS st.bestT
        rw [isApproxDensest_iff]
        rw [← hopt.density_eq_maxDensity]
        have h1 := hok.2.2.2 hSopt hTopt hc_lo hc_hi
        have hfac_nn : 0 ≤ 2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt δ := by positivity
        exact h1.trans (mul_le_mul_of_nonneg_left hok.2.2.1 hfac_nn)
      have hmono := toOuterMeasure_toReal_le_of_support_subset (algRandomPMF G c ε) hsub_fail
      refine (hmono.trans hjoint).trans ?_
      by_cases hn30 : n ≤ 30
      · rw [ite_eq_left hn30]; positivity
      · rw [ite_eq_right hn30]
        have hn31 : (31 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 31 ≤ n)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
        rw [div_le_div_iff₀ (pow_pos hn_pos 6) (pow_pos hn_pos 4)]
        have h9 : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have hpow : (n : ℝ) ^ 6 = (n : ℝ) ^ 4 * (n : ℝ) ^ 2 := by ring
        rw [hpow]
        dsimp only [n] at hlogb_nn h9 hn_pos ⊢
        calc 9 * Real.logb (1 + ε) (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 4
            = Real.logb (1 + ε) (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 4 * 9 := by ring
          _ ≤ Real.logb (1 + ε) (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 4 *
                (Fintype.card V : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left h9 (by positivity)
          _ = Real.logb (1 + ε) (Fintype.card V : ℝ) *
                ((Fintype.card V : ℝ) ^ 4 * (Fintype.card V : ℝ) ^ 2) := by ring
    exact one_sub_le_toOuterMeasure_toReal _ (fun _ _ h ↦ h) hfail_le
  · have hn1 : n = 1 := by have := Fintype.card_pos (α := V); omega
    have hfail0 : ((algRandomPMF G c ε).toOuterMeasure
        {st | IsApproxDensest G (2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt δ)
          st.bestS st.bestT}ᶜ).toReal ≤ Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 4 := by
      have h0 : ((algRandomPMF G c ε).toOuterMeasure
          {st | IsApproxDensest G (2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt δ)
            st.bestS st.bestT}ᶜ).toReal = 0 := by
        have hempty : ∀ st ∈ (algRandomPMF G c ε).support,
            st ∉ {st | IsApproxDensest G (2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt δ)
              st.bestS st.bestT}ᶜ := by
          intro st hst hnot
          apply hnot
          change IsApproxDensest G (2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt δ) st.bestS st.bestT
          rcases algRandomPMF_card_one_exact G hε0 hε1 hn1 st hst with ⟨h0, hle, hmax, _⟩
          rw [isApproxDensest_iff]
          have hfac : 1 ≤ 2 * ((1 + ε) ^ 5 / (1 - ε) ^ 3) * Real.sqrt δ := by
            have h1 : (1 - ε) ^ 3 ≤ 1 := pow_le_one₀ h1ε.le (by linarith)
            have h2 : 1 ≤ (1 + ε) ^ 5 := one_le_pow₀ (by linarith)
            have h3 : 1 ≤ (1 + ε) ^ 5 / (1 - ε) ^ 3 :=
              (one_le_div (pow_pos h1ε 3)).2 (by linarith)
            have h4 : 1 ≤ Real.sqrt δ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ
            nlinarith
          have hdn : 0 ≤ density G st.bestS st.bestT := h0.trans hle
          nlinarith
        have hzero : (algRandomPMF G c ε).toOuterMeasure _ = 0 :=
          (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 hempty)
        rw [hzero, ENNReal.toReal_zero]
      rw [h0, hn1]; simp [Real.logb]
    exact one_sub_le_toOuterMeasure_toReal _ (fun _ _ h ↦ h) hfail0

/-- **Theorem 4.8 (`theorem:semi-streaming`, `main.tex:610-615`)**:
For every nonempty directed graph `G`, `ε ∈ (0, 1)`, and exact optimal aspect ratio
`c = |S*| / |T*|`, running Algorithm 4 (`algRandomPMF G c (ε / 12)`) outputs a
`2 (1 + ε)`-approximate directed densest subgraph with probability at least
`1 - log_{1+ε} n / n²` (in fact `≥ 1 - log_{1+ε} n / n⁴`). -/
theorem theorem_semi_streaming [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Sopt Topt : Finset V} (hopt : IsDensestSubgraph G Sopt Topt)
    (hSopt : Sopt.Nonempty) (hTopt : Topt.Nonempty) :
    let n := Fintype.card V
    let c := (Sopt.card : ℝ) / (Topt.card : ℝ)
    1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 ≤
      ((algRandomPMF G c (ε / 12)).toOuterMeasure
        {st | IsApproxDensest G (2 * (1 + ε)) st.bestS st.bestT}).toReal := by
  intro n c
  have hε'0 : 0 < ε / 12 := by linarith
  have hε'1 : ε / 12 < 1 := by linarith
  have hc : 0 < c := div_pos (Nat.cast_pos.2 hSopt.card_pos) (Nat.cast_pos.2 hTopt.card_pos)
  have hfac := singlePass_rescale_factor_le hε0 hε1
  by_cases hn2 : 2 ≤ n
  · have hjoint := singlePass_joint_guarantee G hc hε'0 hε'1 le_rfl hn2
    dsimp only at hjoint
    have hfail_le : ((algRandomPMF G c (ε / 12)).toOuterMeasure
        {st | IsApproxDensest G (2 * (1 + ε)) st.bestS st.bestT}ᶜ).toReal ≤
        Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 := by
      have hsub_fail : ∀ st ∈ (algRandomPMF G c (ε / 12)).support,
          st ∈ {st | IsApproxDensest G (2 * (1 + ε)) st.bestS st.bestT}ᶜ →
          st ∈ {st | ¬ (
            (st.peakEdges : ℝ) ≤
              2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ((ε / 12) ^ 3 * (1 - ε / 12) ^ 2) ∧
            0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
            ∀ {St Tt : Finset V}, St.Nonempty → Tt.Nonempty →
              c / 1 ≤ (St.card : ℝ) / (Tt.card : ℝ) → (St.card : ℝ) / (Tt.card : ℝ) ≤ 1 * c →
              density G St Tt ≤
                2 * ((1 + ε / 12) ^ 5 / (1 - ε / 12) ^ 3) * Real.sqrt 1 * st.bestEst)} := by
        intro st _ hbad hok
        apply hbad
        change IsApproxDensest G (2 * (1 + ε)) st.bestS st.bestT
        rw [isApproxDensest_iff]
        rw [← hopt.density_eq_maxDensity]
        have h1 := hok.2.2.2 hSopt hTopt (by simp [c]) (by simp [c])
        simp only [Real.sqrt_one, mul_one] at h1
        have h2 : 2 * ((1 + ε / 12) ^ 5 / (1 - ε / 12) ^ 3) * st.bestEst ≤
            2 * (1 + ε) * density G st.bestS st.bestT := by
          have hle1 : 2 * ((1 + ε / 12) ^ 5 / (1 - ε / 12) ^ 3) ≤ 2 * (1 + ε) := by linarith
          exact mul_le_mul hle1 hok.2.2.1 hok.2.1 (by positivity)
        exact h1.trans h2
      have hmono := toOuterMeasure_toReal_le_of_support_subset (algRandomPMF G c (ε / 12))
        hsub_fail
      refine (hmono.trans hjoint).trans ?_
      by_cases hn30 : n ≤ 30
      · rw [ite_eq_left hn30]
        have : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
          Real.logb_nonneg (by linarith) (by exact_mod_cast (by omega : 1 ≤ n))
        positivity
      · rw [ite_eq_right hn30]
        have hn31 : (31 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 31 ≤ n)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
        have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
        have hlog1 : Real.log (1 + ε) ≤ ε := by
          have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + ε); linarith
        have hlog12 : ε / 24 ≤ Real.log (1 + ε / 12) := by
          have := half_le_log_one_add hε'0.le hε'1.le; linarith
        have hlogb_cmp : Real.logb (1 + ε / 12) (n : ℝ) ≤ 24 * Real.logb (1 + ε) (n : ℝ) := by
          rw [Real.logb, Real.logb]
          have h1 : Real.log (n : ℝ) / Real.log (1 + ε / 12) ≤ Real.log (n : ℝ) / (ε / 24) :=
            div_le_div_of_nonneg_left hlogn (by positivity) hlog12
          have h2 : Real.log (n : ℝ) / ε ≤ Real.log (n : ℝ) / Real.log (1 + ε) :=
            div_le_div_of_nonneg_left hlogn (Real.log_pos (by linarith)) hlog1
          have heq : Real.log (n : ℝ) / (ε / 24) = 24 * (Real.log (n : ℝ) / ε) := by ring
          linarith
        have h216 : 9 * Real.logb (1 + ε / 12) (n : ℝ) ≤ 216 * Real.logb (1 + ε) (n : ℝ) := by
          linarith
        have h216_le_n4 : (216 : ℝ) ≤ (n : ℝ) ^ 4 := by
          have : (900 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          nlinarith
        have hlogb_nn : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
          Real.logb_nonneg (by linarith) (by linarith)
        rw [div_le_div_iff₀ (pow_pos hn_pos 6) (pow_pos hn_pos 2)]
        have hpow6 : (n : ℝ) ^ 6 = (n : ℝ) ^ 2 * (n : ℝ) ^ 4 := by ring
        rw [hpow6]
        dsimp only [n] at h216 h216_le_n4 hlogb_nn hn_pos ⊢
        calc 9 * Real.logb (1 + ε / 12) (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 2
            ≤ 216 * Real.logb (1 + ε) (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right h216 (by positivity)
          _ = Real.logb (1 + ε) (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 2 * 216 := by ring
          _ ≤ Real.logb (1 + ε) (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 2 *
                (Fintype.card V : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_left h216_le_n4 (by positivity)
          _ = Real.logb (1 + ε) (Fintype.card V : ℝ) *
                ((Fintype.card V : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ 4) := by ring
    exact one_sub_le_toOuterMeasure_toReal _ (fun _ _ h ↦ h) hfail_le
  · have hn1 : n = 1 := by have := Fintype.card_pos (α := V); omega
    have hfail0 : ((algRandomPMF G c (ε / 12)).toOuterMeasure
        {st | IsApproxDensest G (2 * (1 + ε)) st.bestS st.bestT}ᶜ).toReal ≤
        Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 := by
      have h0 : ((algRandomPMF G c (ε / 12)).toOuterMeasure
          {st | IsApproxDensest G (2 * (1 + ε)) st.bestS st.bestT}ᶜ).toReal = 0 := by
        have hempty : ∀ st ∈ (algRandomPMF G c (ε / 12)).support,
            st ∉ {st | IsApproxDensest G (2 * (1 + ε)) st.bestS st.bestT}ᶜ := by
          intro st hst hnot
          apply hnot
          change IsApproxDensest G (2 * (1 + ε)) st.bestS st.bestT
          rcases algRandomPMF_card_one_exact G hε'0 hε'1 hn1 st hst with ⟨h0, hle, hmax, _⟩
          rw [isApproxDensest_iff]
          nlinarith [h0.trans hle]
        have hzero : (algRandomPMF G c (ε / 12)).toOuterMeasure _ = 0 :=
          (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 hempty)
        rw [hzero, ENNReal.toReal_zero]
      rw [h0, hn1]; simp [Real.logb]
    exact one_sub_le_toOuterMeasure_toReal _ (fun _ _ h ↦ h) hfail0

/-- **Theorem 4.8 on the Single-Pass Random Stream Execution**:
the exact `2 (1 + ε)`-approximation guarantee transfers directly to `algRandomStreamPMF`, which
consumes a uniform random permutation of `edgeFinset G` in a single forward pass. -/
theorem theorem_semi_streaming_stream [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Sopt Topt : Finset V} (hopt : IsDensestSubgraph G Sopt Topt)
    (hSopt : Sopt.Nonempty) (hTopt : Topt.Nonempty) :
    let n := Fintype.card V
    let c := (Sopt.card : ℝ) / (Topt.card : ℝ)
    1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 ≤
      ((algRandomStreamPMF G c (ε / 12)).toOuterMeasure
        {cfg | IsApproxDensest G (2 * (1 + ε)) cfg.1.bestS cfg.1.bestT}).toReal := by
  intro n c
  have hmap := algRandomStreamPMF_map_fst G c (ε / 12)
  have h := theorem_semi_streaming G hε0 hε1 hopt hSopt hTopt
  dsimp only at h
  rw [← hmap, PMF.toOuterMeasure_map_apply] at h
  exact h

end SinglePassAnalysis

end Papers.arxiv_2311_10924

end
