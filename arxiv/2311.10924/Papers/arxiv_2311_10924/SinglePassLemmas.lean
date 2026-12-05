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
public import Papers.arxiv_2311_10924.SetSample
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Pass Sampling Lemmas and Random-Permutation Streams (Section 4.2)

Formalizes the concentration and random-stream lemmas underlying Section 4.2 of `arXiv:2311.10924`:
* Counterexample (`newgtoh_literal_p_counterexample`) refuting the literal raw-`p` statement of
  Lemma 4.5 (`newgtoh`, `main.tex:537-560`), where iteration 1 uses `s = (1 - ε) m` so actual edge
  inclusion probability is `(1 - ε) p < p`.
* Sharp Case-1 repair of **Lemma 4.5 (`newgtoh`)**: `lemma_newgtoh` with effective stream
  inclusion probability `q = (n_est / |E_rem|) · p ≤ p`.
* Exact **Lemma 4.6 (`newhtog`, `main.tex:561-577`)**: `lemma_newhtog` and `lemma_newhtog_ceil`.
* Hypergeometric subset-count concentration bounds (`uniformSubset_inter_small_fail_le`,
  `uniformSubset_inter_large_fail_le`, `uniformSubset_inter_lower_fail_le`) reused in both the
  single-pass streaming and MPC analyses.
* Uniform random-permutation edge stream model (`uniformStreamPMF`), exact stopping-rule
  prefix/suffix uniformity (`uniformStreamPMF_split_stopping`), and stream filtering
  (`splitAfterCount`, `uniformStreamPMF_splitAfterCount_subset`).

## Main definitions

* `Papers.arxiv_2311_10924.uniformStreamPMF`: uniform distribution over all nodup orderings of a
  finite set `R`.
* `Papers.arxiv_2311_10924.splitAfterCount`: prefix/suffix split stopping right after collecting
  `x` elements from a target set `A`.

## Main results

* `Papers.arxiv_2311_10924.newgtoh_literal_p_counterexample`: refutes literal raw-`p` Lemma 4.5.
* `Papers.arxiv_2311_10924.lemma_newgtoh`: sharp repair of Lemma 4.5 (`main.tex:537-560`).
* `Papers.arxiv_2311_10924.lemma_newhtog`, `lemma_newhtog_ceil`: Lemma 4.6 (`main.tex:561-577`).
* `Papers.arxiv_2311_10924.uniformStreamPMF_split_stopping`,
  `uniformStreamPMF_split_take`, `uniformStreamPMF_splitAfterCount_subset`:
  exact Markov coupling between random permutation streams and `uniformSubsetPMF` / `Set-Sample`.
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal unitInterval

section LemmaNewGtoH

/-- Concrete counterexample to the literal raw-`p` statement of **Lemma 4.5 (`newgtoh`,
`main.tex:537-560`)**: on the complete directed graph `G` on `N = 20000` vertices with `ε = 1/2`,
iteration 1 of Algorithm 4 (`E' = ∅`, `s = (1 - ε) |E| = N² / 2`, `p = N ξ / ((1 - ε) s) = 4 ξ / N`)
satisfies `p ∈ (0, 1]` and `d⁻_G(v) = N ≥ ξ / p`, yet `E[d⁻_H(v)] = (1 - ε) p N = 2 ξ` so the
literal conclusion `p d⁻_G(v) ≤ (1 + ε) d⁻_H(v)` holds with probability at most `1 / N^17`,
strictly smaller than the claimed `1 - 1 / N^3`. -/
theorem newgtoh_literal_p_counterexample :
    let V := Fin 20000
    let G : Digraph V := { Adj := fun _ _ ↦ True }
    let ε : ℝ := 1 / 2
    let E_rem : Finset (V × V) := edgeFinset G
    let n_est : ℕ := 20000 ^ 2 / 2
    ∃ (p : I),
      0 < (p : ℝ) ∧
      (p : ℝ) = (20000 : ℝ) * threshold 20000 ε / ((1 - ε) * (n_est : ℝ)) ∧
      n_est ≤ E_rem.card ∧
      (∀ v : V, threshold 20000 ε / (p : ℝ) ≤ (inDeg G v : ℝ)) ∧
      ((setSamplePMF (∅ : Finset (V × V)) E_rem n_est p).toOuterMeasure
        {H | ∀ v : V, (p : ℝ) * (inDeg G v : ℝ) ≤
          (1 + ε) * (inDeg (digraphOfEdges H) v : ℝ)}).toReal <
        1 - 1 / (20000 : ℝ) ^ 3 := by
  classical
  let V := Fin 20000
  let G : Digraph V := { Adj := fun _ _ ↦ True }
  let ε : ℝ := 1 / 2
  let E_rem : Finset (V × V) := edgeFinset G
  let n_est : ℕ := 20000 ^ 2 / 2
  have hE_card : E_rem.card = 20000 ^ 2 := by
    have hEq : E_rem = Finset.univ ×ˢ (Finset.univ : Finset V) := by
      ext ⟨u, v⟩; simp [E_rem, mem_edgeFinset, G]
    rw [hEq, Finset.card_product, Finset.card_univ, Fintype.card_fin, sq]
  have hn_est_le : n_est ≤ E_rem.card := by rw [hE_card]; omega
  have hlog_le : Real.log (20000 : ℝ) ≤ 15 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (20000 : ℝ) ≤ Real.exp 15 := by
      calc (20000 : ℝ) ≤ (2 : ℝ) ^ 15 := by norm_num
        _ ≤ (Real.exp 1) ^ 15 := pow_le_pow_left₀ (by norm_num) h2e 15
        _ = Real.exp 15 := by rw [← Real.exp_nat_mul]; norm_num
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 20000) hpow
    rwa [Real.log_exp] at this
  have hxi_pos : 0 < threshold 20000 ε := threshold_pos (by omega) (by norm_num [ε])
  have hxi_eq : threshold 20000 ε = 240 * Real.log (20000 : ℝ) := by
    rw [threshold_eq]; norm_num [ε]; ring
  set p_val : ℝ := (20000 : ℝ) * threshold 20000 ε / ((1 - ε) * (n_est : ℝ))
  have hp_simp : p_val = 4 * threshold 20000 ε / 20000 := by
    dsimp only [p_val, ε, n_est]
    norm_num
    ring
  have hp_pos : 0 < p_val := by rw [hp_simp]; positivity
  have hp_le1 : p_val ≤ 1 := by
    rw [hp_simp, hxi_eq]
    linarith
  let p : I := ⟨p_val, hp_pos.le, hp_le1⟩
  have hdeg : ∀ v : V, inDeg G v = 20000 := fun v ↦ by
    rw [inDeg_eq_inDegIn, inDegIn_eq_card_filter]
    have : (Finset.univ.filter fun u : V ↦ G.Adj u v) = Finset.univ := by
      ext u; simp [G]
    rw [this, Finset.card_univ, Fintype.card_fin]
  refine ⟨p, hp_pos, rfl, hn_est_le, ?_, ?_⟩
  · intro v
    rw [hdeg v]
    change threshold 20000 ε / p_val ≤ (20000 : ℝ)
    rw [div_le_iff₀ hp_pos, hp_simp]
    linarith
  · let v0 : V := ⟨0, by omega⟩
    let E0 : Finset (V × V) := E_rem.filter fun e ↦ e.2 = v0
    have hE0_sub : E0 ⊆ (∅ : Finset (V × V)) ∪ E_rem := by
      rw [Finset.empty_union]; exact Finset.filter_subset _ _
    have hE0_card : E0.card = 20000 := by
      have hbij : E0.card = (Finset.univ : Finset V).card := by
        refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro ⟨u₁, w₁⟩ h₁ ⟨u₂, w₂⟩ h₂ h
          rw [Finset.mem_filter] at h₁ h₂
          exact Prod.ext h (h₁.2.trans h₂.2.symm)
        · intro u _
          exact ⟨(u, v0), Finset.mem_filter.2 ⟨by simp [E_rem, mem_edgeFinset, G], rfl⟩, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    let μ := setSamplePMF (∅ : Finset (V × V)) E_rem n_est p
    let X : E0 → Finset (V × V) → Bool := fun e H ↦ decide (e.1 ∈ H)
    have hnc_all := setSamplePMF_negativelyCorrelated (Finset.disjoint_empty_left E_rem) hn_est_le p
    have hnc0 : NegativelyCorrelated μ X :=
      hnc_all.comp (f := fun e : E0 ↦ ⟨e.1, hE0_sub e.2⟩)
        (fun _ _ h ↦ Subtype.ext (congrArg (fun x : ↥((∅ : Finset (V × V)) ∪ E_rem) ↦ x.1) h))
    have hmean0 : boolMean μ X = 2 * threshold 20000 ε := by
      rw [boolMean_eq_sum_prob]
      have hterm : ∀ e : E0, (μ.toOuterMeasure {H | X e H = true}).toReal = p_val / 2 := by
        intro e
        have hset : {H : Finset (V × V) | X e H = true} = {H | e.1 ∈ H} := by
          ext H; simp only [Set.mem_ofPred_eq, X, decide_eq_true_eq]
        rw [hset, (setSamplePMF_prob_mem (Finset.disjoint_empty_left E_rem) hn_est_le p).2
          (Finset.mem_filter.1 e.2).1]
        rw [hE_card]
        change ((n_est : ℝ) / ((20000 ^ 2 : ℕ) : ℝ)) * p_val = p_val / 2
        dsimp only [n_est]
        norm_num
        ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hE0_card, nsmul_eq_mul]
      rw [hp_simp]
      ring
    have hsupp : ∀ H ∈ μ.support, H ⊆ E_rem := fun _ hH ↦ by
      simpa only [Finset.empty_union] using subset_of_mem_support_setSamplePMF hH
    have hdeg_eq : ∀ H ∈ μ.support, (inDeg (digraphOfEdges H) v0 : ℝ) = boolSum X H := by
      intro H hH
      have hHE : H ⊆ E_rem := hsupp H hH
      have hcard : inDeg (digraphOfEdges H) v0 = (E0.filter fun e ↦ e ∈ H).card := by
        rw [inDeg_eq_inDegIn, inDegIn_eq_card_filter]
        refine Finset.card_bij (fun u _ ↦ (u, v0)) ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, digraphOfEdges_adj] at hu ⊢
          exact ⟨Finset.mem_filter.2 ⟨hHE hu, rfl⟩, hu⟩
        · intro u₁ _ u₂ _ h; exact congrArg Prod.fst h
        · intro ⟨u, w⟩ h
          simp only [Finset.mem_filter, E0] at h
          rcases h with ⟨⟨_, rfl⟩, huH⟩
          exact ⟨u, by simp [huH], rfl⟩
      rw [hcard, boolSum_eq_sum]
      have hsum : (∑ e : E0, if decide (e.1 ∈ H) = true then (1 : ℝ) else 0) =
          ∑ e ∈ E0, if e ∈ H then (1 : ℝ) else 0 := by
        rw [← Finset.sum_attach E0]
        refine Finset.sum_congr rfl fun e _ ↦ by simp only [decide_eq_true_eq]
      rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hmono : (μ.toOuterMeasure
        {H | ∀ v : V, (p : ℝ) * (inDeg G v : ℝ) ≤
          (1 + ε) * (inDeg (digraphOfEdges H) v : ℝ)}).toReal ≤
        (μ.toOuterMeasure
          {H | (1 + 1 / 3 : ℝ) * (2 * threshold 20000 ε) ≤ boolSum X H}).toReal := by
      refine toOuterMeasure_toReal_le_of_support_subset μ fun H hH hall ↦ ?_
      have hv0 := hall v0
      rw [hdeg v0, hdeg_eq H hH] at hv0
      change (1 + 1 / 3 : ℝ) * (2 * threshold 20000 ε) ≤ boolSum X H
      have hp20 : (p : ℝ) * (20000 : ℝ) = 4 * threshold 20000 ε := by
        change p_val * 20000 = _; rw [hp_simp]; ring
      push_cast at hv0
      rw [hp20] at hv0
      dsimp only [ε] at hv0
      linarith
    have htail := negCorr_upper_tail hnc0.1 (m := 2 * threshold 20000 ε) (δ := 1 / 3)
      hmean0.le (by norm_num) (by norm_num)
    have hexp_le : Real.exp (-((1 / 3 : ℝ) ^ 2 * (2 * threshold 20000 ε) / 3)) ≤
        1 / (20000 : ℝ) ^ 17 := by
      have hlog_nn : 0 ≤ Real.log (20000 : ℝ) := Real.log_nonneg (by norm_num)
      have hle :
          -((1 / 3 : ℝ) ^ 2 * (2 * threshold 20000 ε) / 3) ≤ -(17 * Real.log (20000 : ℝ)) := by
        rw [hxi_eq]; linarith
      calc Real.exp (-((1 / 3 : ℝ) ^ 2 * (2 * threshold 20000 ε) / 3))
          ≤ Real.exp (-(17 * Real.log (20000 : ℝ))) := Real.exp_le_exp.2 hle
        _ = (Real.exp (17 * Real.log (20000 : ℝ)))⁻¹ := Real.exp_neg _
        _ = ((Real.exp (Real.log (20000 : ℝ))) ^ 17)⁻¹ := by
            rw [show (17 : ℝ) * Real.log (20000 : ℝ) = ((17 : ℕ) : ℝ) * Real.log (20000 : ℝ) by
              norm_num, Real.exp_nat_mul]
        _ = 1 / (20000 : ℝ) ^ 17 := by rw [Real.exp_log (by norm_num), one_div]
    have hnum : (1 : ℝ) / (20000 : ℝ) ^ 17 < 1 - 1 / (20000 : ℝ) ^ 3 := by norm_num
    exact (hmono.trans (htail.trans hexp_le)).trans_lt hnum

/-- **Sharp Case-1 Repair of Lemma 4.5 (`newgtoh`, `main.tex:537-560`)**:
Let `G` be a directed graph on `n = |V| ≥ 1` vertices whose edge set is partitioned into disjoint
`E'` and `E_rem`, and let `H ← Set-Sample(E', E_rem, n_est, p)` with `0 < n_est ≤ |E_rem|` and
`p ∈ (0, 1]`. Setting `q = (n_est / |E_rem|) · p ≤ p` (the exact stream inclusion probability),
with probability at least `1 - 1 / n^3`, for every vertex `v ∈ V`:
(i) if `d⁻_G(v) ≥ ξ / q` then `q · d⁻_G(v) ≤ (1 + ε) · d⁻_H(v)`,
(ii) if `d⁻_G(v) < ξ / p` then `d⁻_H(v) < 2 ξ`,
and identically for out-degrees `d⁺_G(v)` and `d⁺_H(v)`. -/
theorem lemma_newgtoh {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] {E' E_rem : Finset (V × V)}
    (hdisj : Disjoint E' E_rem) (hpart : E' ∪ E_rem = edgeFinset G)
    {n_est : ℕ} (hn_pos : 0 < n_est) (hn_le : n_est ≤ E_rem.card)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (p : I) (hp : 0 < (p : ℝ)) :
    let ξ := threshold (Fintype.card V) ε
    let q := ((n_est : ℝ) / (E_rem.card : ℝ)) * (p : ℝ)
    1 - 1 / (Fintype.card V : ℝ) ^ 3 ≤
      ((setSamplePMF E' E_rem n_est p).toOuterMeasure {H | ∀ v : V,
        (ξ / q ≤ (inDeg G v : ℝ) →
          q * (inDeg G v : ℝ) ≤ (1 + ε) * (inDeg (digraphOfEdges H) v : ℝ)) ∧
        ((inDeg G v : ℝ) < ξ / (p : ℝ) → (inDeg (digraphOfEdges H) v : ℝ) < 2 * ξ) ∧
        (ξ / q ≤ (outDeg G v : ℝ) →
          q * (outDeg G v : ℝ) ≤ (1 + ε) * (outDeg (digraphOfEdges H) v : ℝ)) ∧
        ((outDeg G v : ℝ) < ξ / (p : ℝ) → (outDeg (digraphOfEdges H) v : ℝ) < 2 * ξ)}).toReal := by
  intro ξ q
  by_cases hn2 : 2 ≤ Fintype.card V
  · have hErem_pos : (0 : ℝ) < (E_rem.card : ℝ) := Nat.cast_pos.2 (hn_pos.trans_le hn_le)
    have hq_pos : 0 < q := mul_pos (div_pos (Nat.cast_pos.2 hn_pos) hErem_pos) hp
    have hqp : q ≤ (p : ℝ) := by
      have hle1 : (n_est : ℝ) / (E_rem.card : ℝ) ≤ 1 :=
        (div_le_one hErem_pos).2 (Nat.cast_le.2 hn_le)
      have := mul_le_mul_of_nonneg_right hle1 hp.le
      simpa only [one_mul] using this
    have hsupp : ∀ H ∈ (setSamplePMF E' E_rem n_est p).support, H ⊆ E' ∪ E_rem :=
      fun _ hH ↦ subset_of_mem_support_setSamplePMF hH
    have hprob : ∀ e ∈ E' ∪ E_rem,
        q ≤ ((setSamplePMF E' E_rem n_est p).toOuterMeasure {H | e ∈ H}).toReal ∧
        ((setSamplePMF E' E_rem n_est p).toOuterMeasure {H | e ∈ H}).toReal ≤ (p : ℝ) := by
      intro e he
      rcases Finset.mem_union.1 he with he1 | he2
      · rw [(setSamplePMF_prob_mem hdisj hn_le p).1 he1]; exact ⟨hqp, le_rfl⟩
      · rw [(setSamplePMF_prob_mem hdisj hn_le p).2 he2]; exact ⟨le_rfl, hqp⟩
    have hdeg_in : ∀ v : V, inDeg (digraphOfEdges (E' ∪ E_rem)) v = inDeg G v := fun v ↦ by
      rw [hpart]
      simp only [inDeg_eq_inDegIn, inDegIn_eq_card_filter, digraphOfEdges_adj, mem_edgeFinset]
    have hdeg_out : ∀ v : V, outDeg (digraphOfEdges (E' ∪ E_rem)) v = outDeg G v := fun v ↦ by
      rw [hpart]
      simp only [outDeg_eq_outDegIn, outDegIn_eq_card_filter, digraphOfEdges_adj, mem_edgeFinset]
    have hfail := negCorr_digraph_degree_bounds (E' ∪ E_rem) hsupp
      (setSamplePMF_negativelyCorrelated hdisj hn_le p) hq_pos hqp hε0 hε1 hn2 hprob
    simp_rw [hdeg_in, hdeg_out] at hfail
    have h2le : 2 / (Fintype.card V : ℝ) ^ 6 ≤ 1 / (Fintype.card V : ℝ) ^ 3 := by
      have hn : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn2
      rw [div_le_div_iff₀ (pow_pos (by linarith) 6) (pow_pos (by linarith) 3)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn 3]
    exact one_sub_le_toOuterMeasure_toReal _ (fun H _ h ↦ h) (hfail.trans h2le)
  · have hn1 : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
    rw [hn1, Nat.cast_one, one_pow, div_one, sub_self]
    exact ENNReal.toReal_nonneg

end LemmaNewGtoH

section LemmaNewHtoG

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 4.6 (`newhtog`, `main.tex:561-577`)**:
Let `G` be a directed graph on `n = |V| ≥ 1` vertices, `ε ∈ (0, 1)`, and `0 < k ≤ |E_G|`. Let `H`
be a uniformly random `k`-edge subgraph of `G` with marginal probability `p = k / |E_G|`. Then
with probability at least `1 - 1 / n^3`, for every vertex `v ∈ V`:
(i) if `d⁻_H(v) ≥ 2 ξ` then `|d⁻_H(v) - p · d⁻_G(v)| ≤ ε · d⁻_H(v)`,
(ii) if `d⁻_H(v) < 2 ξ` then `d⁻_G(v) ≤ 2(1 + ε) ξ / p`,
and identically for out-degrees `d⁺_G(v)` and `d⁺_H(v)`. -/
theorem lemma_newhtog [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {k : ℕ} (hk_pos : 0 < k)
    (hk_le : k ≤ (edgeFinset G).card) :
    let ξ := threshold (Fintype.card V) ε
    let p := (k : ℝ) / ((edgeFinset G).card : ℝ)
    1 - 1 / (Fintype.card V : ℝ) ^ 3 ≤
      ((uniformSubsetPMF (edgeFinset G) k hk_le).toOuterMeasure {H | ∀ v : V,
        (2 * ξ ≤ (inDeg (digraphOfEdges H) v : ℝ) →
          |(inDeg (digraphOfEdges H) v : ℝ) - p * (inDeg G v : ℝ)| ≤
            ε * (inDeg (digraphOfEdges H) v : ℝ)) ∧
        ((inDeg (digraphOfEdges H) v : ℝ) < 2 * ξ →
          (inDeg G v : ℝ) ≤ 2 * (1 + ε) * ξ / p) ∧
        (2 * ξ ≤ (outDeg (digraphOfEdges H) v : ℝ) →
          |(outDeg (digraphOfEdges H) v : ℝ) - p * (outDeg G v : ℝ)| ≤
            ε * (outDeg (digraphOfEdges H) v : ℝ)) ∧
        ((outDeg (digraphOfEdges H) v : ℝ) < 2 * ξ →
          (outDeg G v : ℝ) ≤ 2 * (1 + ε) * ξ / p)}).toReal := by
  intro ξ p
  by_cases hn2 : 2 ≤ Fintype.card V
  · have hEpos : (0 : ℝ) < ((edgeFinset G).card : ℝ) := Nat.cast_pos.2 (hk_pos.trans_le hk_le)
    have hp_pos : 0 < p := div_pos (Nat.cast_pos.2 hk_pos) hEpos
    have hdeg_in : ∀ v : V, inDeg (digraphOfEdges (edgeFinset G)) v = inDeg G v := fun v ↦ by
      simp only [inDeg_eq_inDegIn, inDegIn_eq_card_filter, digraphOfEdges_adj, mem_edgeFinset]
    have hdeg_out : ∀ v : V, outDeg (digraphOfEdges (edgeFinset G)) v = outDeg G v := fun v ↦ by
      simp only [outDeg_eq_outDegIn, outDegIn_eq_card_filter, digraphOfEdges_adj, mem_edgeFinset]
    have hfail := negCorr_digraph_degree_bounds_full (edgeFinset G)
      (fun H hH ↦ ((mem_support_uniformSubsetPMF hk_le).1 hH).1)
      (uniformSubsetPMF_negativelyCorrelated (edgeFinset G) k hk_le)
      hp_pos le_rfl hε0 hε1 hn2
      (fun e he ↦ by rw [uniformSubsetPMF_prob_mem hk_le he]; exact ⟨le_rfl, le_rfl⟩)
    simp_rw [hdeg_in, hdeg_out] at hfail
    have h4le : 4 / (Fintype.card V : ℝ) ^ 6 ≤ 1 / (Fintype.card V : ℝ) ^ 3 := by
      have hn : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn2
      rw [div_le_div_iff₀ (pow_pos (by linarith) 6) (pow_pos (by linarith) 3)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn 3]
    have hdeduce : ∀ {dG dH : ℝ},
        (ξ / p ≤ dG → p * dG ≤ (1 + ε) * dH ∧ dH ≤ (1 + ε) * (p * dG)) →
        (dG < ξ / p → dH < 2 * ξ) →
        (2 * ξ ≤ dH → |dH - p * dG| ≤ ε * dH) ∧ (dH < 2 * ξ → dG ≤ 2 * (1 + ε) * ξ / p) := by
      intro dG dH hbig hsmall
      constructor
      · intro h2
        have hdG : ξ / p ≤ dG := by
          by_contra hlt; exact not_lt.2 h2 (hsmall (lt_of_not_ge hlt))
        obtain ⟨hlo, hhi⟩ := hbig hdG
        rw [abs_le]
        constructor
        · linarith
        · have h1ε2 : (1 - ε) * (1 + ε) ≤ 1 := by nlinarith
          have hmul : (1 - ε) * dH ≤ p * dG := by
            have hnn : 0 ≤ p * dG := by
              have hxi_nn : 0 ≤ ξ := threshold_nonneg (by omega)
              have := (div_le_iff₀ hp_pos).1 hdG
              linarith
            nlinarith
          linarith
      · intro hlt
        by_cases hdG : ξ / p ≤ dG
        · obtain ⟨hlo, _⟩ := hbig hdG
          rw [le_div_iff₀ hp_pos, mul_comm]
          nlinarith
        · have hxi_nn : 0 ≤ ξ := threshold_nonneg (by omega)
          have : dG < ξ / p := lt_of_not_ge hdG
          have hle : ξ / p ≤ 2 * (1 + ε) * ξ / p :=
            div_le_div_of_nonneg_right (by nlinarith) hp_pos.le
          exact this.le.trans hle
    refine one_sub_le_toOuterMeasure_toReal _ (fun H _ hnot ↦ ?_) (hfail.trans h4le)
    intro hall
    apply hnot
    intro v
    obtain ⟨h1, h2, h3, h4⟩ := hall v
    obtain ⟨a1, a2⟩ := hdeduce h1 h2
    obtain ⟨b1, b2⟩ := hdeduce h3 h4
    exact ⟨a1, a2, b1, b2⟩
  · have hn1 : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
    rw [hn1, Nat.cast_one, one_pow, div_one, sub_self]
    exact ENNReal.toReal_nonneg

/-- Specialization of **Lemma 4.6 (`newhtog`)** to sample size `k = ⌈n ξ⌉` (`main.tex:563`). -/
theorem lemma_newhtog_ceil [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V)
    (hk_le : Nat.ceil ((Fintype.card V : ℝ) * threshold (Fintype.card V) ε) ≤
      (edgeFinset G).card) :
    let k := Nat.ceil ((Fintype.card V : ℝ) * threshold (Fintype.card V) ε)
    let ξ := threshold (Fintype.card V) ε
    let p := (k : ℝ) / ((edgeFinset G).card : ℝ)
    1 - 1 / (Fintype.card V : ℝ) ^ 3 ≤
      ((uniformSubsetPMF (edgeFinset G) k hk_le).toOuterMeasure {H | ∀ v : V,
        (2 * ξ ≤ (inDeg (digraphOfEdges H) v : ℝ) →
          |(inDeg (digraphOfEdges H) v : ℝ) - p * (inDeg G v : ℝ)| ≤
            ε * (inDeg (digraphOfEdges H) v : ℝ)) ∧
        ((inDeg (digraphOfEdges H) v : ℝ) < 2 * ξ →
          (inDeg G v : ℝ) ≤ 2 * (1 + ε) * ξ / p) ∧
        (2 * ξ ≤ (outDeg (digraphOfEdges H) v : ℝ) →
          |(outDeg (digraphOfEdges H) v : ℝ) - p * (outDeg G v : ℝ)| ≤
            ε * (outDeg (digraphOfEdges H) v : ℝ)) ∧
        ((outDeg (digraphOfEdges H) v : ℝ) < 2 * ξ →
          (outDeg G v : ℝ) ≤ 2 * (1 + ε) * ξ / p)}).toReal := by
  have hk_pos : 0 < Nat.ceil ((Fintype.card V : ℝ) * threshold (Fintype.card V) ε) :=
    Nat.ceil_pos.2 (mul_pos (by exact_mod_cast (by omega : 0 < Fintype.card V))
      (threshold_pos hn2 hε0))
  exact lemma_newhtog G hε0 hε1 hk_pos hk_le

end LemmaNewHtoG

section HypergeometricConcentration

variable {α : Type*} [DecidableEq α]

/-- Helper: intersection cardinality `|(E_A ∩ A)|` as a `boolSum` over `A`. -/
private theorem card_inter_eq_boolSum {A E_A : Finset α} :
    ((E_A ∩ A).card : ℝ) =
      boolSum (fun e : A ↦ fun H : Finset α ↦ decide (e.1 ∈ H)) E_A := by
  rw [boolSum_eq_sum]
  have hsum : (∑ e : A, if decide (e.1 ∈ E_A) = true then (1 : ℝ) else 0) =
      ∑ e ∈ A, if e ∈ E_A then (1 : ℝ) else 0 := by
    rw [← Finset.sum_attach A]
    refine Finset.sum_congr rfl fun e _ ↦ by simp only [decide_eq_true_eq]
  rw [hsum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Helper: expected value of `|(E_A ∩ A)|` under `E_A ← uniformSubsetPMF R k hk` is
`(k / |R|) · |A|` when `A ⊆ R`. -/
private theorem boolMean_uniformSubset_inter {R A : Finset α} (hAR : A ⊆ R) {k : ℕ}
    (hk : k ≤ R.card) :
    boolMean (uniformSubsetPMF R k hk) (fun e : A ↦ fun H ↦ decide (e.1 ∈ H)) =
      ((k : ℝ) / (R.card : ℝ)) * (A.card : ℝ) := by
  rw [boolMean_eq_sum_prob]
  have hterm : ∀ e : A, ((uniformSubsetPMF R k hk).toOuterMeasure
      {H | decide (e.1 ∈ H) = true}).toReal = (k : ℝ) / (R.card : ℝ) := by
    intro e
    have hset : {H : Finset α | decide (e.1 ∈ H) = true} = {H | e.1 ∈ H} := by
      ext H; simp only [Set.mem_ofPred_eq, decide_eq_true_eq]
    rw [hset, uniformSubsetPMF_prob_mem hk (hAR e.2)]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]

/-- Hypergeometric small-intersection bound: if `A ⊆ R` and `E_A` is a uniform `k`-subset of `R`
with `p = k / |R|`, then `Pr[|E_A ∩ A| < 2 ξ ∧ 2(1 + ε) ξ / p < |A|] ≤ 1 / n^7`. -/
theorem uniformSubset_inter_small_fail_le [Finite α] {R A : Finset α} (hAR : A ⊆ R)
    {k n : ℕ} (hk_pos : 0 < k) (hk : k ≤ R.card) (hn2 : 2 ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ξ := threshold n ε
    let p := (k : ℝ) / (R.card : ℝ)
    ((uniformSubsetPMF R k hk).toOuterMeasure
      {E_A | ((E_A ∩ A).card : ℝ) < 2 * ξ ∧ 2 * (1 + ε) * ξ / p < (A.card : ℝ)}).toReal ≤
      1 / (n : ℝ) ^ 7 := by
  intro ξ p
  have hRpos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.2 (hk_pos.trans_le hk)
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.2 hk_pos) hRpos
  by_cases hbig : 2 * (1 + ε) * ξ / p < (A.card : ℝ)
  · have hnc := (uniformSubsetPMF_negativelyCorrelated R k hk).comp
      (f := fun e : A ↦ ⟨e.1, hAR e.2⟩)
      (fun a b h ↦ Subtype.ext (congrArg (Subtype.val : R → α) h))
    have hmean := boolMean_uniformSubset_inter hAR hk
    have hxi_le : ξ ≤ p * (A.card : ℝ) := by
      have h1 : 2 * (1 + ε) * ξ < p * (A.card : ℝ) := by
        have := (div_lt_iff₀ hp_pos).1 hbig; linarith
      have hxi_nn : 0 ≤ ξ := threshold_nonneg (by omega)
      nlinarith
    have hsub : {E_A : Finset α | ((E_A ∩ A).card : ℝ) < 2 * ξ ∧
        2 * (1 + ε) * ξ / p < (A.card : ℝ)} ⊆
        {E_A | (1 + ε) * boolSum (fun e : A ↦ fun H ↦ decide (e.1 ∈ H)) E_A <
          p * (A.card : ℝ)} := by
      intro E_A hE
      rcases hE with ⟨hlt, _⟩
      change (1 + ε) * boolSum _ E_A < p * (A.card : ℝ)
      rw [← card_inter_eq_boolSum]
      have h1 : 2 * (1 + ε) * ξ < p * (A.card : ℝ) := by
        have := (div_lt_iff₀ hp_pos).1 hbig; linarith
      nlinarith
    exact (toOuterMeasure_toReal_le_of_support_subset _ fun E_A _ h ↦ hsub h).trans
      (negCorr_threshold_lower hnc.2 hn2 hε0 hε1 hxi_le hmean.ge)
  · have hemp : {E_A : Finset α | ((E_A ∩ A).card : ℝ) < 2 * ξ ∧
        2 * (1 + ε) * ξ / p < (A.card : ℝ)} = ∅ := by ext E_A; simp [hbig]
    rw [hemp]; simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]; positivity

/-- Hypergeometric large-intersection bound: if `A ⊆ R` and `E_A` is a uniform `k`-subset of `R`
with `p = k / |R|`, then the probability that `|E_A ∩ A| ≥ 2 ξ` while `|A|` falls outside
`[(1 - ε) |E_A ∩ A| / p, (1 + ε) |E_A ∩ A| / p]` is at most `2 / n^7`. -/
theorem uniformSubset_inter_large_fail_le [Finite α] {R A : Finset α} (hAR : A ⊆ R)
    {k n : ℕ} (hk_pos : 0 < k) (hk : k ≤ R.card) (hn2 : 2 ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ξ := threshold n ε
    let p := (k : ℝ) / (R.card : ℝ)
    ((uniformSubsetPMF R k hk).toOuterMeasure
      {E_A | 2 * ξ ≤ ((E_A ∩ A).card : ℝ) ∧
        ((A.card : ℝ) < (1 - ε) * ((E_A ∩ A).card : ℝ) / p ∨
          (1 + ε) * ((E_A ∩ A).card : ℝ) / p < (A.card : ℝ))}).toReal ≤
      2 / (n : ℝ) ^ 7 := by
  intro ξ p
  have hRpos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.2 (hk_pos.trans_le hk)
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.2 hk_pos) hRpos
  have hnc := (uniformSubsetPMF_negativelyCorrelated R k hk).comp
    (f := fun e : A ↦ ⟨e.1, hAR e.2⟩)
    (fun a b h ↦ Subtype.ext (congrArg (Subtype.val : R → α) h))
  have hmean := boolMean_uniformSubset_inter hAR hk
  by_cases hbig : ξ / p ≤ (A.card : ℝ)
  · have hxi_le : ξ ≤ p * (A.card : ℝ) := by
      have := (div_le_iff₀ hp_pos).1 hbig; linarith
    let X : A → Finset α → Bool := fun e H ↦ decide (e.1 ∈ H)
    let Bad : Set (Finset α) := {E_A | 2 * ξ ≤ ((E_A ∩ A).card : ℝ) ∧
      ((A.card : ℝ) < (1 - ε) * ((E_A ∩ A).card : ℝ) / p ∨
        (1 + ε) * ((E_A ∩ A).card : ℝ) / p < (A.card : ℝ))}
    let B1 : Set (Finset α) := {E_A | (1 + ε) * boolSum X E_A < p * (A.card : ℝ)}
    let B2 : Set (Finset α) := {E_A | (1 + ε) * (p * (A.card : ℝ)) ≤ boolSum X E_A}
    have hcov : ∀ E_A ∈ (uniformSubsetPMF R k hk).support, E_A ∈ Bad → E_A ∈ B1 ∪ B2 := by
      intro E_A _ ⟨_, hbad⟩
      rcases hbad with hlo | hhi
      · right
        change (1 + ε) * (p * (A.card : ℝ)) ≤ boolSum X E_A
        rw [← card_inter_eq_boolSum]
        have h1 : p * (A.card : ℝ) < (1 - ε) * ((E_A ∩ A).card : ℝ) := by
          have := (lt_div_iff₀ hp_pos).1 hlo; linarith
        have h1ε2 : (1 + ε) * (1 - ε) ≤ 1 := by nlinarith
        nlinarith [show 0 ≤ ((E_A ∩ A).card : ℝ) from Nat.cast_nonneg _]
      · left
        change (1 + ε) * boolSum X E_A < p * (A.card : ℝ)
        rw [← card_inter_eq_boolSum]
        have := (div_lt_iff₀ hp_pos).1 hhi
        linarith
    have hmono : ((uniformSubsetPMF R k hk).toOuterMeasure Bad).toReal ≤
        ((uniformSubsetPMF R k hk).toOuterMeasure (B1 ∪ B2)).toReal :=
      toOuterMeasure_toReal_le_of_support_subset _ hcov
    have hunion := toOuterMeasure_union_toReal_le (uniformSubsetPMF R k hk) B1 B2
    have hb1 := negCorr_threshold_lower hnc.2 hn2 hε0 hε1 hxi_le hmean.ge
    have hb2 := (negCorr_threshold_upper_large hnc.1 hn2 hε0 hε1 hxi_le hmean.le).trans
      (inv_pow20_le_inv_pow7 (by omega))
    have hadd : (1 : ℝ) / (n : ℝ) ^ 7 + 1 / (n : ℝ) ^ 7 = 2 / (n : ℝ) ^ 7 := by ring
    linarith
  · have hlt : (A.card : ℝ) < ξ / p := lt_of_not_ge hbig
    have hmean_xi :
        boolMean (uniformSubsetPMF R k hk) (fun e : A ↦ fun H ↦ decide (e.1 ∈ H)) ≤ ξ := by
      rw [hmean]
      have := (lt_div_iff₀ hp_pos).1 hlt
      linarith
    have hsub : {E_A : Finset α | 2 * ξ ≤ ((E_A ∩ A).card : ℝ) ∧
        ((A.card : ℝ) < (1 - ε) * ((E_A ∩ A).card : ℝ) / p ∨
          (1 + ε) * ((E_A ∩ A).card : ℝ) / p < (A.card : ℝ))} ⊆
        {E_A | 2 * ξ ≤ boolSum (fun e : A ↦ fun H ↦ decide (e.1 ∈ H)) E_A} := by
      intro E_A hE
      change 2 * ξ ≤ boolSum _ E_A
      rw [← card_inter_eq_boolSum]
      exact hE.1
    have h1 := (toOuterMeasure_toReal_le_of_support_subset _ fun E_A _ h ↦ hsub h).trans
      ((negCorr_threshold_upper_small hnc.1 hn2 hε0 hε1 hmean_xi).trans
        (inv_pow20_le_inv_pow7 (by omega)))
    have h12 : (1 : ℝ) / (n : ℝ) ^ 7 ≤ 2 / (n : ℝ) ^ 7 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact h1.trans h12

/-- Hypergeometric lower-tail bound (used in MPC stream-consumption analysis, `main.tex:706`):
if `A ⊆ R`, `k ≤ |R|`, and `ξ ≤ m ≤ (k / |R|) · |A|`, then
`Pr_{E_A ← uniformSubsetPMF R k hk}[|E_A ∩ A| ≤ (1 - ε) m] ≤ 1 / n^20`. -/
theorem uniformSubset_inter_lower_fail_le [Finite α] {R A : Finset α} (hAR : A ⊆ R)
    {k n : ℕ} (hk : k ≤ R.card) (hn2 : 2 ≤ n) {ε m : ℝ} (hε0 : 0 < ε)
    (hm_xi : threshold n ε ≤ m) (hm_le : m ≤ ((k : ℝ) / (R.card : ℝ)) * (A.card : ℝ)) :
    ((uniformSubsetPMF R k hk).toOuterMeasure
      {E_A | ((E_A ∩ A).card : ℝ) ≤ (1 - ε) * m}).toReal ≤ 1 / (n : ℝ) ^ 20 := by
  have hnc := (uniformSubsetPMF_negativelyCorrelated R k hk).comp
    (f := fun e : A ↦ ⟨e.1, hAR e.2⟩)
    (fun a b h ↦ Subtype.ext (congrArg (Subtype.val : R → α) h))
  have hmean := boolMean_uniformSubset_inter hAR hk
  have hsub : {E_A : Finset α | ((E_A ∩ A).card : ℝ) ≤ (1 - ε) * m} =
      {E_A | boolSum (fun e : A ↦ fun H ↦ decide (e.1 ∈ H)) E_A ≤ (1 - ε) * m} := by
    ext E_A; simp only [Set.mem_ofPred_eq, ← card_inter_eq_boolSum]
  rw [hsub]
  have hlo := negCorr_lower_tail hnc.2 (hm_le.trans_eq hmean.symm) hε0.le
  have hcmp : Real.exp (-(ε ^ 2 * m / 2)) ≤ Real.exp (-(ε ^ 2 * m / 3)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have hm_nn : 0 ≤ m := (threshold_nonneg (by omega)).trans hm_xi
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
  exact hlo.trans (hcmp.trans (exp_neg_sq_mul_threshold_div_three_le hn2 hε0 hm_xi))

end HypergeometricConcentration

section RandomStream

variable {α : Type*} [DecidableEq α]

/-- Uniform distribution over all nodup orderings (random permutations) of a finite set `R`. -/
noncomputable def uniformStreamPMF (R : Finset α) : PMF (List α) :=
  let e : Fin R.card ≃ R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  (uniformOfFintype (Equiv.Perm (Fin R.card))).map fun π ↦
    (List.finRange R.card).map fun i ↦ (e (π i)).1

/-- Exact point mass of `uniformStreamPMF R`: `1 / |R|!` for every nodup listing of `R`, and `0`
otherwise. -/
theorem uniformStreamPMF_apply (R : Finset α) (s : List α) :
    uniformStreamPMF R s =
      if s.Nodup ∧ s.toFinset = R then ((Nat.factorial R.card : ℝ≥0∞))⁻¹ else 0 := by
  classical
  unfold uniformStreamPMF
  set e : Fin R.card ≃ R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let f : Equiv.Perm (Fin R.card) → List α :=
    fun π ↦ (List.finRange R.card).map fun i ↦ (e (π i)).1
  have hf_nodup : ∀ π, (f π).Nodup := fun π ↦
    (List.nodup_finRange R.card).map fun i j hij ↦
      π.injective (e.injective (Subtype.ext hij))
  have hf_toFinset : ∀ π, (f π).toFinset = R := fun π ↦ by
    ext x
    simp only [f, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (e (π i)).2
    · intro hx
      refine ⟨π.symm (e.symm ⟨x, hx⟩), ?_⟩
      simp
  have hf_inj : Function.Injective f := by
    intro π₁ π₂ heq
    ext i
    have hget : (f π₁)[i.1]'(by simp [f]) = (f π₂)[i.1]'(by simp [f]) := by simp [heq]
    simp only [f, List.getElem_map, List.getElem_finRange] at hget
    have he := e.injective (Subtype.ext hget)
    exact congrArg Fin.val he
  rw [PMF.map_apply]
  by_cases hs : s.Nodup ∧ s.toFinset = R
  · rw [ite_eq_left hs]
    have hlen : s.length = R.card := by
      rw [← hs.2, List.toFinset_card_of_nodup hs.1]
    have hmem : ∀ i : Fin R.card, s[i.1]'(by omega) ∈ R := fun i ↦
      (Finset.ext_iff.1 hs.2 _).1 (List.mem_toFinset.2 (List.getElem_mem (by omega)))
    let g : Fin R.card → Fin R.card := fun i ↦ e.symm ⟨s[i.1]'(by omega), hmem i⟩
    have hg_inj : Function.Injective g := by
      intro i j hij
      have h1 : (⟨s[i.1]'(by omega), hmem i⟩ : R) = ⟨s[j.1]'(by omega), hmem j⟩ :=
        e.symm.injective hij
      have h2 : s[i.1]'(by omega) = s[j.1]'(by omega) := congrArg Subtype.val h1
      exact Fin.ext ((List.Nodup.getElem_inj_iff hs.1).1 h2)
    let π₀ : Equiv.Perm (Fin R.card) :=
      Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg_inj)
    have hfπ₀ : f π₀ = s := by
      refine List.ext_getElem (by simp [f, hlen]) fun i hi1 hi2 ↦ ?_
      simp [f, π₀, g]
    rw [tsum_eq_single π₀]
    · rw [ite_eq_left hfπ₀.symm, uniformOfFintype_apply, Fintype.card_perm, Fintype.card_fin]
    · intro π hπ
      have hne : s ≠ f π := fun heq ↦ hπ (hf_inj (heq.symm.trans hfπ₀.symm))
      rw [ite_eq_right hne]
  · rw [ite_eq_right hs]
    refine tsum_eq_zero_iff.2 fun π ↦ ?_
    have hne : s ≠ f π := fun heq ↦ hs (heq ▸ ⟨hf_nodup π, hf_toFinset π⟩)
    rw [ite_eq_right hne]

/-- Support characterization for `uniformStreamPMF R`: precisely all nodup listings of `R`. -/
theorem mem_support_uniformStreamPMF (R : Finset α) {s : List α} :
    s ∈ (uniformStreamPMF R).support ↔ s.Nodup ∧ s.toFinset = R := by
  rw [PMF.mem_support_iff, uniformStreamPMF_apply]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- **Universal Stopping-Rule Suffix-Uniformity Theorem**:
If `split : List α → List α × List α` splits every list into `(pref, suff)` with `pref ++ suff = s`
and depends only on `pref` (invariant under permuting `suff`), then under a uniform random
permutation of `R`, conditioning on `pref` leaves `suff` uniformly permuted over
`R \ pref.toFinset`. -/
theorem uniformStreamPMF_split_stopping (R : Finset α) (split : List α → List α × List α)
    (happend : ∀ s, (split s).1 ++ (split s).2 = s)
    (hstop : ∀ p q q', split (p ++ q) = (p, q) → q'.Nodup → q'.toFinset = q.toFinset →
      split (p ++ q') = (p, q')) :
    (uniformStreamPMF R).map split =
      ((uniformStreamPMF R).map (fun s ↦ (split s).1)).bind fun pref ↦
        (uniformStreamPMF (R \ pref.toFinset)).map fun suff ↦ (pref, suff) := by
  classical
  ext ⟨p, q⟩
  rw [PMF.map_apply, PMF.bind_apply]
  have hbind_single : ∑' pref : List α,
      ((uniformStreamPMF R).map (fun s ↦ (split s).1)) pref *
        ((uniformStreamPMF (R \ pref.toFinset)).map fun suff ↦ (pref, suff)) (p, q) =
      ((uniformStreamPMF R).map (fun s ↦ (split s).1)) p *
        uniformStreamPMF (R \ p.toFinset) q := by
    rw [tsum_eq_single p]
    · congr 1
      rw [PMF.map_apply, tsum_eq_single q]
      · simp
      · intro q' hq'; simp [Ne.symm hq']
    · intro pref hpref
      have h0 :
          ((uniformStreamPMF (R \ pref.toFinset)).map fun suff ↦ (pref, suff)) (p, q) = 0 := by
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.2 fun suff ↦ ?_
        have hne : (p, q) ≠ (pref, suff) := fun h ↦ hpref (congrArg Prod.fst h).symm
        simp [hne]
      rw [h0, mul_zero]
  rw [hbind_single]
  by_cases hpq : (p ++ q).Nodup ∧ (p ++ q).toFinset = R ∧ split (p ++ q) = (p, q)
  · rcases hpq with ⟨hnodup, hfin, hsp⟩
    have hdisj_list := List.nodup_append.1 hnodup
    have hq_nodup : q.Nodup := hdisj_list.2.1
    have hq_fin : q.toFinset = R \ p.toFinset := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_sdiff]
      rw [← hfin, List.mem_toFinset, List.mem_append]
      constructor
      · intro hxq; exact ⟨Or.inr hxq, fun hxp ↦ hdisj_list.2.2 x hxp x hxq rfl⟩
      · rintro ⟨hxp | hxq, hnot⟩
        · exact absurd hxp hnot
        · exact hxq
    have hlhs : (∑' s : List α, if (p, q) = split s then uniformStreamPMF R s else 0) =
        ((Nat.factorial R.card : ℝ≥0∞))⁻¹ := by
      rw [tsum_eq_single (p ++ q)]
      · rw [ite_eq_left hsp.symm, uniformStreamPMF_apply, ite_eq_left ⟨hnodup, hfin⟩]
      · intro s hs
        have hne : (p, q) ≠ split s := by
          intro heq
          apply hs
          have h1 := happend s
          rw [← heq] at h1
          exact h1.symm
        rw [ite_eq_right hne]
    trans ((Nat.factorial R.card : ℝ≥0∞))⁻¹
    · exact (tsum_congr fun s ↦ by split_ifs <;> rfl).trans hlhs
    symm
    rw [uniformStreamPMF_apply, ite_eq_left ⟨hq_nodup, hq_fin⟩, PMF.map_apply]
    have hpref_sum : (∑' s : List α, if p = (split s).1 then uniformStreamPMF R s else 0) =
        (Nat.factorial (R \ p.toFinset).card : ℝ≥0∞) * ((Nat.factorial R.card : ℝ≥0∞))⁻¹ := by
      let Q : Finset (List α) :=
        Finset.univ.image fun π : Equiv.Perm (Fin (R \ p.toFinset).card) ↦
          let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (R \ p.toFinset))).symm
          (List.finRange (R \ p.toFinset).card).map fun i ↦ (e (π i)).1
      have hQ_mem : ∀ q', q' ∈ Q ↔ q'.Nodup ∧ q'.toFinset = R \ p.toFinset := by
        intro q'
        constructor
        · intro hq'
          rcases Finset.mem_image.1 hq' with ⟨π, _, rfl⟩
          set e := (Fintype.equivFinOfCardEq (Fintype.card_coe (R \ p.toFinset))).symm
          refine ⟨(List.nodup_finRange _).map
            fun i j h ↦ π.injective (e.injective (Subtype.ext h)), ?_⟩
          ext x
          simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e (π i)).2,
            fun hx ↦ ⟨π.symm (e.symm ⟨x, hx⟩), by simp⟩⟩
        · rintro ⟨hq'n, hq'f⟩
          have hq'len : q'.length = (R \ p.toFinset).card := by
            rw [← hq'f, List.toFinset_card_of_nodup hq'n]
          set e := (Fintype.equivFinOfCardEq (Fintype.card_coe (R \ p.toFinset))).symm
          have hm : ∀ i : Fin (R \ p.toFinset).card,
              q'[i.1]'(by omega) ∈ R \ p.toFinset := fun i ↦
            (Finset.ext_iff.1 hq'f _).1 (List.mem_toFinset.2 (List.getElem_mem (by omega)))
          let g : Fin (R \ p.toFinset).card → Fin (R \ p.toFinset).card :=
            fun i ↦ e.symm ⟨q'[i.1]'(by omega), hm i⟩
          have hg_inj : Function.Injective g := fun i j hij ↦
            Fin.ext ((List.Nodup.getElem_inj_iff hq'n).1
              (congrArg Subtype.val (e.symm.injective hij)))
          refine Finset.mem_image.2 ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg_inj),
            Finset.mem_univ _, ?_⟩
          refine List.ext_getElem (by simp [hq'len]) fun i _ _ ↦ by simp [e, g]
      have hQ_card : Q.card = Nat.factorial (R \ p.toFinset).card := by
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        · intro π₁ π₂ heq
          ext i
          set e := (Fintype.equivFinOfCardEq (Fintype.card_coe (R \ p.toFinset))).symm
          have hget :
              ((List.finRange (R \ p.toFinset).card).map fun j ↦ (e (π₁ j)).1)[i.1]'(by simp) =
              ((List.finRange (R \ p.toFinset).card).map fun j ↦ (e (π₂ j)).1)[i.1]'(by simp) := by
            simp [heq]
          simp only [List.getElem_map, List.getElem_finRange] at hget
          exact congrArg Fin.val (e.injective (Subtype.ext hget))
      let S : Finset (List α) := Q.image (p ++ ·)
      have hS_card : S.card = Nat.factorial (R \ p.toFinset).card := by
        rw [Finset.card_image_of_injective _ (List.append_right_injective p), hQ_card]
      have htsum : (∑' s : List α, if p = (split s).1 then uniformStreamPMF R s else 0) =
          ∑ s ∈ S, if p = (split s).1 then uniformStreamPMF R s else 0 := by
        refine tsum_eq_sum fun s hs ↦ ?_
        by_cases hsp' : p = (split s).1
        · rw [ite_eq_left hsp']
          by_cases hmemR : s.Nodup ∧ s.toFinset = R
          · exfalso; apply hs
            refine Finset.mem_image.2 ⟨(split s).2, (hQ_mem _).2 ?_, ?_⟩
            · have happ := happend s
              rw [← hsp'] at happ
              rw [← happ] at hmemR
              have hda := List.nodup_append.1 hmemR.1
              refine ⟨hda.2.1, ?_⟩
              ext x
              simp only [List.mem_toFinset, Finset.mem_sdiff]
              rw [← hmemR.2, List.mem_toFinset, List.mem_append]
              exact ⟨fun hx ↦ ⟨Or.inr hx, fun hxp ↦ hda.2.2 x hxp x hx rfl⟩,
                fun ⟨h1, h2⟩ ↦ h1.resolve_left h2⟩
            · have happ := happend s; rwa [← hsp'] at happ
          · rw [uniformStreamPMF_apply, ite_eq_right hmemR]
        · rw [ite_eq_right hsp']
      rw [htsum]
      have hterm : ∀ s ∈ S,
          (if p = (split s).1 then uniformStreamPMF R s else 0) =
            ((Nat.factorial R.card : ℝ≥0∞))⁻¹ := by
        intro s hs
        rcases Finset.mem_image.1 hs with ⟨q', hq', rfl⟩
        rcases (hQ_mem q').1 hq' with ⟨hq'n, hq'f⟩
        have hsp' : split (p ++ q') = (p, q') := hstop p q q' hsp hq'n (hq'f.trans hq_fin.symm)
        have hnodup' : (p ++ q').Nodup := by
          rw [List.nodup_append]
          refine ⟨hdisj_list.1, hq'n, fun x hxp y hyq hxy ↦ ?_⟩
          subst hxy
          have : x ∈ R \ p.toFinset := hq'f ▸ List.mem_toFinset.2 hyq
          exact (Finset.mem_sdiff.1 this).2 (List.mem_toFinset.2 hxp)
        have hfin' : (p ++ q').toFinset = R := by
          ext x
          simp only [List.mem_toFinset, List.mem_append]
          constructor
          · rintro (hxp | hxq')
            · exact hfin ▸ List.mem_toFinset.2 (List.mem_append_left q hxp)
            · exact (Finset.mem_sdiff.1 (hq'f ▸ List.mem_toFinset.2 hxq')).1
          · intro hxR
            by_cases hxp : x ∈ p
            · exact Or.inl hxp
            · exact Or.inr (List.mem_toFinset.1 (hq'f.symm ▸ Finset.mem_sdiff.2
                ⟨hxR, by simpa only [List.mem_toFinset] using hxp⟩))
        rw [hsp', ite_eq_left rfl, uniformStreamPMF_apply, ite_eq_left ⟨hnodup', hfin'⟩]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hS_card]
    have hmul_eq : (∑' a : List α,
        @ite ℝ≥0∞ (p = (split a).1) (Classical.propDecidable _) (uniformStreamPMF R a) 0) =
        (Nat.factorial (R \ p.toFinset).card : ℝ≥0∞) * ((Nat.factorial R.card : ℝ≥0∞))⁻¹ :=
      (tsum_congr fun s ↦ by split_ifs <;> rfl).trans hpref_sum
    rw [hmul_eq, mul_assoc, mul_comm ((Nat.factorial R.card : ℝ≥0∞))⁻¹, ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
        (ENNReal.natCast_ne_top _), one_mul]
  · have hlhs0 : (∑' s : List α, if (p, q) = split s then uniformStreamPMF R s else 0) = 0 := by
      refine tsum_eq_zero_iff.2 fun s ↦ ?_
      by_cases heq : (p, q) = split s
      · have hs_eq : p ++ q = s := by
          have := happend s; rwa [← heq] at this
        subst hs_eq
        rw [ite_eq_left heq, uniformStreamPMF_apply]
        have hnot : ¬ ((p ++ q).Nodup ∧ (p ++ q).toFinset = R) :=
          fun h ↦ hpq ⟨h.1, h.2, heq.symm⟩
        rw [ite_eq_right hnot]
      · rw [ite_eq_right heq]
    trans (0 : ℝ≥0∞)
    · exact (tsum_congr fun s ↦ by split_ifs <;> rfl).trans hlhs0
    symm
    by_cases hqok : q.Nodup ∧ q.toFinset = R \ p.toFinset
    · have hpref0 : ((uniformStreamPMF R).map (fun s ↦ (split s).1)) p = 0 := by
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.2 fun s ↦ ?_
        by_cases hsp : p = (split s).1
        · rw [ite_eq_left hsp, uniformStreamPMF_apply]
          by_cases hmem : s.Nodup ∧ s.toFinset = R
          · exfalso; apply hpq
            have happ := happend s
            rw [← hsp] at happ
            set q₀ := (split s).2
            have hs_eq : p ++ q₀ = s := happ
            have hsp0 : split (p ++ q₀) = (p, q₀) := by rw [hs_eq]; exact Prod.ext hsp.symm rfl
            rw [← hs_eq] at hmem
            have hda := List.nodup_append.1 hmem.1
            have hq₀_fin : q₀.toFinset = R \ p.toFinset := by
              ext x
              simp only [List.mem_toFinset, Finset.mem_sdiff]
              rw [← hmem.2, List.mem_toFinset, List.mem_append]
              exact ⟨fun hx ↦ ⟨Or.inr hx, fun hxp ↦ hda.2.2 x hxp x hx rfl⟩,
                fun ⟨h1, h2⟩ ↦ h1.resolve_left h2⟩
            have hnodup' : (p ++ q).Nodup := by
              rw [List.nodup_append]
              refine ⟨hda.1, hqok.1, fun x hxp y hyq hxy ↦ ?_⟩
              subst hxy
              exact (Finset.mem_sdiff.1 (hqok.2 ▸ List.mem_toFinset.2 hyq)).2
                (List.mem_toFinset.2 hxp)
            have hfin' : (p ++ q).toFinset = R := by
              ext x; simp only [List.mem_toFinset, List.mem_append]
              constructor
              · rintro (hxp | hxq)
                · exact hmem.2 ▸ List.mem_toFinset.2 (List.mem_append_left q₀ hxp)
                · exact (Finset.mem_sdiff.1 (hqok.2 ▸ List.mem_toFinset.2 hxq)).1
              · intro hxR
                by_cases hxp : x ∈ p
                · exact Or.inl hxp
                · exact Or.inr (List.mem_toFinset.1 (hqok.2.symm ▸ Finset.mem_sdiff.2
                    ⟨hxR, by simpa only [List.mem_toFinset] using hxp⟩))
            exact ⟨hnodup', hfin', hstop p q₀ q hsp0 hqok.1 (hqok.2.trans hq₀_fin.symm)⟩
          · rw [ite_eq_right hmem]
        · rw [ite_eq_right hsp]
      rw [hpref0, zero_mul]
    · rw [uniformStreamPMF_apply, ite_eq_right hqok, mul_zero]

/-- Taking the first `k` elements of a uniform random permutation of `R` produces a uniformly
random `k`-subset of `R` (when `k ≤ |R|`). -/
theorem uniformStreamPMF_map_take_toFinset (R : Finset α) {k : ℕ} (hk : k ≤ R.card) :
    (uniformStreamPMF R).map (fun s ↦ (s.take k).toFinset) = uniformSubsetPMF R k hk := by
  classical
  ext A
  rw [PMF.map_apply, uniformSubsetPMF_apply]
  by_cases hA : A ∈ R.powersetCard k
  · rw [ite_eq_left hA, Finset.card_powersetCard]
    rw [Finset.mem_powersetCard] at hA
    have htsum : (∑' s : List α, if A = (s.take k).toFinset then uniformStreamPMF R s else 0) =
        ∑ s ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin R.card) ↦
          let e := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
          A = (((List.finRange R.card).map fun i ↦ (e (π i)).1).take k).toFinset),
          ((Nat.factorial R.card : ℝ≥0∞))⁻¹ := by
      set e := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
      let f : Equiv.Perm (Fin R.card) → List α :=
        fun π ↦ (List.finRange R.card).map fun i ↦ (e (π i)).1
      have hf_inj : Function.Injective f := fun π₁ π₂ heq ↦ by
        ext i
        have hget : (f π₁)[i.1]'(by simp [f]) = (f π₂)[i.1]'(by simp [f]) := by simp [heq]
        simp only [f, List.getElem_map, List.getElem_finRange] at hget
        exact congrArg Fin.val (e.injective (Subtype.ext hget))
      let S_all : Finset (List α) := Finset.univ.image f
      have hS_mem : ∀ s, s ∈ S_all ↔ s.Nodup ∧ s.toFinset = R := by
        intro s
        rw [← mem_support_uniformStreamPMF R]
        unfold uniformStreamPMF
        rw [PMF.mem_support_map_iff]
        simp only [S_all, Finset.mem_image, Finset.mem_univ, true_and, mem_support_uniformOfFintype]
        rfl
      rw [tsum_eq_sum (s := S_all.filter fun s ↦ A = (s.take k).toFinset)]
      · rw [Finset.sum_filter, ← Finset.sum_filter]
        have himg : S_all.filter (fun s ↦ A = (s.take k).toFinset) =
            (Finset.univ.filter fun π : Equiv.Perm (Fin R.card) ↦
              A = ((f π).take k).toFinset).image f := by
          ext s; simp only [S_all, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨⟨π, hπ⟩, hEq⟩ ↦ ⟨π, hπ ▸ hEq, hπ⟩,
            fun ⟨π, hEq, hπ⟩ ↦ ⟨⟨π, hπ⟩, hπ ▸ hEq⟩⟩
        rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
        refine Finset.sum_congr rfl fun π hπ ↦ ?_
        have hmem : f π ∈ S_all := Finset.mem_image.2 ⟨π, Finset.mem_univ _, rfl⟩
        rw [ite_eq_left (Finset.mem_filter.1 hπ).2, uniformStreamPMF_apply,
          ite_eq_left ((hS_mem (f π)).1 hmem)]
      · intro s hs
        rw [Finset.mem_filter, not_and] at hs
        by_cases hmem : s ∈ S_all
        · rw [ite_eq_right (hs hmem)]
        · rw [uniformStreamPMF_apply, ite_eq_right (mt (hS_mem s).2 hmem), ite_self]
    refine ((tsum_congr fun s ↦ by split_ifs <;> rfl).trans htsum).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    set e := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
    let P_A : Finset (Fin R.card) := Finset.univ.filter fun j ↦ (e j).1 ∈ A
    have hPA_card : P_A.card = k := by
      rw [← hA.2]
      refine Finset.card_bij (fun j _ ↦ (e j).1) ?_ ?_ ?_
      · intro j hj; exact (Finset.mem_filter.1 hj).2
      · intro j₁ _ j₂ _ h; exact e.injective (Subtype.ext h)
      · intro x hx
        exact ⟨e.symm ⟨x, hA.1 hx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hx]⟩, by simp⟩
    let K_idx : Finset (Fin R.card) := Finset.univ.filter fun i : Fin R.card ↦ i.1 < k
    have hK_card : K_idx.card = k := by
      rw [← Finset.card_range k]
      refine Finset.card_bij (fun (i : Fin R.card) _ ↦ i.1) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro m hm
        have hm' : m < k := Finset.mem_range.1 hm
        exact ⟨⟨m, hm'.trans_le hk⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm'⟩, rfl⟩
    have hfilt_eq : (Finset.univ.filter fun π : Equiv.Perm (Fin R.card) ↦
        A = (((List.finRange R.card).map fun i ↦ (e (π i)).1).take k).toFinset) =
        Finset.univ.filter fun π : Equiv.Perm (Fin R.card) ↦ ∀ i ∈ K_idx, π i ∈ P_A := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have htake_eq : (((List.finRange R.card).map fun i ↦ (e (π i)).1).take k).toFinset =
          K_idx.image fun i ↦ (e (π i)).1 := by
        ext x
        simp only [List.mem_toFinset, Finset.mem_image, K_idx, Finset.mem_filter, Finset.mem_univ,
          true_and]
        rw [← List.map_take, List.mem_map]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have hlt : i.1 < k := by
            have hidx := List.mem_iff_getElem.1 hi
            rcases hidx with ⟨j, hj, hget⟩
            have hlen : ((List.finRange R.card).take k).length = k := by simp [hk]
            rw [List.getElem_take, List.getElem_finRange] at hget
            have hij : i.1 = j := congrArg Fin.val hget.symm
            omega
          exact ⟨i, hlt, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          refine ⟨i, ?_, rfl⟩
          refine List.mem_iff_getElem.2 ⟨i.1, by simp [hk, hi], ?_⟩
          simp
      rw [htake_eq]
      constructor
      · intro hEq i hi
        have hmem : (e (π i)).1 ∈ A := hEq ▸ Finset.mem_image_of_mem _ hi
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩
      · intro hall
        have hsub : (K_idx.image fun i ↦ (e (π i)).1) ⊆ A := by
          intro x hx
          rcases Finset.mem_image.1 hx with ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.1 (hall i hi)).2
        have hcard_img : (K_idx.image fun i ↦ (e (π i)).1).card = k := by
          rw [Finset.card_image_of_injective _
            (fun i j h ↦ π.injective (e.injective (Subtype.ext h))), hK_card]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    rw [hfilt_eq]
    have hcount : (Finset.univ.filter fun π : Equiv.Perm (Fin R.card) ↦
        ∀ i ∈ K_idx, π i ∈ P_A).card = Nat.factorial k * Nat.factorial (R.card - k) := by
      have he1 : K_idx ≃ P_A := Fintype.equivOfCardEq (by simp [hK_card, hPA_card])
      have hc1 : (K_idxᶜ : Finset (Fin R.card)).card = R.card - k := by
        rw [Finset.card_compl, Fintype.card_fin, hK_card]
      have he2 : (K_idxᶜ : Finset (Fin R.card)) ≃ (P_Aᶜ : Finset (Fin R.card)) :=
        Fintype.equivOfCardEq (by simp [hK_card, hPA_card])
      let toPerm : Equiv.Perm K_idx × Equiv.Perm (K_idxᶜ : Finset (Fin R.card)) →
          Equiv.Perm (Fin R.card) := fun ⟨τ₁, τ₂⟩ ↦
        { toFun := fun i ↦ if hi : i ∈ K_idx then (he1 (τ₁ ⟨i, hi⟩)).1
            else (he2 (τ₂ ⟨i, Finset.mem_compl.2 hi⟩)).1
          invFun := fun j ↦ if hj : j ∈ P_A then (τ₁.symm (he1.symm ⟨j, hj⟩)).1
            else (τ₂.symm (he2.symm ⟨j, Finset.mem_compl.2 hj⟩)).1
          left_inv := fun i ↦ by
            dsimp only
            by_cases hi : i ∈ K_idx
            · rw [dite_eq_left hi, dite_eq_left (he1 (τ₁ ⟨i, hi⟩)).2]; simp
            · rw [dite_eq_right hi, dite_eq_right (Finset.mem_compl.1 (he2 (τ₂ ⟨i, _⟩)).2)]; simp
          right_inv := fun j ↦ by
            dsimp only
            by_cases hj : j ∈ P_A
            · rw [dite_eq_left hj, dite_eq_left (τ₁.symm (he1.symm ⟨j, hj⟩)).2]; simp
            · rw [dite_eq_right hj,
                dite_eq_right (Finset.mem_compl.1 (τ₂.symm (he2.symm ⟨j, _⟩)).2)]; simp }
      have hcard_eq : (Finset.univ.filter fun π : Equiv.Perm (Fin R.card) ↦
          ∀ i ∈ K_idx, π i ∈ P_A).card =
          Fintype.card (Equiv.Perm K_idx × Equiv.Perm (K_idxᶜ : Finset (Fin R.card))) := by
        symm
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun p _ ↦ toPerm p) ?_ ?_ ?_
        · intro ⟨τ₁, τ₂⟩ _
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
          simp [toPerm, hi]
        · intro ⟨τ₁, τ₂⟩ _ ⟨τ₁', τ₂'⟩ _ heq
          refine Prod.ext ?_ ?_
          · ext ⟨i, hi⟩
            have := congrArg (fun π : Equiv.Perm (Fin R.card) ↦ π i) heq
            simp only [toPerm, Equiv.coe_fn_mk, dite_eq_left hi] at this
            exact congrArg Fin.val (congrArg Subtype.val (he1.injective (Subtype.ext this)))
          · ext ⟨i, hi⟩
            have hni : i ∉ K_idx := Finset.mem_compl.1 hi
            have := congrArg (fun π : Equiv.Perm (Fin R.card) ↦ π i) heq
            simp only [toPerm, Equiv.coe_fn_mk, dite_eq_right hni] at this
            exact congrArg Fin.val (congrArg Subtype.val (he2.injective (Subtype.ext this)))
        · intro π hπ
          have hmaps : ∀ i ∈ K_idx, π i ∈ P_A := (Finset.mem_filter.1 hπ).2
          have hmaps_c : ∀ i ∈ (K_idxᶜ : Finset (Fin R.card)),
              π i ∈ (P_Aᶜ : Finset (Fin R.card)) := by
            intro i hi
            rw [Finset.mem_compl] at hi ⊢
            intro hπi
            have himg_eq : K_idx.image π = P_A :=
              Finset.eq_of_subset_of_card_le (fun y hy ↦ by
                rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩; exact hmaps x hx)
                (by rw [Finset.card_image_of_injective _ π.injective, hK_card, hPA_card])
            rw [← himg_eq, Finset.mem_image] at hπi
            rcases hπi with ⟨x, hx, hxe⟩
            exact hi (π.injective hxe ▸ hx)
          let τ₁ : Equiv.Perm K_idx := Equiv.ofBijective
            (fun i ↦ he1.symm ⟨π i.1, hmaps i.1 i.2⟩)
            (Finite.injective_iff_bijective.1 fun i j h ↦
              Subtype.ext (π.injective (congrArg Subtype.val (he1.symm.injective h))))
          let τ₂ : Equiv.Perm (K_idxᶜ : Finset (Fin R.card)) := Equiv.ofBijective
            (fun i ↦ he2.symm ⟨π i.1, hmaps_c i.1 i.2⟩)
            (Finite.injective_iff_bijective.1 fun i j h ↦
              Subtype.ext (π.injective (congrArg Subtype.val (he2.symm.injective h))))
          refine ⟨(τ₁, τ₂), Finset.mem_univ _, ?_⟩
          ext i
          by_cases hi : i ∈ K_idx
          · simp [toPerm, τ₁, hi]
          · simp [toPerm, τ₂, hi]
      rw [hcard_eq, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
        Fintype.card_coe, Fintype.card_coe, hK_card, hc1]
    rw [hcount]
    have hfact_id : R.card.choose k * (Nat.factorial k * Nat.factorial (R.card - k)) =
        Nat.factorial R.card := by
      rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hk
    have hne_f : (Nat.factorial R.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hne_c : (R.card.choose k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
    have htop_f : (Nat.factorial R.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have htop_c : (R.card.choose k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hid_e : (R.card.choose k : ℝ≥0∞) *
        ((Nat.factorial k * Nat.factorial (R.card - k) : ℕ) : ℝ≥0∞) =
        (Nat.factorial R.card : ℝ≥0∞) := by exact_mod_cast hfact_id
    calc ((Nat.factorial k * Nat.factorial (R.card - k) : ℕ) : ℝ≥0∞) *
          ((Nat.factorial R.card : ℝ≥0∞))⁻¹
        = ((R.card.choose k : ℝ≥0∞))⁻¹ *
            ((R.card.choose k : ℝ≥0∞) *
              ((Nat.factorial k * Nat.factorial (R.card - k) : ℕ) : ℝ≥0∞)) *
            ((Nat.factorial R.card : ℝ≥0∞))⁻¹ := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne_c htop_c, one_mul]
      _ = ((R.card.choose k : ℝ≥0∞))⁻¹ *
            ((Nat.factorial R.card : ℝ≥0∞) * ((Nat.factorial R.card : ℝ≥0∞))⁻¹) := by
          rw [hid_e, mul_assoc]
      _ = ((R.card.choose k : ℝ≥0∞))⁻¹ := by
          rw [ENNReal.mul_inv_cancel hne_f htop_f, mul_one]
  · rw [ite_eq_right hA]
    refine tsum_eq_zero_iff.2 fun s ↦ ?_
    by_cases hmem : s.Nodup ∧ s.toFinset = R
    · have hne : A ≠ (s.take k).toFinset := by
        intro heq
        apply hA
        rw [Finset.mem_powersetCard, heq]
        have hlen : s.length = R.card := by rw [← hmem.2, List.toFinset_card_of_nodup hmem.1]
        refine ⟨fun x hx ↦
          hmem.2 ▸ List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 hx)), ?_⟩
        rw [List.toFinset_card_of_nodup (hmem.1.sublist (List.take_sublist k s)), List.length_take,
          hlen, min_eq_left hk]
      rw [ite_eq_right hne]
    · rw [uniformStreamPMF_apply, ite_eq_right hmem, ite_self]

/-- Filtering a uniform random permutation of `R` to a subset `A ⊆ R` produces a uniform random
permutation of `A`. -/
theorem uniformStreamPMF_map_filter (R A : Finset α) (hAR : A ⊆ R) :
    (uniformStreamPMF R).map (fun s ↦ s.filter fun x ↦ decide (x ∈ A)) =
      uniformStreamPMF A := by
  classical
  ext t
  rw [PMF.map_apply, uniformStreamPMF_apply]
  by_cases ht : t.Nodup ∧ t.toFinset = A
  · rw [ite_eq_left ht]
    have htsum : (∑' s : List α, if t = s.filter (fun x ↦ decide (x ∈ A))
        then uniformStreamPMF R s else 0) =
        ∑ s ∈ (Finset.univ.image fun π : Equiv.Perm (Fin R.card) ↦
          let e := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
          (List.finRange R.card).map fun i ↦ (e (π i)).1).filter
            (fun s ↦ t = s.filter fun x ↦ decide (x ∈ A)),
          ((Nat.factorial R.card : ℝ≥0∞))⁻¹ := by
      set e := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
      let f : Equiv.Perm (Fin R.card) → List α :=
        fun π ↦ (List.finRange R.card).map fun i ↦ (e (π i)).1
      let S_all : Finset (List α) := Finset.univ.image f
      have hS_mem : ∀ s, s ∈ S_all ↔ s.Nodup ∧ s.toFinset = R := by
        intro s
        rw [← mem_support_uniformStreamPMF R]
        unfold uniformStreamPMF
        rw [PMF.mem_support_map_iff]
        simp only [S_all, Finset.mem_image, Finset.mem_univ, true_and, mem_support_uniformOfFintype]
        rfl
      rw [tsum_eq_sum (s := S_all.filter fun s ↦ t = s.filter fun x ↦ decide (x ∈ A))]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [Finset.mem_filter] at hs
        rw [ite_eq_left hs.2, uniformStreamPMF_apply, ite_eq_left ((hS_mem s).1 hs.1)]
      · intro s hs
        rw [Finset.mem_filter, not_and] at hs
        by_cases hm : s ∈ S_all
        · rw [ite_eq_right (hs hm)]
        · rw [uniformStreamPMF_apply, ite_eq_right (mt (hS_mem s).2 hm), ite_self]
    refine ((tsum_congr fun s ↦ by split_ifs <;> rfl).trans htsum).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    set e := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
    let f : Equiv.Perm (Fin R.card) → List α :=
      fun π ↦ (List.finRange R.card).map fun i ↦ (e (π i)).1
    have hf_inj : Function.Injective f := fun π₁ π₂ heq ↦ by
      ext i
      have hget : (f π₁)[i.1]'(by simp [f]) = (f π₂)[i.1]'(by simp [f]) := by simp [heq]
      simp only [f, List.getElem_map, List.getElem_finRange] at hget
      exact congrArg Fin.val (e.injective (Subtype.ext hget))
    let S_all : Finset (List α) := Finset.univ.image f
    have hS_mem : ∀ s, s ∈ S_all ↔ s.Nodup ∧ s.toFinset = R := by
      intro s
      rw [← mem_support_uniformStreamPMF R]
      unfold uniformStreamPMF
      rw [PMF.mem_support_map_iff]
      simp only [S_all, Finset.mem_image, Finset.mem_univ, true_and, mem_support_uniformOfFintype]
      rfl
    have hsym : ∀ t₁ t₂ : List α, t₁.Nodup → t₁.toFinset = A → t₂.Nodup → t₂.toFinset = A →
        (S_all.filter fun s ↦ t₁ = s.filter fun x ↦ decide (x ∈ A)).card =
        (S_all.filter fun s ↦ t₂ = s.filter fun x ↦ decide (x ∈ A)).card := by
      intro t₁ t₂ h1n h1f h2n h2f
      have hlen1 : t₁.length = A.card := by rw [← h1f, List.toFinset_card_of_nodup h1n]
      have hlen2 : t₂.length = A.card := by rw [← h2f, List.toFinset_card_of_nodup h2n]
      let g : α → α := fun x ↦
        if hx : x ∈ t₁ then t₂[t₁.idxOf x]'(by have := List.idxOf_lt_length_of_mem hx; omega)
        else x
      let gInv : α → α := fun x ↦
        if hx : x ∈ t₂ then t₁[t₂.idxOf x]'(by have := List.idxOf_lt_length_of_mem hx; omega)
        else x
      have hg_mem : ∀ x, x ∈ A ↔ g x ∈ A := by
        intro x
        by_cases hx : x ∈ t₁
        · have hxA : x ∈ A := h1f ▸ List.mem_toFinset.2 hx
          have hgx : g x ∈ t₂ := by simp only [g, dite_eq_left hx]; exact List.getElem_mem _
          exact ⟨fun _ ↦ h2f ▸ List.mem_toFinset.2 hgx, fun _ ↦ hxA⟩
        · have hxA : x ∉ A := by rwa [← h1f, List.mem_toFinset]
          simp only [g, dite_eq_right hx]
      have hleft : ∀ x, gInv (g x) = x := by
        intro x
        by_cases hx : x ∈ t₁
        · simp only [gInv, g, dite_eq_left hx, dite_eq_left (List.getElem_mem _),
            List.Nodup.idxOf_getElem h2n, List.getElem_idxOf]
        · have hxA : x ∉ A := fun h ↦ hx (List.mem_toFinset.1 (h1f.symm ▸ h))
          have hx2 : x ∉ t₂ := fun h ↦ hxA (h2f ▸ List.mem_toFinset.2 h)
          simp only [g, dite_eq_right hx, gInv, dite_eq_right hx2]
      have hright : ∀ x, g (gInv x) = x := by
        intro x
        by_cases hx : x ∈ t₂
        · simp only [g, gInv, dite_eq_left hx, dite_eq_left (List.getElem_mem _),
            List.Nodup.idxOf_getElem h1n, List.getElem_idxOf]
        · have hxA : x ∉ A := fun h ↦ hx (List.mem_toFinset.1 (h2f.symm ▸ h))
          have hx1 : x ∉ t₁ := fun h ↦ hxA (h1f ▸ List.mem_toFinset.2 h)
          simp only [gInv, dite_eq_right hx, g, dite_eq_right hx1]
      have hg_inj : Function.Injective g := Function.LeftInverse.injective hleft
      have hg_t1 : t₁.map g = t₂ := by
        refine List.ext_getElem (by simp [hlen1, hlen2]) fun i hi1 hi2 ↦ ?_
        have hmem : t₁[i]'(by omega) ∈ t₁ := List.getElem_mem _
        simp only [List.getElem_map, g, dite_eq_left hmem, List.Nodup.idxOf_getElem h1n]
      have hg_memR : ∀ x, x ∈ R ↔ g x ∈ R := by
        intro x
        by_cases hx : x ∈ t₁
        · exact ⟨fun _ ↦ hAR ((hg_mem x).1 (h1f ▸ List.mem_toFinset.2 hx)),
            fun _ ↦ hAR (h1f ▸ List.mem_toFinset.2 hx)⟩
        · simp only [g, dite_eq_right hx]
      refine Finset.card_bij (fun s _ ↦ s.map g) ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter] at hs
        rcases (hS_mem s).1 hs.1 with ⟨hsn, hsf⟩
        rw [Finset.mem_filter]
        refine ⟨(hS_mem _).2 ⟨hsn.map hg_inj, ?_⟩, ?_⟩
        · ext x; simp only [List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact (hg_memR y).1 (hsf ▸ List.mem_toFinset.2 hy)
          · intro hxR
            exact ⟨gInv x, List.mem_toFinset.1 (hsf.symm ▸ (hg_memR (gInv x)).2 (by rwa [hright])),
              hright x⟩
        · rw [List.filter_map]
          have hcomp : (fun x ↦ decide (x ∈ A)) ∘ g = fun x ↦ decide (x ∈ A) := by
            funext x; simp only [Function.comp_apply, decide_eq_decide]
            exact (hg_mem x).symm
          rw [hcomp, ← hs.2, hg_t1]
      · intro s₁ _ s₂ _ heq
        have := congrArg (List.map gInv) heq
        simpa only [List.map_map, show gInv ∘ g = id from funext hleft, List.map_id] using this
      · intro s' hs'
        rw [Finset.mem_filter] at hs'
        rcases (hS_mem s').1 hs'.1 with ⟨hs'n, hs'f⟩
        refine ⟨s'.map gInv, ?_, by
          simp only [List.map_map, show g ∘ gInv = id from funext hright, List.map_id]⟩
        rw [Finset.mem_filter]
        refine ⟨(hS_mem _).2 ⟨hs'n.map (Function.LeftInverse.injective hright), ?_⟩, ?_⟩
        · ext x; simp only [List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact (hg_memR (gInv y)).2 (by rw [hright]; exact hs'f ▸ List.mem_toFinset.2 hy)
          · intro hxR
            exact ⟨g x, List.mem_toFinset.1 (hs'f.symm ▸ (hg_memR x).1 hxR), hleft x⟩
        · rw [List.filter_map]
          have hcomp : (fun x ↦ decide (x ∈ A)) ∘ gInv = fun x ↦ decide (x ∈ A) := by
            funext x; simp only [Function.comp_apply, decide_eq_decide]
            have := hg_mem (gInv x); rwa [hright] at this
          rw [hcomp, ← hs'.2, ← hg_t1, List.map_map,
            show gInv ∘ g = id from funext hleft, List.map_id]
    let T_all : Finset (List α) := Finset.univ.image fun τ : Equiv.Perm (Fin A.card) ↦
      let eA := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
      (List.finRange A.card).map fun i ↦ (eA (τ i)).1
    have hT_mem : ∀ u, u ∈ T_all ↔ u.Nodup ∧ u.toFinset = A := by
      intro u
      rw [← mem_support_uniformStreamPMF A]
      unfold uniformStreamPMF
      rw [PMF.mem_support_map_iff]
      simp only [T_all, Finset.mem_image, Finset.mem_univ, true_and, mem_support_uniformOfFintype]
    have hT_card : T_all.card = Nat.factorial A.card := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      · intro τ₁ τ₂ heq
        ext i
        set eA := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
        have hget : ((List.finRange A.card).map fun j ↦ (eA (τ₁ j)).1)[i.1]'(by simp) =
            ((List.finRange A.card).map fun j ↦ (eA (τ₂ j)).1)[i.1]'(by simp) := by simp [heq]
        simp only [List.getElem_map, List.getElem_finRange] at hget
        exact congrArg Fin.val (eA.injective (Subtype.ext hget))
    have hS_card : S_all.card = Nat.factorial R.card := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin]
    have hmaps : ∀ s ∈ S_all, s.filter (fun x ↦ decide (x ∈ A)) ∈ T_all := by
      intro s hs
      rcases (hS_mem s).1 hs with ⟨hsn, hsf⟩
      refine (hT_mem _).2 ⟨hsn.filter _, ?_⟩
      ext x; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h ↦ h.2, fun hx ↦ ⟨List.mem_toFinset.1 (hsf.symm ▸ hAR hx), hx⟩⟩
    have hsum_fib := Finset.card_eq_sum_card_fiberwise hmaps
    have hconst : ∑ u ∈ T_all, (S_all.filter fun s ↦ s.filter (fun x ↦ decide (x ∈ A)) = u).card =
        T_all.card * (S_all.filter fun s ↦ t = s.filter fun x ↦ decide (x ∈ A)).card := by
      have hcongr : ∀ u ∈ T_all,
          (S_all.filter fun s ↦ s.filter (fun x ↦ decide (x ∈ A)) = u).card =
          (S_all.filter fun s ↦ t = s.filter fun x ↦ decide (x ∈ A)).card := by
        intro u hu
        rcases (hT_mem u).1 hu with ⟨hun, huf⟩
        have hEq : (S_all.filter fun s ↦ s.filter (fun x ↦ decide (x ∈ A)) = u) =
            (S_all.filter fun s ↦ u = s.filter fun x ↦ decide (x ∈ A)) := by
          ext s; simp [eq_comm]
        rw [hEq]
        exact hsym u t hun huf ht.1 ht.2
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    rw [hconst, hS_card, hT_card] at hsum_fib
    have hid_e : (Nat.factorial A.card : ℝ≥0∞) *
        ((S_all.filter fun s ↦ t = s.filter fun x ↦ decide (x ∈ A)).card : ℝ≥0∞) =
        (Nat.factorial R.card : ℝ≥0∞) := by exact_mod_cast hsum_fib.symm
    have hne_R : (Nat.factorial R.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hne_A : (Nat.factorial A.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have htop_R : (Nat.factorial R.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have htop_A : (Nat.factorial A.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc ((S_all.filter fun s ↦ t = s.filter fun x ↦ decide (x ∈ A)).card : ℝ≥0∞) *
          ((Nat.factorial R.card : ℝ≥0∞))⁻¹
        = ((Nat.factorial A.card : ℝ≥0∞))⁻¹ *
            ((Nat.factorial A.card : ℝ≥0∞) *
              ((S_all.filter fun s ↦ t = s.filter fun x ↦ decide (x ∈ A)).card : ℝ≥0∞)) *
            ((Nat.factorial R.card : ℝ≥0∞))⁻¹ := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne_A htop_A, one_mul]
      _ = ((Nat.factorial A.card : ℝ≥0∞))⁻¹ *
            ((Nat.factorial R.card : ℝ≥0∞) * ((Nat.factorial R.card : ℝ≥0∞))⁻¹) := by
          rw [hid_e, mul_assoc]
      _ = ((Nat.factorial A.card : ℝ≥0∞))⁻¹ := by
          rw [ENNReal.mul_inv_cancel hne_R htop_R, mul_one]
  · rw [ite_eq_right ht]
    refine tsum_eq_zero_iff.2 fun s ↦ ?_
    by_cases hmem : s.Nodup ∧ s.toFinset = R
    · have hne : t ≠ s.filter fun x ↦ decide (x ∈ A) := by
        intro heq; apply ht; rw [heq]
        refine ⟨hmem.1.filter _, ?_⟩
        ext x; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h ↦ h.2, fun hx ↦ ⟨List.mem_toFinset.1 (hmem.2.symm ▸ hAR hx), hx⟩⟩
      rw [ite_eq_right hne]
    · rw [uniformStreamPMF_apply, ite_eq_right hmem, ite_self]

/-- Prefix/suffix split stopping right after collecting `x` elements from a target set `A`
(used to execute `Set-Sample` on a single-pass edge stream). -/
@[expose] def splitAfterCount (A : Finset α) : ℕ → List α → List α × List α
  | 0, s => ([], s)
  | _ + 1, [] => ([], [])
  | x + 1, a :: s =>
    if a ∈ A then
      let r := splitAfterCount A x s
      (a :: r.1, r.2)
    else
      let r := splitAfterCount A (x + 1) s
      (a :: r.1, r.2)

/-- Splitting after count `0` consumes no prefix. -/
@[simp]
theorem splitAfterCount_zero (A : Finset α) (s : List α) :
    splitAfterCount A 0 s = ([], s) := by
  cases s <;> rfl

/-- Splitting an empty stream returns `([], [])`. -/
@[simp]
theorem splitAfterCount_nil (A : Finset α) (x : ℕ) :
    splitAfterCount A x [] = ([], []) := by
  cases x <;> rfl

/-- One-step recursion equation for `splitAfterCount A (x + 1) (a :: s)`. -/
theorem splitAfterCount_cons_succ (A : Finset α) (x : ℕ) (a : α) (s : List α) :
    splitAfterCount A (x + 1) (a :: s) =
      if a ∈ A then
        let r := splitAfterCount A x s
        (a :: r.1, r.2)
      else
        let r := splitAfterCount A (x + 1) s
        (a :: r.1, r.2) := rfl

/-- Concatenating the two halves of `splitAfterCount` recovers the original stream. -/
theorem splitAfterCount_append (A : Finset α) (x : ℕ) (s : List α) :
    (splitAfterCount A x s).1 ++ (splitAfterCount A x s).2 = s := by
  induction s generalizing x with
  | nil => cases x <;> rfl
  | cons a s ih =>
    cases x with
    | zero => rfl
    | succ x =>
      unfold splitAfterCount
      split_ifs
      · simpa only [List.cons_append] using congrArg (a :: ·) (ih x)
      · simpa only [List.cons_append] using congrArg (a :: ·) (ih (x + 1))

/-- The elements of `A` collected in the prefix of `splitAfterCount A x s` are precisely the first
`x` elements of `s.filter (· ∈ A)`. -/
theorem splitAfterCount_fst_filter (A : Finset α) (x : ℕ) (s : List α) :
    (splitAfterCount A x s).1.filter (fun a ↦ decide (a ∈ A)) =
      (s.filter fun a ↦ decide (a ∈ A)).take x := by
  induction s generalizing x with
  | nil => cases x <;> rfl
  | cons a s ih =>
    cases x with
    | zero => rfl
    | succ x =>
      unfold splitAfterCount
      by_cases ha : a ∈ A
      · rw [ite_eq_left ha]
        simp only [List.filter_cons, decide_eq_true ha, ↓reduceIte, List.take_succ_cons, ih x]
      · rw [ite_eq_right ha]
        simp only [List.filter_cons, decide_eq_false ha, Bool.false_eq_true, ↓reduceIte, ih (x + 1)]

/-- `splitAfterCount A x` is a prefix-only stopping rule (invariant under permuting the suffix). -/
theorem splitAfterCount_stopping (A : Finset α) (x : ℕ) (p q q' : List α)
    (h : splitAfterCount A x (p ++ q) = (p, q)) (hqf : q'.toFinset = q.toFinset) :
    splitAfterCount A x (p ++ q') = (p, q') := by
  induction p generalizing x with
  | nil =>
    cases x with
    | zero => simp only [List.nil_append, splitAfterCount]
    | succ x =>
      cases q with
      | nil =>
        have hq'0 : q' = [] := (List.toFinset_eq_empty_iff q').1 (by simpa using hqf)
        subst hq'0; rfl
      | cons a s =>
        simp only [List.nil_append, splitAfterCount] at h
        split_ifs at h <;> cases h
  | cons a p ih =>
    cases x with
    | zero => simp at h
    | succ x =>
      simp only [List.cons_append, splitAfterCount] at h ⊢
      by_cases ha : a ∈ A
      · rw [ite_eq_left ha] at h ⊢
        have h1 : splitAfterCount A x (p ++ q) = (p, q) :=
          Prod.ext (List.cons.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2
        rw [ih x h1]
      · rw [ite_eq_right ha] at h ⊢
        have h1 : splitAfterCount A (x + 1) (p ++ q) = (p, q) :=
          Prod.ext (List.cons.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2
        rw [ih (x + 1) h1]

/-- `splitAfterCount` depends on the target set `A` only through membership of elements of `s`. -/
theorem splitAfterCount_congr {A B : Finset α} (x : ℕ) {s : List α}
    (h : ∀ a ∈ s, a ∈ A ↔ a ∈ B) :
    splitAfterCount A x s = splitAfterCount B x s := by
  induction s generalizing x with
  | nil => cases x <;> rfl
  | cons a s ih =>
    cases x with
    | zero => rfl
    | succ x =>
      unfold splitAfterCount
      have ha_iff := h a List.mem_cons_self
      by_cases ha : a ∈ A
      · rw [ite_eq_left ha, ite_eq_left (ha_iff.1 ha),
          ih x fun b hb ↦ h b (List.mem_cons_of_mem a hb)]
      · rw [ite_eq_right ha, ite_eq_right (mt ha_iff.2 ha),
          ih (x + 1) fun b hb ↦ h b (List.mem_cons_of_mem a hb)]

/-- If the first `L` elements of `s` contain at least `x` elements of `A`, then
`splitAfterCount A x s` terminates within the first `L` elements. -/
theorem splitAfterCount_fst_length_le_of_take_filter (A : Finset α) (x L : ℕ) (s : List α)
    (h : x ≤ ((s.take L).filter fun a ↦ decide (a ∈ A)).length) :
    (splitAfterCount A x s).1.length ≤ L := by
  induction s generalizing x L with
  | nil => cases x <;> simp [splitAfterCount]
  | cons a s ih =>
    cases x with
    | zero => simp [splitAfterCount]
    | succ x =>
      cases L with
      | zero => simp at h
      | succ L =>
        unfold splitAfterCount
        simp only [List.take_succ_cons, List.filter_cons] at h
        by_cases ha : a ∈ A
        · rw [ite_eq_left ha]
          simp only [decide_eq_true ha, ↓reduceIte, List.length_cons] at h ⊢
          exact Nat.succ_le_succ (ih x L (by omega))
        · rw [ite_eq_right ha]
          simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte] at h
          simp only [List.length_cons]
          exact Nat.succ_le_succ (ih (x + 1) L h)

/-- **Exact Stream-to-Subset Coupling for `Set-Sample`**:
Reading from a uniform random permutation of `R` until `x` elements of `A ⊆ R` are seen collects a
uniformly random `min(x, |A|)`-subset of `A`! -/
theorem uniformStreamPMF_splitAfterCount_subset (R A : Finset α) (hAR : A ⊆ R) (x : ℕ) :
    (uniformStreamPMF R).map
      (fun s ↦ ((splitAfterCount A x s).1.filter fun a ↦ decide (a ∈ A)).toFinset) =
      uniformSubsetPMF A (min x A.card) (min_le_right x A.card) := by
  have h1 : (uniformStreamPMF R).map
      (fun s ↦ ((splitAfterCount A x s).1.filter fun a ↦ decide (a ∈ A)).toFinset) =
      ((uniformStreamPMF R).map (fun s ↦ s.filter fun a ↦ decide (a ∈ A))).map
        (fun t ↦ (t.take x).toFinset) := by
    rw [PMF.map_comp]
    congr 1; funext s; simp only [Function.comp_apply, splitAfterCount_fst_filter]
  rw [h1, uniformStreamPMF_map_filter R A hAR]
  have heq : (uniformStreamPMF A).map (fun t ↦ (t.take x).toFinset) =
      (uniformStreamPMF A).map (fun t ↦ (t.take (min x A.card)).toFinset) := by
    ext B
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun t ↦ ?_
    by_cases ht : t ∈ (uniformStreamPMF A).support
    · rcases (mem_support_uniformStreamPMF A).1 ht with ⟨htn, htf⟩
      have hlen : t.length = A.card := by rw [← htf, List.toFinset_card_of_nodup htn]
      have htk : t.take x = t.take (min x A.card) := by
        rcases le_total x A.card with hle | hge
        · rw [min_eq_left hle]
        · rw [min_eq_right hge, List.take_of_length_le (hlen.trans_le hge),
            List.take_of_length_le hlen.le]
      rw [htk]
    · rw [(PMF.apply_eq_zero_iff _ _).2 ht, ite_self, ite_self]
  rw [heq, uniformStreamPMF_map_take_toFinset A (min_le_right x A.card)]

end RandomStream

end Papers.arxiv_2311_10924

end
