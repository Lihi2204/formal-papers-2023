/-
Copyright (c) 2026 FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Sen, Kenneth Goodenough, Don
   Towsley, "Multipartite Entanglement Distribution in Quantum Networks using Subgraph
   Complementations", arXiv:2308.13700, https://arxiv.org/abs/2308.13700, DOI:
   https://doi.org/10.22331/q-2025-11-17-1911. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import PaperLib.Combinatorics.SimpleGraph.MinimumRank
public import Papers.arxiv_2308_13700.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import PaperLib.Combinatorics.VertexSpan.Metric
import Papers.arxiv_2308_13700.GraphClasses
import Papers.arxiv_2308_13700.MinRank
import Papers.arxiv_2308_13700.MultipartiteGraphs

/-!
# Erdős–Rényi Random Graphs: Refutation of Theorem 4 and True Linear Scaling

This module formalizes the probabilistic analysis of the subgraph complementation number
$\mathbb{c}_2(G)$ and binary minimum rank $mr(G, \mathbb{F}_2)$ on the Erdős–Rényi random graph
$G(n, p)$ (`SimpleGraph.binomialRandom (V := Fin n) p`) for constant edge density
$p \in (0, 1)$, corresponding to Section 6.3 / Theorem 4 (`main.tex:281-284`) of
Sen–Goodenough–Towsley (`arXiv:2308.13700`).

## Main results

* `card_graphs_scNumber_le`: at most $2^{n r}$ labeled simple graphs on `Fin n` satisfy
  $\mathbb{c}_2(G) \le r$.
* `binomialRandom_real_singleton_le`: every individual graph on `Fin n` has probability at most
  $q^{\binom{n}{2}}$ under $G(n, p)$, where $q = \max(p, 1 - p)$.
* `binomialRandom_real_scNumber_le`: union bound
  $\mathbb{P}_{G(n, p)}[\mathbb{c}_2(G) \le r] \le 2^{n r} q^{\binom{n}{2}}$.
* `tendsto_binomialRandom_scNumber_linear`: for every constant $p \in (0, 1)$, letting
  $c_p = -\log(\max(p, 1 - p)) / (8 \log 2) > 0$, we have
  $c_p n \le \mathbb{c}_2(G) \le n - 1$ with high probability (true $\Theta(n)$ scaling).
* `tendsto_binomialRandom_scNumber_le_div_log_zero`,
  `refute_random_graph_scNumber_theta_n_div_log_n`,
  `refute_random_graph_minRank_theta_n_div_log_n`: Case-2 refutations of Theorem 4
  (`main.tex:281-284`), proving under all standing hypotheses ($0 < p < 1$) that for every
  constant $C \in \mathbb{R}$,
  $\mathbb{P}_{G(n, p)}[\mathbb{c}_2(G) \le C \cdot n / \log n] \to 0$ (and likewise for
  $mr(G, \mathbb{F}_2)$).
* `random_graph_standing_hypotheses_nonvacuous`,
  `scSystem_and_entanglement_hypotheses_nonvacuous`,
  `bipartite_and_cycle_hypotheses_nonvacuous`: unconditional non-degenerate joint-hypothesis
  witnesses for the package.

## References

* A. Sen, K. Goodenough, D. Towsley, *Multipartite Entanglement Distribution in Quantum Networks
  using Subgraph Complementations*, `arXiv:2308.13700`, Quantum **9** (2025), 1911.
-/

public section

namespace Papers.arxiv_2308_13700

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

section CountingAndBounds

/-- **Counting bound on graphs of small SC number**:
There are at most $2^{n r}$ labeled simple graphs on `Fin n` with $\mathbb{c}_2(G) \le r$. -/
theorem card_graphs_scNumber_le (n r : ℕ) :
    (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ scNumber G ≤ r).card ≤ 2 ^ (n * r) := by
  classical
  let f : (Fin r → Finset (Fin n)) → SimpleGraph (Fin n) :=
    fun seq ↦ scSystemGraph (Finset.univ.image seq)
  have hsub : (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ scNumber G ≤ r) ⊆
      Finset.univ.image f := by
    intro G hG
    rw [Finset.mem_filter] at hG
    obtain ⟨S, hS, hcard⟩ := exists_isSCSystem_card_eq G
    have hSr : S.card ≤ r := hcard ▸ hG.2
    rw [Finset.mem_image]
    by_cases hSempty : S = ∅
    · refine ⟨fun _ ↦ ∅, Finset.mem_univ _, ?_⟩
      have hGbot : G = ⊥ := by
        rw [← isSCSystem_iff.mp hS, hSempty, scSystemGraph_empty]
      rw [hGbot]
      by_cases hr0 : r = 0
      · subst hr0
        simp [f, scSystemGraph_empty]
      · have hne : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
        have himg : (Finset.univ.image (fun _ : Fin r ↦ (∅ : Finset (Fin n)))) = {∅} := by
          ext A; simp [eq_comm]
        simp only [f, himg]
        ext u v
        simp
    · obtain ⟨A₀, hA₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
      let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let seq : Fin r → Finset (Fin n) := fun i ↦
        if h : i.1 < S.card then (e ⟨i.1, h⟩).1 else A₀
      refine ⟨seq, Finset.mem_univ _, ?_⟩
      have himg : Finset.univ.image seq = S := by
        ext A
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          dsimp only [seq]
          split_ifs with h
          · exact (e ⟨i.1, h⟩).2
          · exact hA₀
        · intro hA
          let j : Fin S.card := e.symm ⟨A, hA⟩
          refine ⟨⟨j.1, lt_of_lt_of_le j.2 hSr⟩, ?_⟩
          simp [seq, j.2, j]
      dsimp only [f]
      rw [himg, isSCSystem_iff.mp hS]
  calc (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ scNumber G ≤ r).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin r → Finset (Fin n))).card := Finset.card_image_le
    _ = (2 ^ n) ^ r := by simp [Fintype.card_finset]
    _ = 2 ^ (n * r) := (pow_mul 2 n r).symm

/-- **Singleton probability bound in $G(n, p)$**:
Every fixed graph $G$ on `Fin n` has Erdős–Rényi probability at most
$(\max(p, 1 - p))^{\binom{n}{2}}$. -/
theorem binomialRandom_real_singleton_le (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n)) :
    (SimpleGraph.binomialRandom (V := Fin n) p).real ({G} : Set (SimpleGraph (Fin n))) ≤
      (max (p : ℝ) (1 - (p : ℝ))) ^ (n.choose 2) := by
  rw [measureReal_def, SimpleGraph.binomialRandom_singleton]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.coe_toReal, ENNReal.coe_toReal]
  have hp_cast : ((unitInterval.toNNReal p : NNReal) : ℝ) = (p : ℝ) := rfl
  have hsp_cast : ((unitInterval.toNNReal (unitInterval.symm p) : NNReal) : ℝ) = 1 - (p : ℝ) := rfl
  rw [hp_cast, hsp_cast, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hedge_le : G.edgeSet.ncard ≤ n.choose 2 := by
    have hsub : G.edgeSet ⊆ {e : Sym2 (Fin n) | ¬ e.IsDiag} :=
      fun _ he ↦ G.not_isDiag_of_mem_edgeSet he
    have hcard_nd : ({e : Sym2 (Fin n) | ¬ e.IsDiag}).ncard = n.choose 2 := by
      rw [Set.ncard_def, Set.encard_eq_coe_toFinset_card, ENat.toNat_natCast,
        ← Fintype.card_coe]
      simpa [Fintype.card_fin] using Sym2.card_subtype_not_diag (α := Fin n)
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq hcard_nd
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
  have hp1 : (0 : ℝ) ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hq_nn : (0 : ℝ) ≤ max (p : ℝ) (1 - (p : ℝ)) := le_trans hp0 (le_max_left _ _)
  calc (p : ℝ) ^ G.edgeSet.ncard * (1 - (p : ℝ)) ^ (n.choose 2 - G.edgeSet.ncard)
      ≤ (max (p : ℝ) (1 - (p : ℝ))) ^ G.edgeSet.ncard *
          (max (p : ℝ) (1 - (p : ℝ))) ^ (n.choose 2 - G.edgeSet.ncard) :=
        mul_le_mul (pow_le_pow_left₀ hp0 (le_max_left _ _) _)
          (pow_le_pow_left₀ hp1 (le_max_right _ _) _) (pow_nonneg hp1 _) (pow_nonneg hq_nn _)
    _ = (max (p : ℝ) (1 - (p : ℝ))) ^ (G.edgeSet.ncard + (n.choose 2 - G.edgeSet.ncard)) :=
        (pow_add _ _ _).symm
    _ = (max (p : ℝ) (1 - (p : ℝ))) ^ (n.choose 2) := by
        rw [Nat.add_sub_cancel' hedge_le]

/-- **Union bound on small SC number in $G(n, p)$**:
$\mathbb{P}_{G(n, p)}[\mathbb{c}_2(G) \le r] \le 2^{n r} (\max(p, 1 - p))^{\binom{n}{2}}$. -/
theorem binomialRandom_real_scNumber_le (n r : ℕ) (p : unitInterval) :
    (SimpleGraph.binomialRandom (V := Fin n) p).real
        {G : SimpleGraph (Fin n) | scNumber G ≤ r} ≤
      (2 : ℝ) ^ (n * r) * (max (p : ℝ) (1 - (p : ℝ))) ^ (n.choose 2) := by
  classical
  let A : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ scNumber G ≤ r
  have hset : {G : SimpleGraph (Fin n) | scNumber G ≤ r} =
      ⋃ G ∈ A, ({G} : Set (SimpleGraph (Fin n))) := by
    ext G; simp [A]
  have hmeas : ∀ G : SimpleGraph (Fin n), MeasurableSet ({G} : Set (SimpleGraph (Fin n))) := by
    intro G
    have heq : ({G} : Set (SimpleGraph (Fin n))) =
        SimpleGraph.edgeSet ⁻¹' {G.edgeSet} := by
      ext H; simp
    rw [heq]
    exact SimpleGraph.measurable_edgeSet (MeasurableSet.singleton _)
  rw [hset, measureReal_biUnion_finset
    (fun G _ G' _ hne ↦ Set.disjoint_singleton.mpr hne) (fun G _ ↦ hmeas G)]
  have hq_nn : (0 : ℝ) ≤ (max (p : ℝ) (1 - (p : ℝ))) ^ (n.choose 2) :=
    pow_nonneg (le_trans p.2.1 (le_max_left _ _)) _
  calc ∑ G ∈ A,
          (SimpleGraph.binomialRandom (V := Fin n) p).real ({G} : Set (SimpleGraph (Fin n)))
      ≤ ∑ _G ∈ A, (max (p : ℝ) (1 - (p : ℝ))) ^ (n.choose 2) :=
        Finset.sum_le_sum fun G _ ↦ binomialRandom_real_singleton_le n p G
    _ = (A.card : ℝ) * (max (p : ℝ) (1 - (p : ℝ))) ^ (n.choose 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (n * r) * (max (p : ℝ) (1 - (p : ℝ))) ^ (n.choose 2) := by
        refine mul_le_mul_of_nonneg_right ?_ hq_nn
        exact_mod_cast card_graphs_scNumber_le n r

private lemma binomialRandom_real_scNumber_le_exp {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {n : ℕ} (hn : 2 ≤ n) :
    let q : ℝ := max (p : ℝ) (1 - (p : ℝ))
    let α : ℝ := -Real.log q
    let c : ℝ := α / (8 * Real.log 2)
    (SimpleGraph.binomialRandom (V := Fin n) p).real
        {G : SimpleGraph (Fin n) | (scNumber G : ℝ) ≤ c * (n : ℝ)} ≤
      Real.exp (-(α / 8) * (n : ℝ)) := by
  intro q α c
  have hq_pos : 0 < q := lt_of_lt_of_le hp0 (le_max_left _ _)
  have hq_lt_one : q < 1 := max_lt hp1 (by linarith)
  have hlogq_neg : Real.log q < 0 := Real.log_neg hq_pos hq_lt_one
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := by positivity
  let r : ℕ := Nat.floor (c * (n : ℝ))
  have hr_le : (r : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
  have hsub : {G : SimpleGraph (Fin n) | (scNumber G : ℝ) ≤ c * (n : ℝ)} ⊆
      {G : SimpleGraph (Fin n) | scNumber G ≤ r} := by
    intro G hG
    exact Nat.le_floor hG
  have hmono : (SimpleGraph.binomialRandom (V := Fin n) p).real
        {G : SimpleGraph (Fin n) | (scNumber G : ℝ) ≤ c * (n : ℝ)} ≤
      (SimpleGraph.binomialRandom (V := Fin n) p).real
        {G : SimpleGraph (Fin n) | scNumber G ≤ r} :=
    measureReal_mono hsub
  have hub := binomialRandom_real_scNumber_le n r p
  have hchoose : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    have hnat : n * n ≤ 4 * n.choose 2 := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      have hmul : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' hdvd
      have h4 : 4 * (n * (n - 1) / 2) = 2 * (n * (n - 1)) := by omega
      rw [h4]
      have : n ≤ 2 * (n - 1) := by omega
      nlinarith
    have hreal : (n : ℝ) * (n : ℝ) ≤ 4 * (n.choose 2 : ℝ) := by exact_mod_cast hnat
    linarith
  have hexp_eq : (2 : ℝ) ^ (n * r) * q ^ (n.choose 2) =
      Real.exp (((n * r : ℕ) : ℝ) * Real.log 2 + (n.choose 2 : ℝ) * Real.log q) := by
    rw [Real.exp_add, mul_comm _ (Real.log 2), mul_comm _ (Real.log q),
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_def_of_pos hq_pos, Real.rpow_natCast, Real.rpow_natCast]
  have hexp_le : ((n * r : ℕ) : ℝ) * Real.log 2 + (n.choose 2 : ℝ) * Real.log q ≤
      -(α / 8) * (n : ℝ) := by
    have hnr : ((n * r : ℕ) : ℝ) * Real.log 2 ≤ (α / 8) * (n : ℝ) ^ 2 := by
      have h1 : ((n * r : ℕ) : ℝ) = (n : ℝ) * (r : ℝ) := by push_cast; rfl
      rw [h1]
      have h2 : (n : ℝ) * (r : ℝ) ≤ (n : ℝ) * (c * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hr_le (Nat.cast_nonneg n)
      have h3 : (n : ℝ) * (r : ℝ) * Real.log 2 ≤ (n : ℝ) * (c * (n : ℝ)) * Real.log 2 :=
        mul_le_mul_of_nonneg_right h2 hlog2_pos.le
      have h4 : (n : ℝ) * (c * (n : ℝ)) * Real.log 2 = (α / 8) * (n : ℝ) ^ 2 := by
        dsimp only [c]
        field_simp [hlog2_pos.ne']
      linarith
    have hch : (n.choose 2 : ℝ) * Real.log q ≤ -(α / 4) * (n : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonpos_right hchoose hlogq_neg.le
      have hlogq : Real.log q = -α := by dsimp only [α]; ring
      rw [hlogq] at hmul
      linarith
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    nlinarith
  calc (SimpleGraph.binomialRandom (V := Fin n) p).real
        {G : SimpleGraph (Fin n) | (scNumber G : ℝ) ≤ c * (n : ℝ)}
      ≤ (SimpleGraph.binomialRandom (V := Fin n) p).real
          {G : SimpleGraph (Fin n) | scNumber G ≤ r} := hmono
    _ ≤ (2 : ℝ) ^ (n * r) * q ^ (n.choose 2) := hub
    _ = Real.exp (((n * r : ℕ) : ℝ) * Real.log 2 + (n.choose 2 : ℝ) * Real.log q) := hexp_eq
    _ ≤ Real.exp (-(α / 8) * (n : ℝ)) := Real.exp_le_exp.mpr hexp_le

private lemma tendsto_exp_neg_mul_nat {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ Real.exp (-a * (n : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ -a * (n : ℝ)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_natCast_atTop_atTop
  exact Real.tendsto_exp_atBot.comp h1

private lemma measurableSet_simpleGraph_fin {n : ℕ} (S : Set (SimpleGraph (Fin n))) :
    MeasurableSet S := by
  classical
  have hsing : ∀ G : SimpleGraph (Fin n), MeasurableSet ({G} : Set (SimpleGraph (Fin n))) := by
    intro G
    have heq : ({G} : Set (SimpleGraph (Fin n))) = SimpleGraph.edgeSet ⁻¹' {G.edgeSet} := by
      ext H; simp
    rw [heq]
    exact SimpleGraph.measurable_edgeSet (MeasurableSet.singleton _)
  have hU : S = ⋃ G ∈ (Set.toFinite S).toFinset, ({G} : Set (SimpleGraph (Fin n))) := by
    ext G; simp
  rw [hU]
  exact Finset.measurableSet_biUnion _ fun G _ ↦ hsing G

/-- **True $\Theta(n)$ Scaling of $\mathbb{c}_2(G(n, p))$**:
For every constant edge probability $0 < p < 1$, letting
$c_p = -\log(\max(p, 1 - p)) / (8 \log 2) > 0$, we have
$c_p n \le \mathbb{c}_2(G) \le n - 1$ with probability tending to $1$ as $n \to \infty$. -/
theorem tendsto_binomialRandom_scNumber_linear {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    let c : ℝ := -Real.log (max (p : ℝ) (1 - (p : ℝ))) / (8 * Real.log 2)
    0 < c ∧
      Tendsto (fun n : ℕ ↦ (SimpleGraph.binomialRandom (V := Fin n) p).real
        {G : SimpleGraph (Fin n) | c * (n : ℝ) ≤ (scNumber G : ℝ) ∧
          (scNumber G : ℝ) ≤ (n : ℝ) - 1}) atTop (𝓝 1) := by
  intro c
  let q : ℝ := max (p : ℝ) (1 - (p : ℝ))
  let α : ℝ := -Real.log q
  have hq_pos : 0 < q := lt_of_lt_of_le hp0 (le_max_left _ _)
  have hq_lt_one : q < 1 := max_lt hp1 (by linarith)
  have hα_pos : 0 < α := by dsimp only [α]; linarith [Real.log_neg hq_pos hq_lt_one]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  refine ⟨hc_pos, ?_⟩
  have hlow : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-(α / 8) * (n : ℝ))) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_exp_neg_mul_nat (by positivity :
      0 < α / 8))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    let E : Set (SimpleGraph (Fin n)) :=
      {G : SimpleGraph (Fin n) | c * (n : ℝ) ≤ (scNumber G : ℝ) ∧ (scNumber G : ℝ) ≤ (n : ℝ) - 1}
    have hE_meas : MeasurableSet E := measurableSet_simpleGraph_fin E
    have hcompl_eq : Eᶜ ⊆ {G : SimpleGraph (Fin n) | (scNumber G : ℝ) ≤ c * (n : ℝ)} := by
      intro G hG
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have hsc_le : (scNumber G : ℝ) ≤ (n : ℝ) - 1 := by
        have h1 : scNumber G ≤ n - 1 := by
          simpa [Fintype.card_fin] using scNumber_le_card_sub_one G
        have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        rw [← h2]
        exact_mod_cast h1
      simp only [Set.mem_compl_iff, E, Set.mem_ofPred_eq, hsc_le, and_true, not_le] at hG
      exact hG.le
    have hprob : (SimpleGraph.binomialRandom (V := Fin n) p).real E =
        1 - (SimpleGraph.binomialRandom (V := Fin n) p).real Eᶜ := by
      rw [measureReal_compl hE_meas, probReal_univ]
      ring
    have hle : (SimpleGraph.binomialRandom (V := Fin n) p).real Eᶜ ≤
        Real.exp (-(α / 8) * (n : ℝ)) :=
      (measureReal_mono hcompl_eq).trans (binomialRandom_real_scNumber_le_exp hp0 hp1 hn)
    rw [hprob]
    linarith
  · filter_upwards with n
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

/-- **Vanishing probability of $O(n / \log n)$ SC number in $G(n, p)$ (`main.tex:281-284`)**:
For every constant edge probability $0 < p < 1$ and every real constant $C \in \mathbb{R}$,
$\mathbb{P}_{G(n, p)}[\mathbb{c}_2(G) \le C \cdot n / \log n] \to 0$ as $n \to \infty$. -/
theorem tendsto_binomialRandom_scNumber_le_div_log_zero {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (C : ℝ) :
    Tendsto (fun n : ℕ ↦ (SimpleGraph.binomialRandom (V := Fin n) p).real
      {G : SimpleGraph (Fin n) | (scNumber G : ℝ) ≤ C * ((n : ℝ) / Real.log (n : ℝ))})
      atTop (𝓝 0) := by
  let q : ℝ := max (p : ℝ) (1 - (p : ℝ))
  let α : ℝ := -Real.log q
  let c : ℝ := α / (8 * Real.log 2)
  have hq_pos : 0 < q := lt_of_lt_of_le hp0 (le_max_left _ _)
  have hq_lt_one : q < 1 := max_lt hp1 (by linarith)
  have hα_pos : 0 < α := by dsimp only [α]; linarith [Real.log_neg hq_pos hq_lt_one]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ n : ℕ in atTop, max 1 (C / c) < Real.log (n : ℝ) :=
    hlog_atTop.eventually_gt_atTop (max 1 (C / c))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_mul_nat (by positivity : 0 < α / 8)) ?_ ?_
  · filter_upwards with n
    exact measureReal_nonneg
  · filter_upwards [eventually_ge_atTop 2, hev_log] with n hn hlog
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_le_of_lt (by norm_num : (0 : ℝ) ≤ 1)
      (lt_of_le_of_lt (le_max_left _ _) hlog)
    have hC_lt : C / c < Real.log (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlog
    have hC_div : C / Real.log (n : ℝ) ≤ c := by
      rw [div_le_iff₀ hlog_pos]
      have h1 : C < c * Real.log (n : ℝ) := by
        rw [div_lt_iff₀ hc_pos] at hC_lt
        linarith
      linarith
    have hbound : C * ((n : ℝ) / Real.log (n : ℝ)) ≤ c * (n : ℝ) := by
      have : C * ((n : ℝ) / Real.log (n : ℝ)) = (C / Real.log (n : ℝ)) * (n : ℝ) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hC_div (Nat.cast_nonneg n)
    have hsub : {G : SimpleGraph (Fin n) | (scNumber G : ℝ) ≤ C * ((n : ℝ) / Real.log (n : ℝ))} ⊆
        {G : SimpleGraph (Fin n) | (scNumber G : ℝ) ≤ c * (n : ℝ)} :=
      fun _ hG ↦ le_trans hG hbound
    exact (measureReal_mono hsub).trans (binomialRandom_real_scNumber_le_exp hp0 hp1 hn)

/-- **Refutation of Theorem 4 (`main.tex:281-284`, `arXiv:2308.13700`) for $\mathbb{c}_2$**:
Under the standing hypothesis $0 < p < 1$, it is **false** that there exists a constant $C$ such
that $\mathbb{c}_2(G(n, p)) \le C \cdot n / \log n$ with probability tending to $1$. -/
theorem refute_random_graph_scNumber_theta_n_div_log_n {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ¬ ∃ C : ℝ, Tendsto (fun n : ℕ ↦ (SimpleGraph.binomialRandom (V := Fin n) p).real
      {G : SimpleGraph (Fin n) | (scNumber G : ℝ) ≤ C * ((n : ℝ) / Real.log (n : ℝ))})
      atTop (𝓝 1) := by
  rintro ⟨C, hC⟩
  have h0 := tendsto_binomialRandom_scNumber_le_div_log_zero hp0 hp1 C
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique h0 hC
  norm_num at h01

/-- **Refutation of Theorem 4 (`main.tex:281-284`, `arXiv:2308.13700`) for $mr(G, \mathbb{F}_2)$**:
Under the standing hypothesis $0 < p < 1$, it is equally **false** that there exists a constant $C$
such that $mr(G(n, p), \mathbb{F}_2) \le C \cdot n / \log n$ with probability tending to $1$. -/
theorem refute_random_graph_minRank_theta_n_div_log_n {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ¬ ∃ C : ℝ, Tendsto (fun n : ℕ ↦ (SimpleGraph.binomialRandom (V := Fin n) p).real
      {G : SimpleGraph (Fin n) | (G.minRank (ZMod 2) : ℝ) ≤ C * ((n : ℝ) / Real.log (n : ℝ))})
      atTop (𝓝 1) := by
  rintro ⟨C, hC⟩
  have hzero := tendsto_binomialRandom_scNumber_le_div_log_zero hp0 hp1 (C + 1)
  have hmr_zero : Tendsto (fun n : ℕ ↦ (SimpleGraph.binomialRandom (V := Fin n) p).real
      {G : SimpleGraph (Fin n) | (G.minRank (ZMod 2) : ℝ) ≤ C * ((n : ℝ) / Real.log (n : ℝ))})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
    · filter_upwards with n
      exact measureReal_nonneg
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hn_pos).trans
        (by linarith)
      have hone_le : 1 ≤ (n : ℝ) / Real.log (n : ℝ) := (one_le_div hlog_pos).mpr hlog_le
      refine measureReal_mono fun G hG ↦ ?_
      have hsc : (scNumber G : ℝ) ≤ (G.minRank (ZMod 2) : ℝ) + 1 := by
        exact_mod_cast scNumber_le_minRank_add_one G
      have hG' : (G.minRank (ZMod 2) : ℝ) ≤ C * ((n : ℝ) / Real.log (n : ℝ)) := hG
      change (scNumber G : ℝ) ≤ (C + 1) * ((n : ℝ) / Real.log (n : ℝ))
      linarith
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hmr_zero hC
  norm_num at h01

end CountingAndBounds

/-! ### Non-Degenerate Non-Vacuity Witnesses -/

section NonVacuity

/-- Standing hypotheses of the Erdős–Rényi theorems ($0 < p < 1$ on `unitInterval`) are
non-vacuously satisfied at $p = 1/2$. -/
theorem random_graph_standing_hypotheses_nonvacuous :
    ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < 1 :=
  ⟨⟨1 / 2, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- Non-degenerate joint witness on the 5-vertex wheel graph $W_5$ showing that the hypotheses of
Theorems 1–3 and the Buchanan–Purcell–Rombach gap (`scNumber = 3`, `minRank = 2`, `G ≠ ⊥`,
nonempty minimal SC system, positive edge-generation rate $\gamma > 0$) are jointly satisfied. -/
theorem scSystem_and_entanglement_hypotheses_nonvacuous :
    ∃ (G : SimpleGraph (Option (Fin 4))) (S : Finset (Finset (Option (Fin 4)))) (γ : ℝ),
      G ≠ ⊥ ∧ IsSCSystem G S ∧ S.Nonempty ∧ S.card = scNumber G ∧
        scNumber G = 3 ∧ G.minRank (ZMod 2) = 2 ∧ 0 < γ := by
  let G := SimpleGraph.wheelGraph 4
  obtain ⟨S, hS, hcard⟩ := exists_isSCSystem_card_eq G
  have hsc : scNumber G = 3 := scNumber_wheelGraph_four
  have hmr : G.minRank (ZMod 2) = 2 := minRank_wheelGraph_four_zmod2
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hGne : G ≠ ⊥ := by
    intro h
    rw [h, scNumber_bot] at hsc
    omega
  exact ⟨G, S, 1, hGne, hS, hSne, hcard, hsc, hmr, by norm_num⟩

/-- Non-degenerate witnesses on the 5-cycle $C_5$ and complete bipartite graph $K_{3, 3}$ (both
non-empty graphs with $\mathbb{c}_2 = 3$). -/
theorem bipartite_and_cycle_hypotheses_nonvacuous :
    (∃ G : SimpleGraph (Fin 5), G ≠ ⊥ ∧ scNumber G = 3) ∧
      (∃ G : SimpleGraph (Fin 3 ⊕ Fin 3), G ≠ ⊥ ∧ scNumber G = 3) := by
  refine ⟨⟨SimpleGraph.cycleGraph 5, ?_, ?_⟩,
    ⟨completeBipartiteGraph (Fin 3) (Fin 3), ?_, ?_⟩⟩
  · intro h
    have hsc := scNumber_cycleGraph (by omega : 3 ≤ 5)
    rw [h, scNumber_bot] at hsc
    omega
  · simpa using scNumber_cycleGraph (by omega : 3 ≤ 5)
  · intro h
    have hsc := scNumber_completeBipartiteGraph_eq_three
      (A := Fin 3) (B := Fin 3) (by simp) (by simp)
    rw [h, scNumber_bot] at hsc
    omega
  · exact scNumber_completeBipartiteGraph_eq_three (by simp) (by simp)

end NonVacuity

end Papers.arxiv_2308_13700
