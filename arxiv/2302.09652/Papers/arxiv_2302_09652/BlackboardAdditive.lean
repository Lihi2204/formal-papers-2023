module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Jiang Zhu, "Communication-Efficient
   Distributed Graph Clustering and Sparsification under Duplication Models", arXiv:2302.09652,
   https://arxiv.org/abs/2302.09652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09652.Defs
public import Papers.arxiv_2302_09652.WeightedSpanners
public import Papers.arxiv_2302_09652.BlackboardBFS
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.Event
public import Cslib.Probability.PMF

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Blackboard Additive `+2`-Spanners, `3`-Spanners, and `+k`-Spanners

This module formalizes Appendix B.2 (`alg:+2`, `thm:+2u`, `lemma:sample`, `cor:3u`) and
Appendix B.3 (`thm:+kub`) of Chun Jiang Zhu (`arXiv:2302.09652`,
`main.tex`).

Combining the budget-based Phase 1 light-edge collector (`bbLightCollect`) with Synchronized
Heavy-Frontier Multi-BFS (`bbMultiBFS`) from `BlackboardBFS.lean` and the hitting-set sampling
lemma (`lemma_sample`), we obtain unconditional randomized blackboard protocols (working
identically with or without edge duplication) achieving `O~(s + n * √(n + s))` bits for:
* additive `+2`-spanners (`thm_plus2_upper`, `thm:+2u`),
* multiplicative `3`-spanners (`cor_3u`, `cor:3u`), and
* additive `+a`-spanners for every `a ≥ 2` (`thm_plus_k_upper`, `thm:+kub`).

## Main definitions

* `Papers.arxiv_2302_09652.algPlus2WithRoots`: deterministic `+2`-spanner protocol given sampled
  roots `roots : Fin k → Fin n`.

## Main results

* `Papers.arxiv_2302_09652.lemma_sample` (`lemma:sample`, `main.tex:837`)
* `Papers.arxiv_2302_09652.lemma_sample_le_delta`
* `Papers.arxiv_2302_09652.thm_plus2_upper` (`thm:+2u`, `main.tex:828`)
* `Papers.arxiv_2302_09652.cor_3u` (`cor:3u`, `main.tex:862`)
* `Papers.arxiv_2302_09652.thm_plus_k_upper` (`thm:+kub`, `main.tex:910`)
-/

public section

namespace Papers.arxiv_2302_09652

open SimpleGraph BigOperators Cslib.Probability

/-! ### 1. Hitting-Set Sampling (`lemma:sample`) -/

section Sampling

/-- **Lemma `lemma:sample` (`main.tex:837`, Lemma 8 in `[FWY20]`)**: Let `C` be a finite family of
subsets of a finite nonempty ground set `U`, each of size at least `t`. Sampling `k` elements
independently and uniformly with replacement from `U` misses some set in `C` with probability at
most `|C| * exp (-k * t / |U|)`. -/
theorem lemma_sample {U : Type*} [Fintype U] [Nonempty U]
    (C : Finset (Finset U)) {t : ℕ} (ht : ∀ A ∈ C, t ≤ A.card) (k : ℕ) :
    let p := Cslib.Probability.PMF.pi (fun _ : Fin k ↦ PMF.uniformOfFintype U)
    (p.toOuterMeasure {ω : Fin k → U | ∃ A ∈ C, ∀ i : Fin k, ω i ∉ A}).toReal ≤
      (C.card : ℝ) * Real.exp (-(k : ℝ) * (t : ℝ) / (Fintype.card U : ℝ)) := by
  classical
  intro p
  let μ := p.toOuterMeasure
  have hU_pos : (0 : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos (α := U)
  have hsingle : ∀ A ∈ C,
      (μ {ω : Fin k → U | ∀ i : Fin k, ω i ∉ A}).toReal ≤
        Real.exp (-(k : ℝ) * (t : ℝ) / (Fintype.card U : ℝ)) := by
    intro A hA
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hprob_eq : ∀ ω : Fin k → U, (p ω).toReal = ((Fintype.card U : ℝ) ^ k)⁻¹ := by
      intro ω
      simp only [p, Cslib.Probability.PMF.pi_apply, PMF.uniformOfFintype_apply,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_pow]
    have hsum : (∑ ω : Fin k → U, if (∀ i : Fin k, ω i ∉ A) then (p ω).toReal else 0) =
        ((Fintype.card U - A.card : ℕ) : ℝ) ^ k / (Fintype.card U : ℝ) ^ k := by
      have hfilter : (Finset.univ.filter fun ω : Fin k → U ↦ ∀ i : Fin k, ω i ∉ A).card =
          (Fintype.card U - A.card) ^ k := by
        have hcompl_card : (Finset.univ \ A).card = Fintype.card U - A.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
        let e : {ω : Fin k → U // ∀ i, ω i ∉ A} ≃ (Fin k → {u : U // u ∈ Finset.univ \ A}) :=
          { toFun := fun ⟨ω, hω⟩ i ↦ ⟨ω i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hω i⟩⟩
            invFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (Finset.mem_sdiff.mp (f i).2).2⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
          hcompl_card, Fintype.card_fin]
      rw [← Finset.sum_filter]
      simp_rw [hprob_eq]
      rw [Finset.sum_const, nsmul_eq_mul, hfilter, Nat.cast_pow, div_eq_mul_inv]
    have hsum_eq : (∑ a : Fin k → U, if a ∈ {ω : Fin k → U | ∀ i : Fin k, ω i ∉ A} then
        (p a).toReal else 0) =
        ((Fintype.card U - A.card : ℕ) : ℝ) ^ k / (Fintype.card U : ℝ) ^ k := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h : ∀ i : Fin k, ω i ∉ A <;> simp [Set.mem_ofPred_eq, h]
    have hgoal_eq :
        (∑ a : Fin k → U,
            @ite ℝ (a ∈ {ω : Fin k → U | ∀ i : Fin k, ω i ∉ A})
              (Classical.propDecidable _) (p a).toReal 0) =
          (((Fintype.card U - A.card : ℕ) : ℝ) / (Fintype.card U : ℝ)) ^ k := by
      rw [div_pow, ← hsum_eq]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h : ω ∈ {ω : Fin k → U | ∀ i : Fin k, ω i ∉ A} <;> simp [h]
    rw [hgoal_eq]
    have hA_le : A.card ≤ Fintype.card U := Finset.card_le_univ A
    have hbase : ((Fintype.card U - A.card : ℕ) : ℝ) / (Fintype.card U : ℝ) ≤
        Real.exp (-(t : ℝ) / (Fintype.card U : ℝ)) := by
      have h1 : ((Fintype.card U - A.card : ℕ) : ℝ) / (Fintype.card U : ℝ) =
          1 - (A.card : ℝ) / (Fintype.card U : ℝ) := by
        rw [Nat.cast_sub hA_le, sub_div, div_self hU_pos.ne']
      have h2 : (t : ℝ) / (Fintype.card U : ℝ) ≤ (A.card : ℝ) / (Fintype.card U : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast ht A hA) hU_pos.le
      have h3 : 1 - (t : ℝ) / (Fintype.card U : ℝ) ≤
          Real.exp (-(t : ℝ) / (Fintype.card U : ℝ)) := by
        have hadd := Real.add_one_le_exp (-(t : ℝ) / (Fintype.card U : ℝ))
        have hneg : -(t : ℝ) / (Fintype.card U : ℝ) = -((t : ℝ) / (Fintype.card U : ℝ)) :=
          neg_div _ _
        linarith
      linarith
    have hbase_nn : 0 ≤ ((Fintype.card U - A.card : ℕ) : ℝ) / (Fintype.card U : ℝ) := by
      positivity
    calc (((Fintype.card U - A.card : ℕ) : ℝ) / (Fintype.card U : ℝ)) ^ k
        ≤ (Real.exp (-(t : ℝ) / (Fintype.card U : ℝ))) ^ k := pow_le_pow_left₀ hbase_nn hbase k
      _ = Real.exp ((k : ℝ) * (-(t : ℝ) / (Fintype.card U : ℝ))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (-(k : ℝ) * (t : ℝ) / (Fintype.card U : ℝ)) := by congr 1; ring
  have hunion : (μ {ω : Fin k → U | ∃ A ∈ C, ∀ i : Fin k, ω i ∉ A}).toReal ≤
      ∑ A ∈ C, (μ {ω : Fin k → U | ∀ i : Fin k, ω i ∉ A}).toReal := by
    dsimp only [μ]
    simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    by_cases hex : ∃ A ∈ C, ∀ i : Fin k, ω i ∉ A
    · have ⟨A₀, hA₀, hω₀⟩ := hex
      simp only [hex, ↓reduceIte]
      have hle := Finset.single_le_sum (s := C)
        (f := fun A ↦ if ω ∈ {ω : Fin k → U | ∀ i : Fin k, ω i ∉ A} then (p ω).toReal else 0)
        (fun A _ ↦ by split_ifs <;> positivity) hA₀
      have hval : (if ω ∈ {ω : Fin k → U | ∀ i : Fin k, ω i ∉ A₀} then (p ω).toReal else 0) =
          (p ω).toReal := by simp [Set.mem_ofPred_eq, hω₀]
      rw [hval] at hle
      exact hle.trans_eq (Finset.sum_congr rfl fun A _ ↦ by
        by_cases h : ∀ i : Fin k, ω i ∉ A <;> simp [Set.mem_ofPred_eq, h])
    · simp only [hex, ↓reduceIte]
      exact Finset.sum_nonneg fun A _ ↦ by split_ifs <;> positivity
  calc (μ {ω : Fin k → U | ∃ A ∈ C, ∀ i : Fin k, ω i ∉ A}).toReal
      ≤ ∑ A ∈ C, (μ {ω : Fin k → U | ∀ i : Fin k, ω i ∉ A}).toReal := hunion
    _ ≤ ∑ _A ∈ C, Real.exp (-(k : ℝ) * (t : ℝ) / (Fintype.card U : ℝ)) :=
        Finset.sum_le_sum fun A hA ↦ hsingle A hA
    _ = (C.card : ℝ) * Real.exp (-(k : ℝ) * (t : ℝ) / (Fintype.card U : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Explicit threshold corollary of `lemma_sample`: whenever `C.Nonempty`, `0 < t`, `0 < δ`,
and `(Fintype.card U : ℝ) / t * Real.log (C.card / δ) ≤ k`, the miss probability is at most `δ`. -/
theorem lemma_sample_le_delta {U : Type*} [Fintype U] [Nonempty U]
    (C : Finset (Finset U)) (hC : C.Nonempty) {t : ℕ} (ht_pos : 0 < t)
    (ht : ∀ A ∈ C, t ≤ A.card) {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    (hk : (Fintype.card U : ℝ) / (t : ℝ) * Real.log ((C.card : ℝ) / δ) ≤ (k : ℝ)) :
    let p := Cslib.Probability.PMF.pi (fun _ : Fin k ↦ PMF.uniformOfFintype U)
    (p.toOuterMeasure {ω : Fin k → U | ∃ A ∈ C, ∀ i : Fin k, ω i ∉ A}).toReal ≤ δ := by
  have hbase := lemma_sample C ht k
  have hU_pos : (0 : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos (α := U)
  have htR_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hC.card_pos
  have hexp_arg : -(k : ℝ) * (t : ℝ) / (Fintype.card U : ℝ) ≤ -Real.log ((C.card : ℝ) / δ) := by
    have hmul : Real.log ((C.card : ℝ) / δ) ≤ (k : ℝ) * (t : ℝ) / (Fintype.card U : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hk (div_pos htR_pos hU_pos).le
      have hcancel : (t : ℝ) / (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) / (t : ℝ) *
          Real.log ((C.card : ℝ) / δ)) = Real.log ((C.card : ℝ) / δ) := by
        field_simp [hU_pos.ne', htR_pos.ne']
      rw [hcancel] at h1
      calc Real.log ((C.card : ℝ) / δ)
          ≤ (t : ℝ) / (Fintype.card U : ℝ) * (k : ℝ) := h1
        _ = (k : ℝ) * (t : ℝ) / (Fintype.card U : ℝ) := by ring
    rw [neg_mul, neg_div]
    linarith
  calc ((Cslib.Probability.PMF.pi (fun _ : Fin k ↦ PMF.uniformOfFintype U)).toOuterMeasure
          {ω | ∃ A ∈ C, ∀ i, ω i ∉ A}).toReal
      ≤ (C.card : ℝ) * Real.exp (-(k : ℝ) * (t : ℝ) / (Fintype.card U : ℝ)) := hbase
    _ ≤ (C.card : ℝ) * Real.exp (-Real.log ((C.card : ℝ) / δ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hC_pos.le
    _ = (C.card : ℝ) * ((C.card : ℝ) / δ)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log (div_pos hC_pos hδ)]
    _ = δ := by field_simp [hC_pos.ne', hδ.ne']

end Sampling

/-! ### 2. Additive `+2`-Spanners (`thm:+2u`), `3`-Spanners (`cor:3u`), and `+k`-Spanners -/

section AdditiveSpanners

/-- Deterministic `+2`-spanner protocol given sampled roots `roots : Fin k → Fin n` and light
threshold `τ`: runs Phase 1 (`bbLightCollect`) followed by Synchronized Heavy-Frontier Multi-BFS
(`bbMultiBFS`) and returns the union of `H_pub` and all `k` BFS trees. -/
noncomputable def algPlus2WithRoots (n s τ k : ℕ) (roots : Fin k → Fin n) :
    BlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)) :=
  (bbLightCollect n s τ).bind fun res ↦
    let heavy : Finset (Fin n) := Finset.univ.filter fun u ↦ res.2 u = 0
    (bbMultiBFS n s k (3 * (n / (τ + 1))) res.1 heavy roots).map fun trees ↦
      res.1 ⊔ ⨆ r : Fin k, trees r

private lemma algPlus2WithRoots_isAdditiveSpanner {n s τ k : ℕ} (roots : Fin k → Fin n)
    (D : DistributedGraph s (Fin n))
    (hhit : ∀ u : Fin n, ∀ [Fintype (D.unionGraph.neighborSet u)],
      τ ≤ D.unionGraph.degree u → ∃ r : Fin k, D.unionGraph.Adj u (roots r)) :
    D.unionGraph.IsAdditiveSpanner 2 ((algPlus2WithRoots n s τ k roots).run D) := by
  classical
  set G := D.unionGraph
  set res := (bbLightCollect n s τ).run D
  set H_pub := res.1
  set budget := res.2
  set heavy : Finset (Fin n) := Finset.univ.filter fun u ↦ budget u = 0
  obtain ⟨hHG, hdeg, hmiss⟩ := (bbLightCollect_correct n s τ).2 D
  have hlight : ∀ u v, G.Adj u v → u ∉ heavy → H_pub.Adj u v := by
    intro u v hadj hu
    by_contra hnot
    exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, (hmiss u v hadj hnot).1⟩)
  have hheavy_deg : ∀ v ∈ heavy, τ ≤ G.degree v := by
    intro v hv
    have hb0 : budget v = 0 := (Finset.mem_filter.mp hv).2
    have hHdeg : τ ≤ H_pub.degree v := hdeg v hb0
    have hmono : H_pub.degree v ≤ G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun w hw ↦ by
        simp only [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact hHG hw
    exact hHdeg.trans hmono
  have hbfs := (bbMultiBFS_correct (n := n) (s := s) (k := k)
    (maxHeavy := 3 * (n / (τ + 1))) H_pub heavy roots).2 D hHG hlight
    (fun r S hS ↦ card_heavy_bfs_levels_le G (roots r) τ heavy hheavy_deg S hS)
  set trees := (bbMultiBFS n s k (3 * (n / (τ + 1))) H_pub heavy roots).run D
  set H := H_pub ⊔ ⨆ r : Fin k, trees r
  have hrun_eq : (algPlus2WithRoots n s τ k roots).run D = H := by
    simp only [algPlus2WithRoots, BlackboardProtocol.run_bind, BlackboardProtocol.run_map, H,
      trees, H_pub, heavy, budget, res]
  rw [hrun_eq]
  have hH_le_G : H ≤ G := sup_le hHG (iSup_le fun r ↦ (hbfs r).1)
  refine ⟨hH_le_G, fun u v hreach ↦ ?_⟩
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  by_cases hall_in : ∀ e ∈ p.edges, e ∈ H_pub.edgeSet
  · have htransfer : ∀ {a b : Fin n} (q : G.Walk a b),
        (∀ e ∈ q.edges, e ∈ H_pub.edgeSet) → ∃ q' : H_pub.Walk a b, q'.length = q.length := by
      intro a b q
      induction q with
      | nil => intro _; exact ⟨Walk.nil, rfl⟩
      | @cons x y z hxy rest ih =>
          intro hq
          have hxy' : H_pub.Adj x y := hq s(x, y) (by simp)
          obtain ⟨q', hq'⟩ := ih fun e he ↦ hq e (by simp [he])
          exact ⟨Walk.cons hxy' q', by simp [hq']⟩
    obtain ⟨p', hp'⟩ := htransfer p hall_in
    let pH : H.Walk u v := p'.mapLe le_sup_left
    have hrH : H.Reachable u v := ⟨pH⟩
    have hdH : H.dist u v ≤ G.dist u v := by
      calc H.dist u v ≤ pH.length := H.dist_le pH
        _ = p'.length := Walk.length_mapLe le_sup_left p'
        _ = G.dist u v := by rw [hp', hp]
    refine ⟨hrH, ?_⟩
    have hdR : (H.dist u v : ℝ) ≤ (G.dist u v : ℝ) := by exact_mod_cast hdH
    dsimp only; linarith
  · push Not at hall_in
    obtain ⟨e, he_mem, he_not⟩ := hall_in
    have hex_vert : ∃ u' ∈ p.support, u' ∈ heavy := by
      have hstep : ∀ {a b : Fin n} (q : G.Walk a b),
          e ∈ q.edges → ∃ x y : Fin n, x ∈ q.support ∧ G.Adj x y ∧ s(x, y) = e := by
        intro a b q
        induction q with
        | nil => intro h; simp at h
        | @cons x y z hxy rest ih =>
            intro h
            simp only [Walk.edges_cons, List.mem_cons] at h
            rcases h with rfl | hrest
            · exact ⟨x, y, by simp, hxy, rfl⟩
            · obtain ⟨x', y', hx', hadj', heq'⟩ := ih hrest
              exact ⟨x', y', by simp [hx'], hadj', heq'⟩
      obtain ⟨x, y, hx_supp, hadj, heq⟩ := hstep p he_mem
      have hnot_H : ¬ H_pub.Adj x y := fun hxy ↦ he_not (by rw [← heq]; exact hxy)
      exact ⟨x, hx_supp, Finset.mem_filter.mpr ⟨Finset.mem_univ x, (hmiss x y hadj hnot_H).1⟩⟩
    obtain ⟨u', hu'_supp, hu'_heavy⟩ := hex_vert
    have hdeg_u' : τ ≤ G.degree u' := hheavy_deg u' hu'_heavy
    obtain ⟨r, hr_adj⟩ := hhit u' hdeg_u'
    set x := roots r
    have hTr_le_H : trees r ≤ H := le_trans (le_iSup trees r) le_sup_right
    have hsplit_dist : G.dist u u' + G.dist u' v = G.dist u v := by
      let p1 := p.takeUntil u' hu'_supp
      let p2 := p.dropUntil u' hu'_supp
      have hlen_sum : p1.length + p2.length = p.length := by
        rw [← Walk.length_append, Walk.take_spec p hu'_supp]
      have hru1 : G.Reachable u u' := ⟨p1⟩
      have hru2 : G.Reachable u' v := ⟨p2⟩
      have hle1 : G.dist u u' + G.dist u' v ≤ G.dist u v := by
        calc G.dist u u' + G.dist u' v ≤ p1.length + p2.length :=
              Nat.add_le_add (G.dist_le p1) (G.dist_le p2)
          _ = G.dist u v := by rw [hlen_sum, hp]
      have hge1 : G.dist u v ≤ G.dist u u' + G.dist u' v := by
        have htri : G.edist u v ≤ G.edist u u' + G.edist u' v := G.edist_triangle
        rw [← hreach.coe_dist_eq_edist, ← hru1.coe_dist_eq_edist,
          ← hru2.coe_dist_eq_edist, ← Nat.cast_add] at htri
        exact Nat.cast_le.mp htri
      exact le_antisymm hle1 hge1
    have hru' : G.Reachable u u' := ⟨p.takeUntil u' hu'_supp⟩
    have hu'v : G.Reachable u' v := ⟨p.dropUntil u' hu'_supp⟩
    have hux_ed : H.edist u x ≤ ((G.dist u u' + 1 : ℕ) : ℕ∞) := by
      calc H.edist u x
          ≤ (trees r).edist u x := SimpleGraph.edist_anti hTr_le_H
        _ = (trees r).edist x u := SimpleGraph.edist_comm
        _ = G.edist x u := (hbfs r).2 u
        _ = G.edist u x := SimpleGraph.edist_comm
        _ ≤ G.edist u u' + G.edist u' x := G.edist_triangle
        _ = ((G.dist u u' + 1 : ℕ) : ℕ∞) := by
            rw [← hru'.coe_dist_eq_edist, SimpleGraph.edist_eq_one_iff_adj.mpr hr_adj]; simp
    have hxv_ed : H.edist x v ≤ ((G.dist u' v + 1 : ℕ) : ℕ∞) := by
      calc H.edist x v
          ≤ (trees r).edist x v := SimpleGraph.edist_anti hTr_le_H
        _ = G.edist x v := (hbfs r).2 v
        _ ≤ G.edist x u' + G.edist u' v := G.edist_triangle
        _ = ((G.dist u' v + 1 : ℕ) : ℕ∞) := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr hr_adj.symm, ← hu'v.coe_dist_eq_edist,
              add_comm]; simp
    have huv_ed : H.edist u v ≤ ((G.dist u v + 2 : ℕ) : ℕ∞) := by
      calc H.edist u v
          ≤ H.edist u x + H.edist x v := H.edist_triangle
        _ ≤ ((G.dist u u' + 1 : ℕ) : ℕ∞) + ((G.dist u' v + 1 : ℕ) : ℕ∞) :=
            add_le_add hux_ed hxv_ed
        _ = ((G.dist u v + 2 : ℕ) : ℕ∞) := by
            rw [← Nat.cast_add]; congr 1; omega
    have hrH : H.Reachable u v :=
      SimpleGraph.edist_ne_top_iff_reachable.mp
        (ne_top_of_le_ne_top (ENat.natCast_ne_top _) huv_ed)
    refine ⟨hrH, ?_⟩
    rw [← hrH.coe_dist_eq_edist] at huv_ed
    have hdH : H.dist u v ≤ G.dist u v + 2 := Nat.cast_le.mp huv_ed
    dsimp only
    exact_mod_cast hdH

/-- **Theorem `thm:+2u` (`main.tex:828`)**: Unconditional randomized blackboard protocol
(working identically with or without edge duplication) for constructing an additive `+2`-spanner
on `n` vertices across `s` sites.
For any `n ≥ 1`, light threshold `τ` (take `τ = Nat.sqrt (n + s)`), and sample count `k`, the
protocol has worst-case communication cost at most
`s + (n * τ + 1) * (1 + edgePairBits n) + (3 * (n / (τ + 1)) + 2) * s +
(k * n + 1) * (1 + multiEdgeBits k n)` bits (`O~(s + n * √(n + s))` when
`k = ⌈(n / τ) * log (n / δ)⌉`), and outputs an additive `+2`-spanner of `D.unionGraph` with
probability at least `1 - n * exp (-k * τ / n)`. -/
theorem thm_plus2_upper {n s τ k : ℕ} (hn : 0 < n) :
    ∃ P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)),
      P.cost ≤
        (s + (n * τ + 1) * (1 + edgePairBits n)) +
          ((3 * (n / (τ + 1)) + 2) * s + (k * n + 1) * (1 + multiEdgeBits k n)) ∧
      ∀ D : DistributedGraph s (Fin n),
        1 - (n : ℝ) * Real.exp (-(k : ℝ) * (τ : ℝ) / (n : ℝ)) ≤
          P.probSatisfies D (fun H ↦ D.unionGraph.IsAdditiveSpanner 2 H) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin (n ^ k)) := ⟨⟨0, pow_pos hn k⟩⟩
  let e : (Fin k → Fin n) ≃ Fin (n ^ k) :=
    (Fintype.equivFin (Fin k → Fin n)).trans
      (finCongr (by simp [Fintype.card_fin]))
  let P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)) :=
    { numCoins := n ^ k
      dist := PMF.uniformOfFintype (Fin (n ^ k))
      proto := fun c ↦ algPlus2WithRoots n s τ k (e.symm c) }
  refine ⟨P, ?_, fun D ↦ ?_⟩
  · rw [P.cost_le_iff]
    intro c
    have h1 := (bbLightCollect_correct n s τ).1
    have hbind := BlackboardProtocol.depth_bind_le (bbLightCollect n s τ)
      (fun res ↦
        let heavy : Finset (Fin n) := Finset.univ.filter fun u ↦ res.2 u = 0
        (bbMultiBFS n s k (3 * (n / (τ + 1))) res.1 heavy (e.symm c)).map fun trees ↦
          res.1 ⊔ ⨆ r : Fin k, trees r)
      (d := (3 * (n / (τ + 1)) + 2) * s + (k * n + 1) * (1 + multiEdgeBits k n))
      (fun res ↦ by
        dsimp only
        have hmap := BlackboardProtocol.depth_map_le
          (fun trees : Fin k → SimpleGraph (Fin n) ↦ res.1 ⊔ ⨆ r : Fin k, trees r)
          (bbMultiBFS n s k (3 * (n / (τ + 1))) res.1 (Finset.univ.filter fun u ↦ res.2 u = 0)
            (e.symm c))
        have h2 := (bbMultiBFS_correct (n := n) (s := s) (k := k)
          (maxHeavy := 3 * (n / (τ + 1))) res.1 (Finset.univ.filter fun u ↦ res.2 u = 0)
          (e.symm c)).1
        omega)
    change (algPlus2WithRoots n s τ k (e.symm c)).depth ≤ _
    dsimp only [algPlus2WithRoots] at hbind ⊢
    omega
  · set G := D.unionGraph
    let C : Finset (Finset (Fin n)) :=
      (Finset.univ.filter fun u : Fin n ↦ τ ≤ G.degree u).image fun u ↦ G.neighborFinset u
    have hC_card : C.card ≤ n := by
      calc C.card ≤ (Finset.univ.filter fun u : Fin n ↦ τ ≤ G.degree u).card :=
            Finset.card_image_le
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := Fintype.card_fin n
    have hC_size : ∀ A ∈ C, τ ≤ A.card := by
      intro A hA
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hA
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.mem_filter.mp hu).2
    have hsamp := lemma_sample C hC_size k
    rw [Fintype.card_fin] at hsamp
    let p := Cslib.Probability.PMF.pi (fun _ : Fin k ↦ PMF.uniformOfFintype (Fin n))
    have hfail_le_miss :
        1 - P.probSatisfies D (fun H ↦ G.IsAdditiveSpanner 2 H) ≤
          (p.toOuterMeasure {ω : Fin k → Fin n | ∃ A ∈ C, ∀ i : Fin k, ω i ∉ A}).toReal := by
      rw [P.one_sub_probSatisfies_eq, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      have hprob_P : ∀ c : Fin (n ^ k),
          ((PMF.uniformOfFintype (Fin (n ^ k))) c).toReal = ((n : ℝ) ^ k)⁻¹ := by
        intro c
        simp [PMF.uniformOfFintype_apply, Fintype.card_fin]
      have hprob_p : ∀ ω : Fin k → Fin n, (p ω).toReal = ((n : ℝ) ^ k)⁻¹ := by
        intro ω
        simp [p, Cslib.Probability.PMF.pi_apply, PMF.uniformOfFintype_apply, Finset.prod_const,
          Fintype.card_fin, inv_pow]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      simp only [Equiv.symm_apply_apply, P, hprob_P, hprob_p, Set.mem_ofPred_eq]
      by_cases hgood : G.IsAdditiveSpanner 2 ((algPlus2WithRoots n s τ k ω).run D)
      · simp only [hgood, not_true_eq_false, ↓reduceIte]
        split_ifs <;> positivity
      · have hmiss_ω : ∃ A ∈ C, ∀ i : Fin k, ω i ∉ A := by
          by_contra hhit_all
          push Not at hhit_all
          apply hgood
          refine algPlus2WithRoots_isAdditiveSpanner ω D fun u _ hu ↦ ?_
          have hmem : G.neighborFinset u ∈ C :=
            Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, by
              convert hu⟩, by ext w; simp [SimpleGraph.mem_neighborFinset]⟩
          obtain ⟨r, hr⟩ := hhit_all (G.neighborFinset u) hmem
          exact ⟨r, (SimpleGraph.mem_neighborFinset G u (ω r)).mp hr⟩
        simp only [hgood, not_false_eq_true, hmiss_ω, ↓reduceIte, le_refl]
    have hfail_ub : 1 - P.probSatisfies D (fun H ↦ G.IsAdditiveSpanner 2 H) ≤
        (n : ℝ) * Real.exp (-(k : ℝ) * (τ : ℝ) / (n : ℝ)) :=
      calc 1 - P.probSatisfies D (fun H ↦ G.IsAdditiveSpanner 2 H)
          ≤ (p.toOuterMeasure {ω : Fin k → Fin n | ∃ A ∈ C, ∀ i : Fin k, ω i ∉ A}).toReal :=
            hfail_le_miss
        _ ≤ (C.card : ℝ) * Real.exp (-(k : ℝ) * (τ : ℝ) / (n : ℝ)) := hsamp
        _ ≤ (n : ℝ) * Real.exp (-(k : ℝ) * (τ : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hC_card) (Real.exp_pos _).le
    linarith

/-- Every additive `+2`-spanner of an unweighted graph is a multiplicative `3`-spanner. -/
theorem isMultSpanner_three_of_isAdditiveSpanner_two {V : Type*} {G H : SimpleGraph V}
    (h : G.IsAdditiveSpanner 2 H) : G.IsMultSpanner 3 H := by
  refine ⟨h.1, fun u v hreach ↦ ?_⟩
  obtain ⟨hrH, hd⟩ := h.2 u v hreach
  refine ⟨hrH, ?_⟩
  by_cases huv : u = v
  · subst huv; simp
  · have hpos : 1 ≤ G.dist u v := Nat.succ_le_of_lt (hreach.pos_dist_of_ne huv)
    have hposR : (1 : ℝ) ≤ (G.dist u v : ℝ) := by exact_mod_cast hpos
    dsimp only at hd ⊢
    linarith

/-- Every additive `+2`-spanner is an additive `+a`-spanner for every `a ≥ 2`. -/
theorem isAdditiveSpanner_of_two_le {V : Type*} {G H : SimpleGraph V} {a : ℝ} (ha : 2 ≤ a)
    (h : G.IsAdditiveSpanner 2 H) : G.IsAdditiveSpanner a H := by
  refine ⟨h.1, fun u v hreach ↦ ?_⟩
  obtain ⟨hrH, hd⟩ := h.2 u v hreach
  refine ⟨hrH, ?_⟩
  dsimp only at hd ⊢
  linarith

/-- **Corollary `cor:3u` (`main.tex:862`)**: Randomized blackboard protocol (with or without
duplication) constructing a multiplicative `3`-spanner in `O~(s + n * √(n + s))` bits. -/
theorem cor_3u {n s τ k : ℕ} (hn : 0 < n) :
    ∃ P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)),
      P.cost ≤
        (s + (n * τ + 1) * (1 + edgePairBits n)) +
          ((3 * (n / (τ + 1)) + 2) * s + (k * n + 1) * (1 + multiEdgeBits k n)) ∧
      ∀ D : DistributedGraph s (Fin n),
        1 - (n : ℝ) * Real.exp (-(k : ℝ) * (τ : ℝ) / (n : ℝ)) ≤
          P.probSatisfies D (fun H ↦ D.unionGraph.IsMultSpanner 3 H) := by
  obtain ⟨P, hcost, hprob⟩ := thm_plus2_upper (n := n) (s := s) (τ := τ) (k := k) hn
  exact ⟨P, hcost, fun D ↦ (hprob D).trans
    (P.probSatisfies_mono D fun _ h ↦ isMultSpanner_three_of_isAdditiveSpanner_two h)⟩

/-- **Theorem `thm:+kub` (`main.tex:910`)**: Randomized blackboard protocol (with or without
duplication) constructing an additive `+a`-spanner (for any `a ≥ 2`) in `O~(s + n * √(n + s))`
bits. -/
theorem thm_plus_k_upper {n s τ k : ℕ} {a : ℝ} (hn : 0 < n) (ha : 2 ≤ a) :
    ∃ P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)),
      P.cost ≤
        (s + (n * τ + 1) * (1 + edgePairBits n)) +
          ((3 * (n / (τ + 1)) + 2) * s + (k * n + 1) * (1 + multiEdgeBits k n)) ∧
      ∀ D : DistributedGraph s (Fin n),
        1 - (n : ℝ) * Real.exp (-(k : ℝ) * (τ : ℝ) / (n : ℝ)) ≤
          P.probSatisfies D (fun H ↦ D.unionGraph.IsAdditiveSpanner a H) := by
  obtain ⟨P, hcost, hprob⟩ := thm_plus2_upper (n := n) (s := s) (τ := τ) (k := k) hn
  exact ⟨P, hcost, fun D ↦ (hprob D).trans
    (P.probSatisfies_mono D fun _ h ↦ isAdditiveSpanner_of_two_le ha h)⟩

end AdditiveSpanners

end Papers.arxiv_2302_09652
