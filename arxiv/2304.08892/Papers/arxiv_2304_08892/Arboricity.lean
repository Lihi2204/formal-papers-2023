module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Haeupler, D Ellis Hershkowitz,
   Zihan Tan, "Parallel Greedy Spanners", arXiv:2304.08892, https://arxiv.org/abs/2304.08892.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08892.Defs
public import Papers.arxiv_2304_08892.NashWilliams
public import Papers.arxiv_2304_08892.RoutableSubgraph
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding the Arboricity of Parallel Greedy Graphs (`arXiv:2304.08892`, Section 5.2)

This module formalizes Section 5.2 of Haeupler, Hershkowitz, and Tan, *Parallel Greedy Spanners*
(`arXiv:2304.08892`):

## Main results

* `Papers.«arxiv-2304.08892».IsPGGraph.subgraph`, `Papers.«arxiv-2304.08892».IsPGGraph.induce`,
  `Papers.«arxiv-2304.08892».IsPGGraph.of_le`: Lemma 5 (`\label{lem: pg subgraph}`,
  `main.tex:694-697`).
* `Papers.«arxiv-2304.08892».pgArboricityConst`,
  `Papers.«arxiv-2304.08892».t_pg_arboricity_bound`: Theorem 4 (`\label{thm: main}`,
  `main.tex:621-623`).
-/

public section

open scoped ENNReal Finset SimpleGraph

namespace Papers.arxiv_2304_08892

variable {V : Type*}

/-! ### 2. Subgraph Closure of `t`-`pg` Graphs (`\label{lem: pg subgraph}`) -/

/-- **Lemma 5 (`\label{lem: pg subgraph}`, `main.tex:694-697`)**: every subgraph `H` of a `t`-`pg`
graph `G` is also a `t`-`pg` graph. -/
theorem IsPGGraph.subgraph {t : ℕ} {G : SimpleGraph V} (hG : IsPGGraph t G) (H : G.Subgraph) :
    IsPGGraph t H.coe := by
  classical
  obtain ⟨seq, hseq, hunion⟩ := isPGGraph_iff.mp hG
  rw [isPGSequence_iff] at hseq
  let seq' : List (Set (Sym2 H.verts)) :=
    seq.map fun E ↦ {e : Sym2 H.verts | Sym2.map Subtype.val e ∈ E ∧ e ∈ H.coe.edgeSet}
  rw [isPGGraph_iff]
  refine ⟨seq', ?_, ?_⟩
  · rw [isPGSequence_iff]
    intro i
    have hi_len : i.1 < seq.length := by simpa [seq'] using i.2
    let i₀ : Fin seq.length := ⟨i.1, hi_len⟩
    have hget : seq'.get i =
        {e : Sym2 H.verts | Sym2.map Subtype.val e ∈ seq.get i₀ ∧ e ∈ H.coe.edgeSet} := by
      simp [seq', i₀]
    constructor
    · rw [isEdgeMatching_iff]
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩ ↦ ?_⟩
      · rw [hget] at he
        have heH : e ∈ H.coe.edgeSet := he.2
        induction e using Sym2.ind with
        | _ a b => exact H.coe.ne_of_adj heH
      · rw [hget] at he₁ he₂
        have hm := (isEdgeMatching_iff.mp (hseq i₀).1).2
        have hne' : Sym2.map Subtype.val e₁ ≠ Sym2.map Subtype.val e₂ :=
          fun h ↦ hne (Sym2.map.injective Subtype.val_injective h)
        exact hm _ he₁.1 _ he₂.1 hne' v.1
          ⟨Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩, Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩⟩
    · intro u v huv
      rw [hget] at huv
      have huv₀ : s(u.1, v.1) ∈ seq.get i₀ := by simpa using huv.1
      have hgt : (t : ℕ∞) < (prefixGraph seq i.1).edist u.1 v.1 := (hseq i₀).2 u.1 v.1 huv₀
      -- Map walks in prefixGraph seq' i.1 to prefixGraph seq i.1 via Subtype.val.
      let hhom : prefixGraph seq' i.1 →g prefixGraph seq i.1 :=
        { toFun := Subtype.val
          map_rel' := by
            intro a b hab
            rw [prefixGraph_adj_iff] at hab ⊢
            obtain ⟨⟨j, hj⟩, hne⟩ := hab
            have hj_len : j.1 < min i.1 seq.length := by simpa [seq'] using j.2
            have hj_seq : j.1 < seq.length := lt_of_lt_of_le hj_len (Nat.min_le_right _ _)
            have hgetj : seq'.get ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right _ _)⟩ =
                {e : Sym2 H.verts |
                  Sym2.map Subtype.val e ∈ seq.get ⟨j.1, hj_seq⟩ ∧ e ∈ H.coe.edgeSet} := by
              simp [seq']
            rw [hgetj] at hj
            exact ⟨⟨⟨j.1, hj_len⟩, by simpa using hj.1⟩, fun h ↦ hne (Subtype.ext h)⟩ }
      have hle : (prefixGraph seq i.1).edist u.1 v.1 ≤ (prefixGraph seq' i.1).edist u v := by
        by_cases htop : (prefixGraph seq' i.1).edist u v = ⊤
        · rw [htop]; exact le_top
        · obtain ⟨p, hp⟩ := (prefixGraph seq' i.1).exists_walk_of_edist_ne_top htop
          rw [← hp]
          change (prefixGraph seq i.1).edist (hhom u) (hhom v) ≤ (p.length : ℕ∞)
          exact (SimpleGraph.edist_le (p.map hhom)).trans (by rw [SimpleGraph.Walk.length_map])
      exact lt_of_lt_of_le hgt hle
  · ext u v
    rw [unionGraph_adj_iff]
    constructor
    · rintro ⟨⟨j, hj⟩, _⟩
      have hj_len : j.1 < seq.length := by simpa [seq'] using j.2
      have hgetj : seq'.get j =
          {e : Sym2 H.verts |
            Sym2.map Subtype.val e ∈ seq.get ⟨j.1, hj_len⟩ ∧ e ∈ H.coe.edgeSet} := by
        simp [seq']
      rw [hgetj] at hj
      exact hj.2
    · intro huv
      have huvG : G.Adj u.1 v.1 := H.adj_sub huv
      have huvU : (unionGraph seq).Adj u.1 v.1 := by rwa [hunion]
      rw [unionGraph_adj_iff] at huvU
      obtain ⟨⟨j, hj⟩, hne⟩ := huvU
      have hj_len : j.1 < seq'.length := by simp [seq']
      refine ⟨⟨⟨j.1, hj_len⟩, ?_⟩, fun h ↦ hne (congrArg Subtype.val h)⟩
      have hgetj : seq'.get ⟨j.1, hj_len⟩ =
          {e : Sym2 H.verts | Sym2.map Subtype.val e ∈ seq.get j ∧ e ∈ H.coe.edgeSet} := by
        simp [seq']
      rw [hgetj]
      exact ⟨by simpa using hj, huv⟩

/-- Induced subgraphs of `t`-`pg` graphs are `t`-`pg`. -/
theorem IsPGGraph.induce {t : ℕ} {G : SimpleGraph V} (hG : IsPGGraph t G) (U : Set V) :
    IsPGGraph t (G.induce U) := by
  have hEq : (SimpleGraph.Subgraph.induce (⊤ : G.Subgraph) U).coe = G.induce U := by
    ext a b
    have ha : a.1 ∈ U := a.2
    have hb : b.1 ∈ U := b.2
    simp [SimpleGraph.Subgraph.coe_adj, ha, hb]
    rfl
  rw [← hEq]
  exact hG.subgraph (SimpleGraph.Subgraph.induce (⊤ : G.Subgraph) U)

/-- Spanning subgraphs of `t`-`pg` graphs are `t`-`pg`. -/
theorem IsPGGraph.of_le {t : ℕ} {H G : SimpleGraph V} (hG : IsPGGraph t G) (hHG : H ≤ G) :
    IsPGGraph t H := by
  classical
  obtain ⟨seq, hseq, hunion⟩ := isPGGraph_iff.mp hG
  rw [isPGSequence_iff] at hseq
  let seq' : List (Set (Sym2 V)) := seq.map fun E ↦ E ∩ H.edgeSet
  rw [isPGGraph_iff]
  refine ⟨seq', ?_, ?_⟩
  · rw [isPGSequence_iff]
    intro i
    have hi_len : i.1 < seq.length := by simpa [seq'] using i.2
    let i₀ : Fin seq.length := ⟨i.1, hi_len⟩
    have hget : seq'.get i = seq.get i₀ ∩ H.edgeSet := by simp [seq', i₀]
    constructor
    · rw [hget]
      exact (hseq i₀).1.subset Set.inter_subset_left
    · intro u v huv
      rw [hget] at huv
      have hgt : (t : ℕ∞) < (prefixGraph seq i.1).edist u v := (hseq i₀).2 u v huv.1
      have hle_g : prefixGraph seq' i.1 ≤ prefixGraph seq i.1 := by
        intro a b hab
        rw [prefixGraph_adj_iff] at hab ⊢
        obtain ⟨⟨j, hj⟩, hne⟩ := hab
        have hj_len : j.1 < min i.1 seq.length := by simpa [seq'] using j.2
        have hj_seq : j.1 < seq.length := lt_of_lt_of_le hj_len (Nat.min_le_right _ _)
        have hgetj : seq'.get ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right _ _)⟩ =
            seq.get ⟨j.1, hj_seq⟩ ∩ H.edgeSet := by simp [seq']
        rw [hgetj] at hj
        exact ⟨⟨⟨j.1, hj_len⟩, hj.1⟩, hne⟩
      have hle : (prefixGraph seq i.1).edist u v ≤ (prefixGraph seq' i.1).edist u v :=
        SimpleGraph.edist_anti hle_g
      exact lt_of_lt_of_le hgt hle
  · ext u v
    rw [unionGraph_adj_iff]
    constructor
    · rintro ⟨⟨j, hj⟩, _⟩
      have hj_len : j.1 < seq.length := by simpa [seq'] using j.2
      have hgetj : seq'.get j = seq.get ⟨j.1, hj_len⟩ ∩ H.edgeSet := by simp [seq']
      rw [hgetj] at hj
      exact hj.2
    · intro huv
      have huvG : G.Adj u v := hHG huv
      rw [← hunion, unionGraph_adj_iff] at huvG
      obtain ⟨⟨j, hj⟩, hne⟩ := huvG
      have hj_len : j.1 < seq'.length := by simp [seq']
      refine ⟨⟨⟨j.1, hj_len⟩, ?_⟩, hne⟩
      have hgetj : seq'.get ⟨j.1, hj_len⟩ = seq.get j ∩ H.edgeSet := by simp [seq']
      rw [hgetj]
      exact ⟨hj, huv⟩

/-! ### 3. Arboricity Bound for `t`-`pg` Graphs (`\label{thm: main}`, `main.tex:621-623`) -/

/-- Universal exponent constant `C = 200000000` for Theorem 4 (`\label{thm: main}`, `main.tex:622`)
and Theorem 1 (`\label{thm:main}`, `main.tex:229`). -/
def pgArboricityConst : ℝ := 200000000

/-- Exact value of `pgArboricityConst`. -/
lemma pgArboricityConst_eq : pgArboricityConst = 200000000 := by
  unfold pgArboricityConst; rfl

/-- Positivity of `pgArboricityConst`. -/
lemma pgArboricityConst_pos : 0 < pgArboricityConst := by
  unfold pgArboricityConst; norm_num

/-- Intermediate arboricity bound `arboricity G ≤ 2 * δ` directly matching the contradiction
argument of `main.tex:742-756`. -/
private lemma arboricity_le_two_delta [Fintype V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) {t : ℕ} (ht : 2 ≤ t)
    (hpg : IsPGGraph t G) :
    let n : ℝ := Fintype.card V
    let φ : ℝ := 1 / (2 * (t : ℝ) * n ^ (expanderDecompConst / (t : ℝ)) * Real.log n)
    let δ : ℝ := 4 * flowRoutingConst * (t : ℝ) * Real.log n / φ ^ 2
    (arboricity G : ℝ) ≤ 2 * δ := by
  classical
  intro n φ δ
  have hn_real : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hn_pos : 0 < n := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hφ_pos : 0 < φ := by dsimp [φ]; positivity
  have hδ_pos : 0 < δ := by dsimp [δ]; have := flowRoutingConst_pos; positivity
  by_contra hgt
  push Not at hgt
  -- Step 1: Extract induced subgraph H = G[U] of minimum degree ≥ arboricity G / 2 > δ.
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨U, hU_ne, hU_deg⟩ := exists_induce_minDeg_ge_half_arboricity G
  let H : SimpleGraph U := G.induce (U : Set V)
  have hH_minDeg_n : ∀ u : U, δ < ((H.neighborSet u).ncard : ℝ) := fun u ↦ by
    have h1 := hU_deg u
    linarith
  -- Step 2: |U| ≥ 2 and δ(|U|) ≤ δ(n), so Lemma 1 applies to H!
  have hU_ge2 : 2 ≤ Fintype.card U := by
    obtain ⟨u₀, hu₀⟩ := hU_ne
    have hdeg_pos : 0 < (H.neighborSet ⟨u₀, hu₀⟩).ncard := by
      have : (0 : ℝ) < ((H.neighborSet ⟨u₀, hu₀⟩).ncard : ℝ) := lt_trans hδ_pos (hH_minDeg_n _)
      exact_mod_cast this
    obtain ⟨w, hw⟩ := (Set.ncard_pos (Set.toFinite _)).mp hdeg_pos
    have hne : (⟨u₀, hu₀⟩ : U) ≠ w := H.ne_of_adj hw
    exact Fintype.one_lt_card_iff.mpr ⟨⟨u₀, hu₀⟩, w, hne⟩
  have hH_minDeg_U : ∀ u : U,
      let nU : ℝ := Fintype.card U
      let φU : ℝ := 1 / (2 * (t : ℝ) * nU ^ (expanderDecompConst / (t : ℝ)) * Real.log nU)
      let δU : ℝ := 4 * flowRoutingConst * (t : ℝ) * Real.log nU / φU ^ 2
      δU ≤ ((H.neighborSet u).ncard : ℝ) := by
    intro u nU φU δU
    have hnU_le : nU ≤ n := by
      dsimp only [nU, n]; rw [Fintype.card_coe]; exact_mod_cast Finset.card_le_univ U
    have hnU_ge2 : (2 : ℝ) ≤ nU := by dsimp only [nU]; exact_mod_cast hU_ge2
    have hlogU_pos : 0 < Real.log nU := Real.log_pos (by linarith)
    have hlog_le : Real.log nU ≤ Real.log n := Real.log_le_log (by linarith) hnU_le
    have hrpow_le : nU ^ (expanderDecompConst / (t : ℝ)) ≤ n ^ (expanderDecompConst / (t : ℝ)) :=
      Real.rpow_le_rpow (by linarith) hnU_le (div_nonneg expanderDecompConst_pos.le ht_pos.le)
    have hφ_le : φ ≤ φU := by
      dsimp only [φ, φU]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h1 : 2 * (t : ℝ) * nU ^ (expanderDecompConst / (t : ℝ)) ≤
          2 * (t : ℝ) * n ^ (expanderDecompConst / (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      exact mul_le_mul h1 hlog_le hlogU_pos.le (by positivity)
    have hδU_le : δU ≤ δ := by
      dsimp only [δU, δ]
      have hnum : 4 * flowRoutingConst * (t : ℝ) * Real.log nU ≤
          4 * flowRoutingConst * (t : ℝ) * Real.log n :=
        mul_le_mul_of_nonneg_left hlog_le (by have := flowRoutingConst_pos; positivity)
      have hden : φ ^ 2 ≤ φU ^ 2 := by nlinarith
      exact div_le_div₀ (by have := flowRoutingConst_pos; positivity) hnum (by positivity) hden
    exact hδU_le.trans (hH_minDeg_n u).le
  -- Step 3: Apply Lemma 1 to H to get nonempty subgraph H' with routable matchings.
  obtain ⟨H', hH'_ne, _, hH'_rout⟩ :=
    exists_highMinDeg_routable_subgraph H hU_ge2 ht hH_minDeg_U
  set nU : ℝ := (Fintype.card U : ℝ)
  set φU : ℝ := 1 / (2 * (t : ℝ) * nU ^ (expanderDecompConst / (t : ℝ)) * Real.log nU)
  set δU : ℝ := 4 * flowRoutingConst * (t : ℝ) * Real.log nU / φU ^ 2
  set δ' : ℝ := (φU / (2 * (t : ℝ))) * δU
  have hδ'_pos : 0 < δ' := by
    have hnU_ge2 : (2 : ℝ) ≤ nU := by dsimp only [nU]; exact_mod_cast hU_ge2
    have hlogU_pos : 0 < Real.log nU := Real.log_pos (by linarith)
    have hφU_pos : 0 < φU := by dsimp [φU]; positivity
    have hδU_pos : 0 < δU := by dsimp [δU]; have := flowRoutingConst_pos; positivity
    dsimp [δ']; positivity
  -- Step 4: H'.coe is t-pg by Lemma 5; take the last nonempty matching M in its t-pg sequence.
  have hH'_pg : IsPGGraph t H'.coe := (hpg.induce (U : Set V)).subgraph H'
  obtain ⟨seq, hseq, hunion⟩ := isPGGraph_iff.mp hH'_pg
  rw [isPGSequence_iff] at hseq
  let nonEmptyIdxs : Finset (Fin seq.length) :=
    Finset.univ.filter fun i ↦ (seq.get i).Nonempty
  have hNE_ne : nonEmptyIdxs.Nonempty := by
    obtain ⟨e₀, he₀⟩ := hH'_ne
    induction e₀ using Sym2.ind with
    | _ a b =>
      have ha : a ∈ H'.verts := H'.edge_vert he₀
      have hb : b ∈ H'.verts := H'.edge_vert he₀.symm
      have hadj : H'.coe.Adj ⟨a, ha⟩ ⟨b, hb⟩ := he₀
      rw [← hunion, unionGraph_adj_iff] at hadj
      obtain ⟨⟨j, hj⟩, _⟩ := hadj
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hj⟩⟩⟩
  obtain ⟨i_last, hi_mem, hi_max⟩ :=
    Finset.exists_max_image nonEmptyIdxs (fun i : Fin seq.length ↦ i.1) hNE_ne
  let M : Set (Sym2 H'.verts) := seq.get i_last
  have hM_ne : M.Nonempty := (Finset.mem_filter.mp hi_mem).2
  have hM_match : IsEdgeMatching H'.coe M := by
    rw [isEdgeMatching_iff]
    refine ⟨fun e he ↦ ?_, (isEdgeMatching_iff.mp (hseq i_last).1).2⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hne : x ≠ y := (isEdgeMatching_iff.mp (hseq i_last).1).1 he
      rw [← hunion]
      change (unionGraph seq).Adj x y
      rw [unionGraph_adj_iff]
      exact ⟨⟨i_last, he⟩, hne⟩
  -- Every edge of H'.coe outside M lies in prefixGraph seq i_last.1.
  have hdel_le_pref : H'.coe.deleteEdges M ≤ prefixGraph seq i_last.1 := by
    intro x y hxy
    rw [SimpleGraph.deleteEdges_adj] at hxy
    have hadj := hxy.1
    rw [← hunion, unionGraph_adj_iff] at hadj
    obtain ⟨⟨j, hj⟩, hne⟩ := hadj
    have hj_ne : j ∈ nonEmptyIdxs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s(x, y), hj⟩⟩
    have hj_le : j.1 ≤ i_last.1 := hi_max j hj_ne
    have hj_lt : j.1 < i_last.1 := by
      rcases lt_or_eq_of_le hj_le with hlt | heq
      · exact hlt
      · exfalso
        have hj_eq : j = i_last := Fin.ext heq
        rw [hj_eq] at hj
        exact hxy.2 hj
    rw [prefixGraph_adj_iff]
    exact ⟨⟨⟨j.1, lt_min hj_lt j.2⟩, hj⟩, hne⟩
  -- Hence every edge {x, y} ∈ M has distance > t in H'.coe.deleteEdges M.
  have hM_dist : ∀ x y : H'.verts, s(x, y) ∈ M →
      (t : ℕ∞) < (H'.coe.deleteEdges M).edist x y := fun x y hxy ↦
    lt_of_lt_of_le ((hseq i_last).2 x y hxy) (SimpleGraph.edist_anti hdel_le_pref)
  -- Step 5: Construct a δ'-matching demand D_M oriented via an injection idx : H'.verts ↪ ℕ.
  let idx : H'.verts ≃ Fin (Fintype.card H'.verts) := Fintype.equivFin H'.verts
  let D_M : Demand H'.verts :=
    { val := fun x y ↦ if s(x, y) ∈ M ∧ (idx x).1 < (idx y).1 then δ' else 0
      nonneg := fun x y ↦ by split_ifs <;> [exact hδ'_pos.le; exact le_rfl] }
  have hDM_match : IsMatchingDemand M δ' D_M := by
    rw [isMatchingDemand_iff]
    constructor
    · intro x y hxy hne
      have hne_idx : (idx x).1 ≠ (idx y).1 := fun h ↦ hne (idx.injective (Fin.ext h))
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · left
        have hnot : ¬ (idx y).1 < (idx x).1 := not_lt.mpr hlt.le
        simp [D_M, hxy, hlt, hnot]
      · right
        have hnot : ¬ (idx x).1 < (idx y).1 := not_lt.mpr hgt.le
        have hsym : s(y, x) ∈ M := by rwa [Sym2.eq_swap]
        simp [D_M, hsym, hgt, hnot]
    · intro x y hor
      rcases hor with hnot | rfl
      · simp [D_M, hnot]
      · simp [D_M]
  -- Step 6: Route D_M with congestion ≤ δ' / 2 and dilation ≤ t, then double-count flow on M!
  have hrout := (isMatchingRoutable_iff.mp (hH'_rout M hM_match)) D_M hDM_match
  rw [isRoutable_iff] at hrout
  obtain ⟨F, hFcong, hFdil, hFrouted⟩ := hrout
  let _ : ∀ x y : H'.verts, Fintype (H'.coe.Path x y) := fun _ _ ↦ Fintype.ofFinite _
  -- Compute D_M.size = M.ncard * δ'.
  let Mfin : Finset (Sym2 H'.verts) := H'.coe.edgeFinset.filter (· ∈ M)
  have hMfin_coe : (Mfin : Set (Sym2 H'.verts)) = M := by
    ext e
    simp only [Mfin, Finset.coe_filter, Set.mem_ofPred_eq, SimpleGraph.mem_edgeFinset,
      and_iff_right_iff_imp]
    exact fun he ↦ (isEdgeMatching_iff.mp hM_match).1 he
  have hMfin_pos : 0 < Mfin.card := by
    obtain ⟨e, he⟩ := hM_ne
    exact Finset.card_pos.mpr ⟨e, by rw [← Finset.mem_coe, hMfin_coe]; exact he⟩
  have hDsize : D_M.size = (Mfin.card : ℝ) * δ' := by
    rw [Demand.size_eq_sum]
    have hpair : ∑ x : H'.verts, ∑ y : H'.verts, D_M.val x y =
        ∑ p ∈ (Finset.univ : Finset (H'.verts × H'.verts)).filter
          (fun p ↦ s(p.1, p.2) ∈ M ∧ (idx p.1).1 < (idx p.2).1), δ' := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    rw [hpair, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast (show ((Finset.univ : Finset (H'.verts × H'.verts)).filter
        (fun p ↦ s(p.1, p.2) ∈ M ∧ (idx p.1).1 < (idx p.2).1)).card = Mfin.card by
      refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
      · intro p hp
        have hcond := (Finset.mem_filter.mp hp).2
        rw [← Finset.mem_coe, hMfin_coe]
        exact hcond.1
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2.2
        have h2 := (Finset.mem_filter.mp hp₂).2.2
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Prod.ext ha hb
        · rw [ha, hb] at h1; omega
      · intro e he
        rw [← Finset.mem_coe, hMfin_coe] at he
        induction e using Sym2.ind with
        | _ a b =>
          have hne : a ≠ b := H'.coe.ne_of_adj ((isEdgeMatching_iff.mp hM_match).1 he)
          have hne_i : (idx a).1 ≠ (idx b).1 := fun h ↦ hne (idx.injective (Fin.ext h))
          rcases lt_or_gt_of_ne hne_i with hlt | hgt
          · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hlt⟩, rfl⟩
          · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Sym2.eq_swap], hgt⟩,
              Sym2.eq_swap⟩)
  -- Every positive-flow path p must contain some edge of Mfin.
  have hpath_hits_M : ∀ (x y : H'.verts) (p : H'.coe.Path x y), 0 < F.val p →
      ∃ e ∈ Mfin, e ∈ p.1.edges := by
    intro x y p hp_pos
    have hDxy_pos : 0 < D_M.val x y := by
      have h1 : D_M.val x y = ∑ q : H'.coe.Path x y, F.val q := by
        rw [← hFrouted, MulticommodityFlow.routedDemand_val]
      rw [h1]
      exact lt_of_lt_of_le hp_pos
        (Finset.single_le_sum (fun q _ ↦ F.nonneg q) (Finset.mem_univ p))
    have hxyM : s(x, y) ∈ M := by
      by_contra hnot
      have h0 : D_M.val x y = 0 := by simp [D_M, hnot]
      linarith
    have hlen_le : p.1.length ≤ t := by
      have h1 := (MulticommodityFlow.hasDilation_iff.mp hFdil) x y p hp_pos
      simp only [walkLen_unitLen] at h1
      exact_mod_cast h1
    by_contra hno
    push Not at hno
    have hdisj : ∀ e ∈ p.1.edges, e ∉ M := fun e he hm ↦
      hno e (by rw [← Finset.mem_coe, hMfin_coe]; exact hm) he
    let q : (H'.coe.deleteEdges M).Walk x y := p.1.toDeleteEdges M hdisj
    have hdist_le : (H'.coe.deleteEdges M).edist x y ≤ (t : ℕ∞) := by
      calc (H'.coe.deleteEdges M).edist x y
          ≤ (q.length : ℕ∞) := SimpleGraph.edist_le q
        _ = (p.1.length : ℕ∞) := by simp [q]
        _ ≤ (t : ℕ∞) := Nat.cast_le.mpr hlen_le
    exact not_lt.mpr hdist_le (hM_dist x y hxyM)
  -- Double-count total flow ≤ ∑_{e ∈ Mfin} F.edgeCongestion e ≤ |Mfin| * (δ' / 2).
  have hflow_le : D_M.size ≤ (Mfin.card : ℝ) * (δ' / 2) := by
    have htot : D_M.size = ∑ x : H'.verts, ∑ y : H'.verts, ∑ p : H'.coe.Path x y, F.val p := by
      rw [Demand.size_eq_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← hFrouted, MulticommodityFlow.routedDemand_val]
    have hterm_le : ∀ (x y : H'.verts) (p : H'.coe.Path x y),
        F.val p ≤ ∑ e ∈ Mfin, if e ∈ p.1.edges then F.val p else 0 := by
      intro x y p
      rcases lt_or_eq_of_le (F.nonneg p) with hp_pos | hp0
      · obtain ⟨e₀, he₀M, he₀p⟩ := hpath_hits_M x y p hp_pos
        have hite : (if e₀ ∈ p.1.edges then F.val p else 0) = F.val p := by simp [he₀p]
        calc F.val p = if e₀ ∈ p.1.edges then F.val p else 0 := hite.symm
          _ ≤ ∑ e ∈ Mfin, if e ∈ p.1.edges then F.val p else 0 :=
            Finset.single_le_sum (f := fun e ↦ if e ∈ p.1.edges then F.val p else 0)
              (fun e _ ↦ by split_ifs <;> [exact F.nonneg p; exact le_rfl]) he₀M
      · rw [← hp0]
        exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> exact le_rfl
    have hsum_le : (∑ x : H'.verts, ∑ y : H'.verts, ∑ p : H'.coe.Path x y, F.val p) ≤
        ∑ e ∈ Mfin, F.edgeCongestion e := by
      calc ∑ x : H'.verts, ∑ y : H'.verts, ∑ p : H'.coe.Path x y, F.val p
          ≤ ∑ x : H'.verts, ∑ y : H'.verts, ∑ p : H'.coe.Path x y,
              ∑ e ∈ Mfin, if e ∈ p.1.edges then F.val p else 0 :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
              Finset.sum_le_sum fun p _ ↦ hterm_le x y p
        _ = ∑ e ∈ Mfin, ∑ x : H'.verts, ∑ y : H'.verts, ∑ p : H'.coe.Path x y,
              if e ∈ p.1.edges then F.val p else 0 := by
            have h1 : ∀ x : H'.verts, (∑ y : H'.verts, ∑ p : H'.coe.Path x y,
                  ∑ e ∈ Mfin, if e ∈ p.1.edges then F.val p else 0) =
                ∑ e ∈ Mfin, ∑ y : H'.verts, ∑ p : H'.coe.Path x y,
                  if e ∈ p.1.edges then F.val p else 0 := fun x ↦
              (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
            simp_rw [h1]
            exact Finset.sum_comm
        _ = ∑ e ∈ Mfin, F.edgeCongestion e := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            exact (MulticommodityFlow.edgeCongestion_eq_sum F e).symm
    have hcong_sum : ∑ e ∈ Mfin, F.edgeCongestion e ≤ (Mfin.card : ℝ) * (δ' / 2) := by
      calc ∑ e ∈ Mfin, F.edgeCongestion e
          ≤ ∑ _e ∈ Mfin, (δ' / 2) := Finset.sum_le_sum fun e he ↦
            (MulticommodityFlow.hasCongestion_iff.mp hFcong).2 e
              (H'.coe.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
        _ = (Mfin.card : ℝ) * (δ' / 2) := by simp
    linarith
  have hMfin_pos_r : (0 : ℝ) < (Mfin.card : ℝ) := by exact_mod_cast hMfin_pos
  nlinarith

/-- **Theorem 4 (`\label{thm: main}`, `main.tex:621-623`)**: every `t`-`pg` graph (`t ≥ 2`) on
`n ≥ 2` vertices has arboricity at most `t ^ 3 * (log n) ^ 3 * n ^ (pgArboricityConst / t)`. -/
theorem t_pg_arboricity_bound [Fintype V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) {t : ℕ} (ht : 2 ≤ t)
    (hpg : IsPGGraph t G) :
    (arboricity G : ℝ) ≤
      (t : ℝ) ^ 3 * (Real.log (Fintype.card V)) ^ 3 *
        (Fintype.card V : ℝ) ^ (pgArboricityConst / (t : ℝ)) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_real : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hn_pos : 0 < n := by linarith
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (2 / 3 : ℝ) < 2 := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h2 : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h4 : Real.exp 2 < 8 := by nlinarith [Real.exp_pos 1]
      by_contra hge
      push Not at hge
      have hpow : (2 : ℝ) ^ 3 ≤ Real.exp (2 / 3 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at hlog
  have hlogn_gt : (2 / 3 : ℝ) < Real.log n :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hn_real)
  have hlogn_pos : 0 < Real.log n := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  -- Helper expressing 2 * δ(t') in closed form.
  have htwo_delta_eq : ∀ t' : ℕ, 2 ≤ t' → IsPGGraph t' G →
      (arboricity G : ℝ) ≤ 3200 * (t' : ℝ) ^ 3 * (Real.log n) ^ 3 *
        n ^ ((80000 : ℝ) / (t' : ℝ)) := by
    intro t' ht' hpg'
    have h1 := arboricity_le_two_delta G hn ht' hpg'
    have ht'_pos : (0 : ℝ) < (t' : ℝ) := by exact_mod_cast (by omega : 0 < t')
    have hC : expanderDecompConst = 40000 := expanderDecompConst_eq
    have hF : flowRoutingConst = 100 := flowRoutingConst_eq
    have hrpow2 : (n ^ (expanderDecompConst / (t' : ℝ))) ^ 2 =
        n ^ ((80000 : ℝ) / (t' : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, hC]
      congr 1; push_cast; ring
    have hden_ne : (2 * (t' : ℝ) * n ^ (expanderDecompConst / (t' : ℝ)) * Real.log n) ≠ 0 := by
      positivity
    have heq : 2 * (4 * flowRoutingConst * (t' : ℝ) * Real.log n /
          (1 / (2 * (t' : ℝ) * n ^ (expanderDecompConst / (t' : ℝ)) * Real.log n)) ^ 2) =
        3200 * (t' : ℝ) ^ 3 * (Real.log n) ^ 3 * n ^ ((80000 : ℝ) / (t' : ℝ)) := by
      rw [div_pow, one_pow, div_div_eq_mul_div, div_one, hF]
      calc 2 * (4 * 100 * (t' : ℝ) * Real.log n *
              (2 * (t' : ℝ) * n ^ (expanderDecompConst / (t' : ℝ)) * Real.log n) ^ 2)
          = 3200 * (t' : ℝ) ^ 3 * (Real.log n) ^ 3 *
              (n ^ (expanderDecompConst / (t' : ℝ))) ^ 2 := by ring
        _ = 3200 * (t' : ℝ) ^ 3 * (Real.log n) ^ 3 * n ^ ((80000 : ℝ) / (t' : ℝ)) := by
            rw [hrpow2]
    linarith
  -- Split on whether t ≤ 20000000 * log n (absorb 3200 into n ^ (C / t)) or t is larger
  -- (pass to t₀ = t / 16 via IsPGGraph.mono_t).
  by_cases ht_small : (t : ℝ) ≤ 20000000 * Real.log n
  · have hbase := htwo_delta_eq t ht hpg
    have h3200 : (3200 : ℝ) ≤ n ^ ((pgArboricityConst - 80000) / (t : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]
      have hexp_ge9 : (9 : ℝ) ≤ Real.log n * ((pgArboricityConst - 80000) / (t : ℝ)) := by
        have hC : pgArboricityConst = 200000000 := pgArboricityConst_eq
        have h1 : 9 * (t : ℝ) ≤ (pgArboricityConst - 80000) * Real.log n := by
          nlinarith only [hC, ht_small, hlogn_pos]
        have h2 := (le_div_iff₀ ht_pos).mpr h1
        have h3 : Real.log n * ((pgArboricityConst - 80000) / (t : ℝ)) =
            (pgArboricityConst - 80000) * Real.log n / (t : ℝ) := by ring
        linarith
      have he9 : (3200 : ℝ) ≤ Real.exp 9 := by
        have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h2_gt : (7 : ℝ) < Real.exp 2 := by nlinarith only [h1, h2]
        have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
        have h4_gt : (49 : ℝ) < Real.exp 4 := by nlinarith only [h2_gt, h4]
        have h8 : Real.exp 8 = Real.exp 4 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
        have h8_gt : (2400 : ℝ) < Real.exp 8 := by nlinarith only [h4_gt, h8]
        have h9 : Real.exp 9 = Real.exp 8 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [h1, h8_gt, h9]
      exact he9.trans (Real.exp_le_exp.mpr hexp_ge9)
    have hcomb : 3200 * n ^ ((80000 : ℝ) / (t : ℝ)) ≤ n ^ (pgArboricityConst / (t : ℝ)) := by
      calc 3200 * n ^ ((80000 : ℝ) / (t : ℝ))
          ≤ n ^ ((pgArboricityConst - 80000) / (t : ℝ)) * n ^ ((80000 : ℝ) / (t : ℝ)) :=
            mul_le_mul_of_nonneg_right h3200 (Real.rpow_nonneg hn_pos.le _)
        _ = n ^ ((pgArboricityConst - 80000) / (t : ℝ) + (80000 : ℝ) / (t : ℝ)) :=
            (Real.rpow_add hn_pos _ _).symm
        _ = n ^ (pgArboricityConst / (t : ℝ)) := by congr 1; ring
    have hfac_nn : 0 ≤ (t : ℝ) ^ 3 * (Real.log n) ^ 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcomb hfac_nn
    linarith
  · push Not at ht_small
    have ht_large_nat : 13000000 ≤ t := by
      have : (13000000 : ℝ) < (t : ℝ) := by nlinarith
      exact_mod_cast this.le
    set t₀ : ℕ := t / 16
    have ht₀_ge2 : 2 ≤ t₀ := by omega
    have ht₀_le_t : t₀ ≤ t := Nat.div_le_self t 16
    have h16t₀ : 16 * t₀ ≤ t := by omega
    have ht_le_17t₀ : t ≤ 17 * t₀ := by omega
    have hbase := htwo_delta_eq t₀ ht₀_ge2 (hpg.mono_t ht₀_le_t)
    have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast (by omega : 0 < t₀)
    have h3200_le : 3200 * (t₀ : ℝ) ^ 3 ≤ (25 / 32 : ℝ) * (t : ℝ) ^ 3 := by
      have h1 : 16 * (t₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast h16t₀
      have h2 : (16 * (t₀ : ℝ)) ^ 3 ≤ (t : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      linarith
    have hrpow_le : n ^ ((80000 : ℝ) / (t₀ : ℝ)) ≤ 32 / 25 := by
      rw [Real.rpow_def_of_pos hn_pos]
      have hexp_le : Real.log n * ((80000 : ℝ) / (t₀ : ℝ)) ≤ 1 / 5 := by
        have ht17 : (t : ℝ) ≤ 17 * (t₀ : ℝ) := by exact_mod_cast ht_le_17t₀
        have h1 : Real.log n * (80000 : ℝ) ≤ (1 / 5 : ℝ) * (t₀ : ℝ) := by
          nlinarith only [ht_small, ht17, hlogn_pos]
        have h2 := (div_le_iff₀ ht₀_pos).mpr h1
        have h3 : Real.log n * ((80000 : ℝ) / (t₀ : ℝ)) = Real.log n * (80000 : ℝ) / (t₀ : ℝ) := by
          ring
        linarith
      have he15 : Real.exp (1 / 5 : ℝ) ≤ 32 / 25 := by
        have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have hpow : Real.exp (1 / 5 : ℝ) ^ 5 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        by_contra hgt
        push Not at hgt
        have h5 : (32 / 25 : ℝ) ^ 5 ≤ Real.exp (1 / 5 : ℝ) ^ 5 :=
          pow_le_pow_left₀ (by norm_num) hgt.le 5
        norm_num at h5
        linarith
      exact (Real.exp_le_exp.mpr hexp_le).trans he15
    have hpow_ge1 : (1 : ℝ) ≤ n ^ (pgArboricityConst / (t : ℝ)) :=
      Real.one_le_rpow (by linarith) (div_nonneg pgArboricityConst_pos.le ht_pos.le)
    have hstep1 : 3200 * (t₀ : ℝ) ^ 3 * (Real.log n) ^ 3 * n ^ ((80000 : ℝ) / (t₀ : ℝ)) ≤
        (t : ℝ) ^ 3 * (Real.log n) ^ 3 := by
      have hlog3_nn : 0 ≤ (Real.log n) ^ 3 := by positivity
      have ha : 3200 * (t₀ : ℝ) ^ 3 * n ^ ((80000 : ℝ) / (t₀ : ℝ)) ≤
          ((25 / 32 : ℝ) * (t : ℝ) ^ 3) * (32 / 25 : ℝ) :=
        mul_le_mul h3200_le hrpow_le (Real.rpow_nonneg hn_pos.le _) (by positivity)
      have hb : ((25 / 32 : ℝ) * (t : ℝ) ^ 3) * (32 / 25 : ℝ) = (t : ℝ) ^ 3 := by ring
      have hc : 3200 * (t₀ : ℝ) ^ 3 * n ^ ((80000 : ℝ) / (t₀ : ℝ)) ≤ (t : ℝ) ^ 3 := by linarith
      have hd := mul_le_mul_of_nonneg_right hc hlog3_nn
      linarith
    have hstep2 : (t : ℝ) ^ 3 * (Real.log n) ^ 3 ≤
        (t : ℝ) ^ 3 * (Real.log n) ^ 3 * n ^ (pgArboricityConst / (t : ℝ)) := by
      have hfac : 0 ≤ (t : ℝ) ^ 3 * (Real.log n) ^ 3 := by positivity
      nlinarith
    linarith

end Papers.arxiv_2304_08892
