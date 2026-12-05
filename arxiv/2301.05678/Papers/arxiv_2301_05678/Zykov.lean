module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Kirsch, JD Nir, "A Localized
   Approach to Generalized Turán Problems", arXiv:2301.05678 (v2),
   https://arxiv.org/abs/2301.05678v2, DOI: https://doi.org/10.37236/12132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Papers.arxiv_2301_05678.ZykovBasic

import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeGeneralizedTuran
import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovSymmetrization
import PaperLib.Combinatorics.TrianglePacking.ZykovSymmetrization
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Sym.Sym2
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Localized Zykov Theorem, Classical Zykov Bound, and Introduction Results

Formalization of Section 1 (Turán's and Bradač's theorems) and Section 3 ("Weighting by Maximum
Clique Size") of Kirsch and Nir, *A Localized Approach to Generalized Turán Problems*
(`arXiv:2301.05678v2`), proved under standard Lean axioms.

## Main declarations

* §3 Localized Zykov bound (`thm:local_zykov`): `sum_zykovWeight_le_card_pow`,
  `sum_cliqueFinset_two_div_sub_one_le`, `nonempty_iso_completeEquipartiteGraph_iff_turanGraph`,
  `sum_zykovWeight_eq_card_pow_iff`, `sum_zykovWeight_eq_card_pow_iff_turanGraph`,
  `sum_zykovWeight_eq_card_pow_iff_isEmpty_or`.
* §1 Bradač and Turán theorems: `bradacEdgeWeight`, `sum_bradacEdgeWeight_le`,
  `sum_edgeFinset_toFinset_eq_sum_cliqueFinset_two`, `sum_edgeFinset_bradacWeight_le`,
  `card_edgeFinset_le_turan_bound`, `extremalNumber_top_le_turan_bound`,
  `isTuranMaximal_iff_nonempty_iso_turanGraph_paper`,
  `card_edgeFinset_eq_extremalNumber_top_iff_nonempty_iso_turanGraph_paper`.
* §3 Classical Zykov bound (`thm:zykov`) and witnesses: `copyCount_top_le_choose_mul_div_pow`,
  `pow_mul_copyCount_top_le_choose_mul_card_pow`,
  `completeEquipartiteGraph_three_two_zykov_witness`,
  `completeBipartiteGraph_one_two_zykov_lt_witness`, `bot_fin_three_zykov_lt_witness`,
  `bot_fin_zero_zykov_eq_witness`.

## Source correspondence & errata

* §1 Turán (lines 120–125, 142–143), §1 Bradač (lines 133–138), §3 Theorem 3.1 (`thm:local_zykov`,
  lines 213–272), and §3 Theorem 3.2 (`thm:zykov`, lines 276–290) of `version2.tex`.
* In `thm:local_zykov` (line 218), the prose states equality iff $G$ is a "balanced multipartite
  graph with at least $t$ parts", whereas the proof (lines 229, 238, 242) shows equality on
  nonempty graphs iff $G$ is complete equipartite with $r \ge t$ equal-size parts ($r \mid n$):
  $K_{1,2} \cong T_2(3)$ misses at $t = 2$ (`8 < 9`,
  `completeBipartiteGraph_one_two_zykov_lt_witness`) and balanced non-complete $\overline{K_3}$
  misses at $t = 2$ (`0 < 9`, `bot_fin_three_zykov_lt_witness`).
-/

public section

namespace Papers.arxiv_2301_05678

open Finset SimpleGraph

/-! ### 1. Clique Copy-Count Helpers and Symmetrization Infrastructure -/

private noncomputable def totalZykovWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : ℕ) : ℝ :=
  let _ := Classical.decRel G.Adj; ∑ T ∈ G.cliqueFinset t, zykovWeight G t T

private lemma totalZykovWeight_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    totalZykovWeight G t = ∑ T ∈ G.cliqueFinset t, zykovWeight G t T :=
  sum_congr (by ext T; simp [mem_cliqueFinset_iff]) fun _ _ ↦ rfl

private noncomputable def vertexZykovWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : ℕ) (v : V) : ℝ :=
  let _ := Classical.decRel G.Adj; ∑ T ∈ G.cliqueFinset t with v ∈ T, zykovWeight G t T

private lemma totalZykovWeight_map_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (t : ℕ) : totalZykovWeight G₂ t = totalZykovWeight G₁ t := by
  classical
  rw [totalZykovWeight_eq_sum, totalZykovWeight_eq_sum]; symm
  exact sum_bij (fun T _ ↦ T.map e.toEquiv.toEmbedding)
    (fun T hT ↦ mem_cliqueFinset_iff.mpr
      ((isNClique_map_iso_iff e).mpr (mem_cliqueFinset_iff.mp hT)))
    (fun _ _ _ _ hEq ↦ Finset.map_injective e.toEquiv.toEmbedding hEq)
    (fun T' hT' ↦ ⟨T'.map e.symm.toEquiv.toEmbedding, mem_cliqueFinset_iff.mpr
      ((isNClique_map_iso_iff e.symm).mpr (mem_cliqueFinset_iff.mp hT')),
      by ext w; simp [Finset.map_map]⟩)
    fun T _ ↦ (zykovWeight_map_iso e t T).symm

private lemma vertexZykovWeight_map_iso {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (e : G ≃g G) (t : ℕ) (v : V) :
    vertexZykovWeight G t (e v) = vertexZykovWeight G t v := by
  classical
  dsimp only [vertexZykovWeight]; symm
  exact sum_bij (fun T _ ↦ T.map e.toEquiv.toEmbedding)
    (fun T hT ↦ mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr
      ((isNClique_map_iso_iff e).mpr (mem_cliqueFinset_iff.mp (mem_filter.mp hT).1)),
      mem_map_of_mem _ (mem_filter.mp hT).2⟩)
    (fun _ _ _ _ hEq ↦ Finset.map_injective e.toEquiv.toEmbedding hEq)
    (fun T' hT' ↦ ⟨T'.map e.symm.toEquiv.toEmbedding, mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr
      ((isNClique_map_iso_iff e.symm).mpr (mem_cliqueFinset_iff.mp (mem_filter.mp hT').1)),
      mem_map.mpr ⟨e v, (mem_filter.mp hT').2, e.symm_apply_apply v⟩⟩,
      by ext w; simp [Finset.map_map]⟩)
    fun T _ ↦ (zykovWeight_map_iso e t T).symm

private lemma totalZykovWeight_pruneGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t) :
    totalZykovWeight (pruneGraph G t) t = totalZykovWeight G t := by
  classical
  rw [totalZykovWeight_eq_sum, totalZykovWeight_eq_sum,
    show (pruneGraph G t).cliqueFinset t = G.cliqueFinset t by
      ext T; simp [mem_cliqueFinset_iff, isNClique_pruneGraph_iff G ht le_rfl]]
  exact sum_congr rfl fun T hT ↦ zykovWeight_pruneGraph G ht (mem_cliqueFinset_iff.mp hT)

private lemma isNClique_zykovSymmetrize_iff_of_disjoint {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {W : Finset V} {u : V} {k : ℕ} {K : Finset V} (hdisj : Disjoint K W) :
    (G.zykovSymmetrize W u).IsNClique k K ↔ G.IsNClique k K := by
  rw [isNClique_iff, isNClique_iff]
  exact and_congr_left fun _ ↦ ⟨fun h a ha b hb hab ↦
    (G.zykovSymmetrize_adj_of_notMem (Finset.disjoint_left.mp hdisj ha)
      (Finset.disjoint_left.mp hdisj hb)).mp (h ha hb hab),
    fun h a ha b hb hab ↦ (G.zykovSymmetrize_adj_of_notMem (Finset.disjoint_left.mp hdisj ha)
      (Finset.disjoint_left.mp hdisj hb)).mpr (h ha hb hab)⟩

private lemma cliqueMaxCliqueSize_zykovSymmetrize_le_of_disjoint {V : Type*} [Finite V]
    [DecidableEq V] {G : SimpleGraph V} {W : Finset V} {u : V} {T : Finset V}
    (hdisj : Disjoint T W) :
    cliqueMaxCliqueSize (G.zykovSymmetrize W u) T ≤ cliqueMaxCliqueSize G T := by
  rw [cliqueMaxCliqueSize_eq_sSup_isNClique]
  by_cases hne : {k : ℕ | ∃ S : Finset V, (G.zykovSymmetrize W u).IsNClique k S ∧ T ⊆ S}.Nonempty
  · refine csSup_le hne fun k ⟨S, hS, hTS⟩ ↦ ?_
    have hinj : Set.InjOn (zykovCollapse W u) (S : Set V) := fun a ha b hb hEq ↦ by
      by_contra hne'; have hadj := hS.isClique ha hb hne'
      rw [zykovSymmetrize_adj, hEq] at hadj; exact G.loopless.irrefl _ hadj.2
    refine le_cliqueMaxCliqueSize_of_isNClique ⟨fun a ha b hb hab ↦ ?_,
      (card_image_of_injOn hinj).trans hS.card_eq⟩ fun x hx ↦
      mem_image.mpr ⟨x, hTS hx, zykovCollapse_of_notMem (Finset.disjoint_left.mp hdisj hx)⟩
    rcases mem_image.mp (mem_coe.mp ha) with ⟨x, hx, rfl⟩
    rcases mem_image.mp (mem_coe.mp hb) with ⟨y, hy, rfl⟩
    exact ((G.zykovSymmetrize_adj W u x y).mp (hS.isClique hx hy fun h ↦ hab (congrArg _ h))).2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _

private lemma isNClique_zykovSymmetrize_iff_of_mem_center {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {W : Finset V} {u : V} (huW : u ∉ W)
    (hnotAdj : ∀ w ∈ W, ¬ G.Adj u w) {k : ℕ} {S : Finset V} (huS : u ∈ S) :
    (G.zykovSymmetrize W u).IsNClique k S ↔ G.IsNClique k S :=
  ⟨fun hS ↦ (isNClique_zykovSymmetrize_iff_of_disjoint (Finset.disjoint_left.mpr fun _ hwS hwW ↦
      G.not_adj_of_mem_zykovSymmetrize (mem_insert_self u W) (mem_insert_of_mem hwW)
        (hS.isClique huS hwS fun h ↦ huW (h ▸ hwW)))).mp hS,
   fun hS ↦ (isNClique_zykovSymmetrize_iff_of_disjoint (Finset.disjoint_left.mpr fun w hwS hwW ↦
      hnotAdj w hwW (hS.isClique huS hwS fun h ↦ huW (h ▸ hwW)))).mpr hS⟩

private lemma cliqueMaxCliqueSize_zykovSymmetrize_eq_of_mem_center {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {W : Finset V} {u : V} (huW : u ∉ W)
    (hnotAdj : ∀ w ∈ W, ¬ G.Adj u w) {T : Finset V} (huT : u ∈ T) :
    cliqueMaxCliqueSize (G.zykovSymmetrize W u) T = cliqueMaxCliqueSize G T := by
  simp_rw [cliqueMaxCliqueSize_eq_sSup_isNClique]; congr 1; ext k
  exact exists_congr fun S ↦ and_congr_left fun hTS ↦
    isNClique_zykovSymmetrize_iff_of_mem_center huW hnotAdj (hTS huT)

private def zykovSwapIso {V : Type*} [DecidableEq V] (G : SimpleGraph V) {W : Finset V} {u w : V}
    (huW : u ∉ W) (hwW : w ∈ W) : G.zykovSymmetrize W u ≃g G.zykovSymmetrize W u where
  toEquiv := Equiv.swap u w
  map_rel_iff' := by
    have hcol : ∀ a : V, zykovCollapse W u (Equiv.swap u w a) = zykovCollapse W u a := fun a ↦ by
      rcases eq_or_ne a u with rfl | hau
      · rw [Equiv.swap_apply_left, zykovCollapse_of_mem hwW, zykovCollapse_of_notMem huW]
      · rcases eq_or_ne a w with rfl | haw
        · rw [Equiv.swap_apply_right, zykovCollapse_of_notMem huW, zykovCollapse_of_mem hwW]
        · rw [Equiv.swap_apply_of_ne_of_ne hau haw]
    intro a b; simp only [zykovSymmetrize_adj, hcol, (Equiv.swap u w).injective.ne_iff]

private lemma sum_zykovSymmetrize_ge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {t : ℕ} (ht : 2 ≤ t) {W : Finset V} {u : V} (huW : u ∉ W) (hnotAdj : ∀ w ∈ W, ¬ G.Adj u w) :
    (let _ := Classical.decRel G.Adj
      ∑ T ∈ G.cliqueFinset t with Disjoint T W, zykovWeight G t T) +
      (#W : ℝ) * vertexZykovWeight G t u ≤ totalZykovWeight (G.zykovSymmetrize W u) t := by
  classical
  let G' := G.zykovSymmetrize W u
  rw [totalZykovWeight_eq_sum]
  have hpart : G'.cliqueFinset t = (G'.cliqueFinset t).filter (Disjoint · W) ∪
      W.biUnion (fun w ↦ (G'.cliqueFinset t).filter (w ∈ ·)) := by
    ext T; simp only [mem_union, mem_filter, mem_biUnion]
    exact ⟨fun hT ↦ if hdisj : Disjoint T W then Or.inl ⟨hT, hdisj⟩
      else let ⟨w, hwT, hwW⟩ := not_disjoint_iff.mp hdisj; Or.inr ⟨w, hwW, hT, hwT⟩,
      fun h ↦ h.elim (·.1) fun ⟨_, _, hT, _⟩ ↦ hT⟩
  have hdisj_outer : Disjoint ((G'.cliqueFinset t).filter (Disjoint · W))
      (W.biUnion (fun w ↦ (G'.cliqueFinset t).filter (w ∈ ·))) :=
    Finset.disjoint_left.mpr fun T h1 h2 ↦ by
      rcases mem_biUnion.mp h2 with ⟨w, hwW, hTw⟩
      exact Finset.disjoint_left.mp (mem_filter.mp h1).2 (mem_filter.mp hTw).2 hwW
  have hdisj_inner : (W : Set V).PairwiseDisjoint (fun w ↦ (G'.cliqueFinset t).filter (w ∈ ·)) :=
    fun w₁ hw₁ w₂ hw₂ hne ↦ Finset.disjoint_left.mpr fun T hT₁ hT₂ ↦ by
      rw [mem_filter, mem_cliqueFinset_iff] at hT₁ hT₂
      exact G.not_adj_of_mem_zykovSymmetrize (mem_insert_of_mem hw₁) (mem_insert_of_mem hw₂)
        (hT₁.1.isClique hT₁.2 hT₂.2 hne)
  rw [hpart, sum_union hdisj_outer, sum_biUnion hdisj_inner]
  have hdisj_le : ∑ T ∈ G.cliqueFinset t with Disjoint T W, zykovWeight G t T ≤
      ∑ T ∈ G'.cliqueFinset t with Disjoint T W, zykovWeight G' t T := by
    have hflt : (G'.cliqueFinset t).filter (Disjoint · W) =
        (G.cliqueFinset t).filter (Disjoint · W) := by
      ext T; simp only [mem_filter, mem_cliqueFinset_iff]
      exact and_congr_left fun hdisj ↦ isNClique_zykovSymmetrize_iff_of_disjoint hdisj
    rw [hflt]; refine sum_le_sum fun T hT ↦ ?_
    rw [mem_filter, mem_cliqueFinset_iff] at hT; rw [zykovWeight_def, zykovWeight_def]
    exact antitoneOn_zykovAuxWeight (by omega)
      (le_cliqueMaxCliqueSize_self ((isNClique_zykovSymmetrize_iff_of_disjoint hT.2).mpr hT.1))
      (le_cliqueMaxCliqueSize_self hT.1) (cliqueMaxCliqueSize_zykovSymmetrize_le_of_disjoint hT.2)
  have hv_u : vertexZykovWeight G' t u = vertexZykovWeight G t u := by
    dsimp only [vertexZykovWeight]
    refine sum_congr (by
        ext T; simp only [mem_filter, mem_cliqueFinset_iff]
        exact and_congr_left (isNClique_zykovSymmetrize_iff_of_mem_center huW hnotAdj))
      fun T hT ↦ by
        rw [zykovWeight_def, zykovWeight_def,
          cliqueMaxCliqueSize_zykovSymmetrize_eq_of_mem_center huW hnotAdj (mem_filter.mp hT).2]
  have hterm : ∀ w ∈ W,
      (∑ T ∈ G'.cliqueFinset t with w ∈ T, zykovWeight G' t T) = vertexZykovWeight G t u := by
    intro w hwW
    have hiso := vertexZykovWeight_map_iso (zykovSwapIso G huW hwW) t u
    rw [show (zykovSwapIso G huW hwW) u = w from Equiv.swap_apply_left u w] at hiso
    rw [show (∑ T ∈ G'.cliqueFinset t with w ∈ T, zykovWeight G' t T) = vertexZykovWeight G' t w
      from sum_congr (by ext T; simp [mem_cliqueFinset_iff]) fun _ _ ↦ rfl, hiso, hv_u]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]; linarith

private lemma exists_gt_totalZykovWeight_of_not_isCompleteMultipartite {V : Type*} [Fintype V]
    [DecidableEq V] {H : SimpleGraph V} {t : ℕ} (ht : 2 ≤ t)
    (hedges : ∀ {u v : V}, H.Adj u v → ∃ T : Finset V, H.IsNClique t T ∧ u ∈ T ∧ v ∈ T)
    (hnot : ¬ H.IsCompleteMultipartite) :
    ∃ H' : SimpleGraph V, totalZykovWeight H t < totalZykovWeight H' t := by
  classical
  obtain ⟨y, w₁, w₂, hP₀⟩ := H.exists_isPathGraph3Compl_of_not_isCompleteMultipartite hnot
  obtain ⟨x, z, hP, hzx_wt⟩ :
      ∃ x z : V, H.IsPathGraph3Compl y x z ∧ vertexZykovWeight H t z ≤ vertexZykovWeight H t x :=
    (le_total (vertexZykovWeight H t w₂) (vertexZykovWeight H t w₁)).elim
      (fun hle ↦ ⟨w₁, w₂, hP₀, hle⟩) fun hle ↦ ⟨w₂, w₁, hP₀.symm, hle⟩
  by_cases hcase : vertexZykovWeight H t y < vertexZykovWeight H t x
  · refine ⟨H.zykovSymmetrize {y} x, ?_⟩
    have hbound := sum_zykovSymmetrize_ge H ht (by simp [hP.ne_fst.symm] : x ∉ ({y} : Finset V))
      fun w hw ↦ by rw [mem_singleton.mp hw, adj_comm]; exact hP.not_adj_fst
    have hsplit : (∑ T ∈ H.cliqueFinset t with Disjoint T {y}, zykovWeight H t T) +
        vertexZykovWeight H t y = totalZykovWeight H t := by
      rw [totalZykovWeight_eq_sum]; dsimp only [vertexZykovWeight]
      rw [show (H.cliqueFinset t).filter (Disjoint · {y}) = (H.cliqueFinset t).filter (y ∉ ·) by
            ext T; simp,
        show (@cliqueFinset V H _ _ (Classical.decRel H.Adj) t).filter (y ∈ ·) =
            (H.cliqueFinset t).filter (y ∈ ·) by ext T; simp [mem_cliqueFinset_iff],
        add_comm, sum_filter_add_sum_filter_not]
    rw [card_singleton, Nat.cast_one, one_mul] at hbound; linarith
  · push Not at hcase
    refine ⟨H.zykovSymmetrize {x, z} y, ?_⟩
    have hbound := sum_zykovSymmetrize_ge H ht
      (by simp [hP.ne_fst, hP.ne_snd] : y ∉ ({x, z} : Finset V)) fun w hw ↦
      (mem_insert.mp hw).elim (· ▸ hP.not_adj_fst) fun h ↦ mem_singleton.mp h ▸ hP.not_adj_snd
    rw [card_pair hP.fst_ne_snd, Nat.cast_two] at hbound
    have hIE : (∑ T ∈ H.cliqueFinset t with Disjoint T {x, z}, zykovWeight H t T) +
        vertexZykovWeight H t x + vertexZykovWeight H t z = totalZykovWeight H t +
          ∑ T ∈ H.cliqueFinset t with x ∈ T ∧ z ∈ T, zykovWeight H t T := by
      rw [totalZykovWeight_eq_sum]
      have hv (v : V) : vertexZykovWeight H t v =
          ∑ T ∈ H.cliqueFinset t, if v ∈ T then zykovWeight H t T else 0 := by
        dsimp only [vertexZykovWeight]; rw [← sum_filter]
      rw [hv x, hv z, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun T _ ↦ ?_
      simp only [show Disjoint T ({x, z} : Finset V) ↔ x ∉ T ∧ z ∉ T by simp]
      by_cases hxT : x ∈ T <;> by_cases hzT : z ∈ T <;> simp [hxT, hzT]
    obtain ⟨T₀, hT₀_cl, hxT₀, hzT₀⟩ := hedges hP.adj
    have hboth_pos : 0 < ∑ T ∈ H.cliqueFinset t with x ∈ T ∧ z ∈ T, zykovWeight H t T :=
      sum_pos (fun T hT ↦ zykovWeight_pos_of_isNClique (by omega)
        (mem_cliqueFinset_iff.mp (mem_filter.mp hT).1))
        ⟨T₀, mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr hT₀_cl, hxT₀, hzT₀⟩⟩
    linarith

private lemma totalZykovWeight_comap_top_eq {V : Type*} [Fintype V] [DecidableEq V]
    {t r : ℕ} (htr : t ≤ r) {p : V → Fin r} (hp_ne : ∀ i : Fin r, (partFinset p i).Nonempty) :
    totalZykovWeight (SimpleGraph.comap p (⊤ : SimpleGraph (Fin r))) t =
      (∑ S ∈ (univ : Finset (Fin r)).powersetCard t, ∏ i ∈ S, (#(partFinset p i) : ℝ)) *
        zykovAuxWeight t r := by
  classical
  rw [totalZykovWeight_eq_sum]
  have hwt : ∀ T ∈ (SimpleGraph.comap p (⊤ : SimpleGraph (Fin r))).cliqueFinset t,
      zykovWeight (SimpleGraph.comap p (⊤ : SimpleGraph (Fin r))) t T = zykovAuxWeight t r :=
    fun T hT ↦ by rw [zykovWeight_def,
      cliqueMaxCliqueSize_comap_top_eq htr hp_ne (mem_cliqueFinset_iff.mp hT)]
  rw [sum_congr rfl hwt, sum_const, nsmul_eq_mul, card_cliqueFinset_comap_top_fin p t,
    Nat.cast_sum]; simp_rw [Nat.cast_prod]

private lemma totalZykovWeight_comap_top_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    {t r : ℕ} (ht : 1 ≤ t) (hlt : r < t) (p : V → Fin r) :
    totalZykovWeight (SimpleGraph.comap p (⊤ : SimpleGraph (Fin r))) t = 0 := by
  classical
  rw [totalZykovWeight_eq_sum]
  have hfree : (SimpleGraph.comap p (⊤ : SimpleGraph (Fin r))).CliqueFree t := by
    simpa [Nat.sub_add_cancel ht] using cliqueFree_comap_top_fin p (by omega : r ≤ t - 1)
  rw [cliqueFinset_eq_empty_iff.mpr hfree, sum_empty]

private lemma choose_mul_div_pow_mul_zykovAuxWeight {t r : ℕ} (ht : 1 ≤ t) (htr : t ≤ r)
    (S₀ : ℝ) : ((r.choose t : ℝ) * (S₀ / (r : ℝ)) ^ t) * zykovAuxWeight t r = S₀ ^ t := by
  rw [zykovAuxWeight_def, div_pow]
  have hchoose_ne : (r.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos htr).ne'
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hchoose_ne, hr_ne]

private lemma totalZykovWeight_completeEquipartiteGraph {r k t : ℕ} (ht : 1 ≤ t) (htr : t ≤ r)
    (hk : 1 ≤ k) :
    totalZykovWeight (completeEquipartiteGraph r k) t = ((r * k : ℕ) : ℝ) ^ t := by
  let p : Fin r × Fin k → Fin r := Prod.fst
  have hp_card : ∀ i : Fin r, #(partFinset p i) = k := fun i ↦ by
    rw [partFinset_def, show univ.filter (fun v : Fin r × Fin k ↦ v.1 = i) =
      ({i} : Finset (Fin r)) ×ˢ univ by ext ⟨a, b⟩; simp [eq_comm],
      card_product, card_singleton, one_mul, card_univ, Fintype.card_fin]
  have hp_ne : ∀ i : Fin r, (partFinset p i).Nonempty := fun i ↦
    card_pos.mp (by rw [hp_card i]; omega)
  rw [totalZykovWeight_comap_top_eq htr hp_ne]; simp_rw [hp_card]
  have hmul : ((r * k : ℕ) : ℝ) / (r : ℝ) = (k : ℝ) := by
    push_cast; exact mul_div_cancel_left₀ (k : ℝ) (Nat.cast_ne_zero.mpr (by omega))
  rw [sum_powersetCard_prod_const (k : ℝ), ← hmul,
    choose_mul_div_pow_mul_zykovAuxWeight ht htr ((r * k : ℕ) : ℝ)]

private lemma isCompleteMultipartite_comap_quotient {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hmp : H.IsCompleteMultipartite) :
    ∃ (r : ℕ) (p : V → Fin r), (∀ i : Fin r, (partFinset p i).Nonempty) ∧
      H = SimpleGraph.comap p (⊤ : SimpleGraph (Fin r)) := by
  classical
  let _ : Fintype (Quotient hmp.setoid) := Fintype.ofFinite (Quotient hmp.setoid)
  let eQ : Quotient hmp.setoid ≃ Fin (Fintype.card (Quotient hmp.setoid)) := Fintype.equivFin _
  let p : V → Fin (Fintype.card (Quotient hmp.setoid)) := fun v ↦ eQ (Quotient.mk hmp.setoid v)
  refine ⟨_, p, fun i ↦ ?_, ?_⟩
  · obtain ⟨v, hv⟩ := Quotient.exists_rep (eQ.symm i)
    exact ⟨v, mem_partFinset_iff.mpr (by dsimp only [p]; rw [hv, eQ.apply_symm_apply])⟩
  · ext u v; simp only [comap_adj, top_adj, ne_eq, p, eQ.injective.ne_iff, Quotient.eq]
    change H.Adj u v ↔ ¬ ¬ H.Adj u v; rw [not_not]

private lemma totalZykovWeight_le_of_isCompleteMultipartite {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {H : SimpleGraph V} {t : ℕ} (ht : 2 ≤ t)
    (hmp : H.IsCompleteMultipartite) : totalZykovWeight H t ≤ (Fintype.card V : ℝ) ^ t := by
  obtain ⟨r, p, hp_ne, rfl⟩ := isCompleteMultipartite_comap_quotient hmp
  by_cases htr : t ≤ r
  · rw [totalZykovWeight_comap_top_eq htr hp_ne]
    have hS₀ : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_fib : ∑ i : Fin r, (#(partFinset p i) : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast sum_card_partFinset p
    exact (mul_le_mul_of_nonneg_right
      (sum_powersetCard_prod_le_choose_mul_div_pow ht htr hS₀ (fun _ ↦ Nat.cast_nonneg _)
        hsum_fib).1 (zykovAuxWeight_pos (by omega) htr).le).trans_eq
      (choose_mul_div_pow_mul_zykovAuxWeight (by omega) htr (Fintype.card V : ℝ))
  · rw [totalZykovWeight_comap_top_of_lt (by omega) (lt_of_not_ge htr) p]; positivity

private lemma exists_iso_completeEquipartiteGraph_of_comap_eq {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {t r : ℕ} (ht : 2 ≤ t) {p : V → Fin r}
    (hp_ne : ∀ i : Fin r, (partFinset p i).Nonempty)
    (heq : totalZykovWeight (SimpleGraph.comap p (⊤ : SimpleGraph (Fin r))) t =
      (Fintype.card V : ℝ) ^ t) :
    t ≤ r ∧ ∃ k ≥ 1, Nonempty
      (SimpleGraph.comap p (⊤ : SimpleGraph (Fin r)) ≃g completeEquipartiteGraph r k) := by
  have hS₀ : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htr : t ≤ r := by
    by_contra hlt
    rw [totalZykovWeight_comap_top_of_lt (by omega) (lt_of_not_ge hlt) p] at heq
    linarith [pow_pos hS₀ t]
  refine ⟨htr, ?_⟩
  rw [totalZykovWeight_comap_top_eq htr hp_ne] at heq
  have hsum_fib : ∑ i : Fin r, (#(partFinset p i) : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast sum_card_partFinset p
  have hall_eq : ∀ i : Fin r, (#(partFinset p i) : ℝ) = (Fintype.card V : ℝ) / (r : ℝ) :=
    (sum_powersetCard_prod_le_choose_mul_div_pow ht htr hS₀ (fun _ ↦ Nat.cast_nonneg _)
      hsum_fib).2.mp <| mul_right_cancel₀ (zykovAuxWeight_pos (by omega) htr).ne'
      (heq.trans (choose_mul_div_pow_mul_zykovAuxWeight (by omega) htr (Fintype.card V : ℝ)).symm)
  let i₀ : Fin r := ⟨0, by omega⟩
  let k : ℕ := #(partFinset p i₀)
  have hfib_k : ∀ i : Fin r, #(partFinset p i) = k := fun i ↦
    Nat.cast_inj.mp ((hall_eq i).trans (hall_eq i₀).symm)
  let eFib : ∀ i : Fin r, ↥(partFinset p i) ≃ Fin k := fun i ↦
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hfib_k i])
  let eV : V ≃ Fin r × Fin k := (Equiv.sigmaFiberEquiv p).symm.trans <|
    (Equiv.sigmaCongrRight fun i ↦
      (Equiv.subtypeEquivRight fun _ ↦ mem_partFinset_iff.symm).trans (eFib i)).trans
      (Equiv.sigmaEquivProd (Fin r) (Fin k))
  exact ⟨k, card_pos.mpr (hp_ne i₀),
    ⟨⟨eV, by intro a b; change (eV a).1 ≠ (eV b).1 ↔ p a ≠ p b; rfl⟩⟩⟩

private lemma isCompleteMultipartite_pruneGraph_of_max {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : ℕ} (ht : 2 ≤ t)
    (hmax : ∀ H : SimpleGraph V, totalZykovWeight H t ≤ totalZykovWeight G t) :
    (pruneGraph G t).IsCompleteMultipartite := by
  by_contra hnot
  obtain ⟨H', hgt⟩ := exists_gt_totalZykovWeight_of_not_isCompleteMultipartite ht
    (fun hadj ↦ exists_isNClique_of_pruneGraph_adj ht hadj) hnot
  linarith [hmax H', totalZykovWeight_pruneGraph G ht]

/-! ### 2. Localized Zykov Bound and Equality Characterizations -/

/-- **Localized Zykov Bound**: for `2 ≤ t` and any finite simple graph `G` on `V`, the sum of
localized Zykov clique weights `zykovWeight G t T` over `T ∈ G.cliqueFinset t` is at most
`(Fintype.card V : ℝ) ^ t`. -/
theorem sum_zykovWeight_le_card_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    ∑ T ∈ G.cliqueFinset t, zykovWeight G t T ≤ (Fintype.card V : ℝ) ^ t := by
  rw [← totalZykovWeight_eq_sum]
  by_cases hne : Nonempty V
  · have : Finite (SimpleGraph V) :=
      Finite.of_injective (fun H : SimpleGraph V ↦ H.Adj) fun _ _ ↦ SimpleGraph.ext
    let _ := Fintype.ofFinite (SimpleGraph V)
    obtain ⟨M, _, hM_max⟩ := exists_max_image (univ : Finset (SimpleGraph V))
      (fun H ↦ totalZykovWeight H t) univ_nonempty
    exact (hM_max G (mem_univ G)).trans <| (totalZykovWeight_pruneGraph M ht).symm.trans_le <|
      totalZykovWeight_le_of_isCompleteMultipartite ht <|
        isCompleteMultipartite_pruneGraph_of_max ht fun H ↦ hM_max H (mem_univ H)
  · rw [not_nonempty_iff] at hne; rw [totalZykovWeight_eq_sum]
    have hempty : G.cliqueFinset t = ∅ := eq_empty_iff_forall_notMem.mpr fun T hT ↦ by
      have hcard := (mem_cliqueFinset_iff.mp hT).card_eq
      have hle := T.card_le_univ; rw [Fintype.card_eq_zero] at hle; omega
    rw [hempty, sum_empty, Fintype.card_eq_zero, Nat.cast_zero, zero_pow (by omega)]

/-- Specialization of `sum_zykovWeight_le_card_pow` to `t = 2`:
`∑ T ∈ G.cliqueFinset 2, α_G(T) / (α_G(T) - 1) ≤ |V|^2 / 2`. -/
theorem sum_cliqueFinset_two_div_sub_one_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ T ∈ G.cliqueFinset 2,
      (cliqueMaxCliqueSize G T : ℝ) / ((cliqueMaxCliqueSize G T : ℝ) - 1) ≤
      (Fintype.card V : ℝ) ^ 2 / 2 := by
  have hbound := sum_zykovWeight_le_card_pow G (t := 2) le_rfl
  rw [sum_congr rfl fun T hT ↦ zykovWeight_two_of_isNClique (mem_cliqueFinset_iff.mp hT),
    ← Finset.mul_sum] at hbound
  linarith

/-- On a finite nonempty vertex type `V`, existence of `r ≥ t` and `k ≥ 1` with
`G ≃g completeEquipartiteGraph r k` is equivalent to `∃ r ≥ t, r ∣ |V| ∧ G ≃g turanGraph |V| r`
up to `Nonempty`. -/
theorem nonempty_iso_completeEquipartiteGraph_iff_turanGraph {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (t : ℕ) :
    (∃ r ≥ t, ∃ k ≥ 1, Nonempty (G ≃g completeEquipartiteGraph r k)) ↔
      ∃ r ≥ t, r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r) := by
  constructor
  · rintro ⟨r, hr, k, _, ⟨e⟩⟩
    have hcard : Fintype.card V = r * k := by
      rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact ⟨r, hr, ⟨k, hcard⟩, hcard ▸ ⟨e.trans completeEquipartiteGraph.turanGraph⟩⟩
  · rintro ⟨r, hr, ⟨k, hcard⟩, ⟨e⟩⟩
    have hk : 1 ≤ k := by
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      rcases Nat.eq_zero_or_pos k with rfl | hkpos <;> omega
    refine ⟨r, hr, k, hk, ?_⟩; rw [hcard] at e
    exact ⟨e.trans completeEquipartiteGraph.turanGraph.symm⟩

/-- **Equality Characterization for the Localized Zykov Bound (Nonempty Vertex Set)**: for `2 ≤ t`
and a finite nonempty graph `G`, equality
`∑ T ∈ G.cliqueFinset t, zykovWeight G t T = (Fintype.card V : ℝ) ^ t` holds if and only if `G` is
isomorphic to `completeEquipartiteGraph r k` for some `r ≥ t` and `k ≥ 1`. -/
theorem sum_zykovWeight_eq_card_pow_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    ∑ T ∈ G.cliqueFinset t, zykovWeight G t T = (Fintype.card V : ℝ) ^ t ↔
      ∃ r ≥ t, ∃ k ≥ 1, Nonempty (G ≃g completeEquipartiteGraph r k) := by
  rw [← totalZykovWeight_eq_sum]
  constructor
  · intro heq
    have hmp : (pruneGraph G t).IsCompleteMultipartite :=
      isCompleteMultipartite_pruneGraph_of_max ht fun H ↦ by
        classical
        rw [totalZykovWeight_eq_sum, heq]; exact sum_zykovWeight_le_card_pow H ht
    obtain ⟨r, p, hp_ne, hHStar_eq⟩ := isCompleteMultipartite_comap_quotient hmp
    obtain ⟨htr, k, hk, ⟨e⟩⟩ := exists_iso_completeEquipartiteGraph_of_comap_eq ht hp_ne
      (hHStar_eq ▸ (totalZykovWeight_pruneGraph G ht).trans heq)
    have hG_eq : G = SimpleGraph.comap p (⊤ : SimpleGraph (Fin r)) :=
      (eq_pruneGraph_of_comap_top ht htr hp_ne hHStar_eq).trans hHStar_eq
    exact ⟨r, htr, k, hk, ⟨hG_eq ▸ e⟩⟩
  · rintro ⟨r, htr, k, hk, ⟨e⟩⟩
    have hcard : Fintype.card V = r * k := by
      rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [totalZykovWeight_map_iso e.symm t,
      totalZykovWeight_completeEquipartiteGraph (by omega) htr hk, hcard]

/-- Equivalent `turanGraph` formulation of `sum_zykovWeight_eq_card_pow_iff` on a finite nonempty
vertex type `V`: equality holds if and only if `G ≃g turanGraph (Fintype.card V) r` for some
`r ≥ t` dividing `Fintype.card V`. -/
theorem sum_zykovWeight_eq_card_pow_iff_turanGraph {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    ∑ T ∈ G.cliqueFinset t, zykovWeight G t T = (Fintype.card V : ℝ) ^ t ↔
      ∃ r ≥ t, r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r) :=
  (sum_zykovWeight_eq_card_pow_iff G ht).trans
    (nonempty_iso_completeEquipartiteGraph_iff_turanGraph G t)

/-- Unconditional `[Fintype V]` equality characterization for the localized Zykov bound (`2 ≤ t`),
accounting for `IsEmpty V` alongside nonempty complete equipartite graphs. -/
theorem sum_zykovWeight_eq_card_pow_iff_isEmpty_or {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    ∑ T ∈ G.cliqueFinset t, zykovWeight G t T = (Fintype.card V : ℝ) ^ t ↔
      IsEmpty V ∨ ∃ r ≥ t, ∃ k ≥ 1, Nonempty (G ≃g completeEquipartiteGraph r k) := by
  by_cases hne : Nonempty V
  · rw [sum_zykovWeight_eq_card_pow_iff G ht]
    exact ⟨Or.inr, fun h ↦ h.resolve_left (not_isEmpty_of_nonempty V)⟩
  · have hemp : IsEmpty V := not_nonempty_iff.mp hne
    refine ⟨fun _ ↦ Or.inl hemp, fun _ ↦ le_antisymm (sum_zykovWeight_le_card_pow G ht) ?_⟩
    rw [Fintype.card_eq_zero, Nat.cast_zero, zero_pow (by omega)]
    exact sum_nonneg fun T hT ↦
      (zykovWeight_pos_of_isNClique (by omega) (mem_cliqueFinset_iff.mp hT)).le

/-! ### 3. Section 1 Introduction Results: Bradač's and Turán's Theorems -/

/-- Bradač's localized edge weight $w(e) = \alpha_G(e) / (2 (\alpha_G(e) - 1))$, defined on a
`2`-element vertex subset `T` representing an edge of `G`. -/
noncomputable def bradacEdgeWeight {V : Type*} (G : SimpleGraph V) (T : Finset V) : ℝ :=
  (cliqueMaxCliqueSize G T : ℝ) / (2 * ((cliqueMaxCliqueSize G T : ℝ) - 1))

/-- Definitional unfolding of `bradacEdgeWeight`. -/
theorem bradacEdgeWeight_def {V : Type*} (G : SimpleGraph V) (T : Finset V) :
    bradacEdgeWeight G T =
      (cliqueMaxCliqueSize G T : ℝ) / (2 * ((cliqueMaxCliqueSize G T : ℝ) - 1)) := by rfl

/-- Bijection between `G.edgeFinset` (`Sym2 V`) and `G.cliqueFinset 2` (`Finset V`) via
`Sym2.toFinset`, identifying sums over edges with sums over `2`-cliques. -/
theorem sum_edgeFinset_toFinset_eq_sum_cliqueFinset_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : Finset V → ℝ) :
    ∑ e ∈ G.edgeFinset, f e.toFinset = ∑ T ∈ G.cliqueFinset 2, f T := by
  refine sum_bij (fun e _ ↦ e.toFinset)
    (fun e he ↦ ?_) (fun e₁ he₁ e₂ _ hEq ↦ ?_) (fun T hT ↦ ?_) (fun _ _ ↦ rfl)
  · induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := mem_edgeFinset.mp he
    rw [Sym2.toFinset_mk_eq, mem_cliqueFinset_iff, isNClique_iff, card_pair hadj.ne]
    refine ⟨fun x hx y hy hxy ↦ ?_, rfl⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [adj_comm]
  · induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    have hne₁ : u₁ ≠ v₁ := (mem_edgeFinset.mp he₁).ne
    rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hEq
    have hu₁ : u₁ = u₂ ∨ u₁ = v₂ := by simpa using Finset.ext_iff.mp hEq u₁
    have hv₁ : v₁ = u₂ ∨ v₁ = v₂ := by simpa using Finset.ext_iff.mp hEq v₁
    rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl <;> simp_all [Sym2.eq_swap]
  · have hT' := mem_cliqueFinset_iff.mp hT
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hT'.card_eq
    exact ⟨s(u, v), mem_edgeFinset.mpr
      (hT'.isClique (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v)) huv),
      Sym2.toFinset_mk_eq⟩

private lemma div_two_mul_eq_half_mul (a b : ℝ) : a / (2 * b) = (1 / 2 : ℝ) * (a / b) := by
  rw [div_mul_eq_div_div_swap, one_div, inv_mul_eq_div]

/-- **Bradač's Localized Edge-Weight Inequality** (`cliqueFinset 2` form): for any finite simple
graph `G`, `∑ T ∈ G.cliqueFinset 2, bradacEdgeWeight G T ≤ |V|^2 / 4`. -/
theorem sum_bradacEdgeWeight_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ T ∈ G.cliqueFinset 2, bradacEdgeWeight G T ≤ (Fintype.card V : ℝ) ^ 2 / 4 := by
  rw [sum_congr rfl fun T _ ↦ by rw [bradacEdgeWeight_def, div_two_mul_eq_half_mul],
    ← Finset.mul_sum]
  linarith [sum_cliqueFinset_two_div_sub_one_le G]

/-- **Bradač's Localized Edge-Weight Inequality** (`edgeFinset` form): for any finite simple graph
`G`, `∑ e ∈ G.edgeFinset, bradacEdgeWeight G e.toFinset ≤ |V|^2 / 4`. -/
theorem sum_edgeFinset_bradacWeight_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, bradacEdgeWeight G e.toFinset ≤ (Fintype.card V : ℝ) ^ 2 / 4 := by
  rw [sum_edgeFinset_toFinset_eq_sum_cliqueFinset_two]; exact sum_bradacEdgeWeight_le G

/-- **Turán's Edge Bound** (deduced from Bradač's localized inequality): for `1 ≤ r` and any
$K_{r+1}$-free finite simple graph `G`, `#G.edgeFinset ≤ |V|^2 / 2 * (1 - 1 / r)`. -/
theorem card_edgeFinset_le_turan_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hG : G.CliqueFree (r + 1)) :
    (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 2 * (1 - 1 / (r : ℝ)) := by
  classical
  have hcard_eq : (#G.edgeFinset : ℝ) = (#(G.cliqueFinset 2) : ℝ) := by
    simpa using sum_edgeFinset_toFinset_eq_sum_cliqueFinset_two G (fun _ ↦ (1 : ℝ))
  rcases eq_or_lt_of_le hr with rfl | hr2
  · rw [hcard_eq, cliqueFinset_eq_empty_iff.mpr hG, card_empty]; norm_num
  · have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr1_pos : 0 < (r : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr2]
    have hlow : ∀ T ∈ G.cliqueFinset 2,
        (r : ℝ) / (2 * ((r : ℝ) - 1)) ≤ bradacEdgeWeight G T := fun T hT ↦ by
      have hα_ge : 2 ≤ cliqueMaxCliqueSize G T :=
        le_cliqueMaxCliqueSize_self (mem_cliqueFinset_iff.mp hT)
      have hanti := antitoneOn_zykovAuxWeight (by omega : 1 ≤ 2) hα_ge hr2
        (cliqueMaxCliqueSize_le_of_cliqueFree hG T)
      rw [zykovAuxWeight_two hr2, zykovAuxWeight_two hα_ge] at hanti
      rw [bradacEdgeWeight_def, div_two_mul_eq_half_mul, div_two_mul_eq_half_mul]; linarith
    have hsum_le : (#G.edgeFinset : ℝ) * ((r : ℝ) / (2 * ((r : ℝ) - 1))) ≤
        (Fintype.card V : ℝ) ^ 2 / 4 := by
      rw [hcard_eq]; exact le_trans (by simpa [sum_const, nsmul_eq_mul] using sum_le_sum hlow)
        (sum_bradacEdgeWeight_le G)
    have hmul := mul_le_mul_of_nonneg_right hsum_le
      (div_pos (by linarith) hr_pos : 0 < 2 * ((r : ℝ) - 1) / (r : ℝ)).le
    have hleft : (#G.edgeFinset : ℝ) * ((r : ℝ) / (2 * ((r : ℝ) - 1))) *
        (2 * ((r : ℝ) - 1) / (r : ℝ)) = (#G.edgeFinset : ℝ) := by
      field_simp [hr_pos.ne', hr1_pos.ne']
    have hright : (Fintype.card V : ℝ) ^ 2 / 4 * (2 * ((r : ℝ) - 1) / (r : ℝ)) =
        (Fintype.card V : ℝ) ^ 2 / 2 * (1 - 1 / (r : ℝ)) := by field_simp [hr_pos.ne']; ring
    linarith

/-- **Turán's Extremal Number Bound**: for `1 ≤ r`,
`extremalNumber n K_{r+1} ≤ n^2 / 2 * (1 - 1 / r)`. -/
theorem extremalNumber_top_le_turan_bound (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (extremalNumber n (⊤ : SimpleGraph (Fin (r + 1))) : ℝ) ≤
      (n : ℝ) ^ 2 / 2 * (1 - 1 / (r : ℝ)) := by
  have : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [extremalNumber_top, Fintype.card_fin, Nat.add_sub_cancel]
  simpa [Fintype.card_fin] using
    card_edgeFinset_le_turan_bound (turanGraph n r) hr (turanGraph_cliqueFree (by omega))

/-- **Turán's Extremal Graph Characterization** (`IsTuranMaximal` form): for `1 ≤ r`, a finite
graph `G` is `r`-Turán-maximal iff `G ≃g turanGraph (Fintype.card V) r`. -/
theorem isTuranMaximal_iff_nonempty_iso_turanGraph_paper {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) :
    G.IsTuranMaximal r ↔ Nonempty (G ≃g turanGraph (Fintype.card V) r) :=
  G.isTuranMaximal_iff_nonempty_iso_turanGraph (by omega)

/-- **Turán's Extremal Graph Characterization** (`extremalNumber` form): for `1 ≤ r`, a finite
graph `G` is $K_{r+1}$-free with `#G.edgeFinset = extremalNumber |V| K_{r+1}` iff
`G ≃g turanGraph (Fintype.card V) r`. -/
theorem card_edgeFinset_eq_extremalNumber_top_iff_nonempty_iso_turanGraph_paper {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) :
    (⊤ : SimpleGraph (Fin (r + 1))).Free G ∧
        #G.edgeFinset = extremalNumber (Fintype.card V) (⊤ : SimpleGraph (Fin (r + 1))) ↔
      Nonempty (G ≃g turanGraph (Fintype.card V) r) := by
  have : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  simpa [Fintype.card_fin] using
    (G.card_edgeFinset_eq_extremalNumber_top_iff_nonempty_iso_turanGraph (α := Fin (r + 1)))

/-! ### 4. Classical Zykov Clique-Counting Bound -/

/-- **Zykov's Clique-Counting Inequality**: for `1 ≤ r`, `1 ≤ t`, and any $K_{r+1}$-free finite
graph `G`, `G.copyCount K_t ≤ r.choose t * (|V| / r)^t`. -/
theorem copyCount_top_le_choose_mul_div_pow {V : Type*} [Fintype V] (G : SimpleGraph V)
    {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hG : G.CliqueFree (r + 1)) :
    (G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) ≤
      (r.choose t : ℝ) * ((Fintype.card V : ℝ) / (r : ℝ)) ^ t := by
  classical
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [copyCount_top_fin_one, Nat.choose_one_right, pow_one]
    exact le_of_eq (mul_div_cancel₀ (Fintype.card V : ℝ) (Nat.cast_ne_zero.mpr (by omega))).symm
  · rw [copyCount_top_eq_card_cliqueFinset]
    by_cases htr : t ≤ r
    · have hlow : ∀ T ∈ G.cliqueFinset t, zykovAuxWeight t r ≤ zykovWeight G t T := fun T hT ↦
        zykovWeight_def G t T ▸ antitoneOn_zykovAuxWeight (by omega)
          (le_cliqueMaxCliqueSize_self (mem_cliqueFinset_iff.mp hT)) htr
          (cliqueMaxCliqueSize_le_of_cliqueFree hG T)
      have hsum : (#(G.cliqueFinset t) : ℝ) * zykovAuxWeight t r ≤ (Fintype.card V : ℝ) ^ t :=
        le_trans (by simpa [sum_const, nsmul_eq_mul] using sum_le_sum hlow)
          (sum_zykovWeight_le_card_pow G ht2)
      rw [zykovAuxWeight_def] at hsum
      have hchoose_pos : 0 < (r.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htr)
      have hpow_pos : 0 < (r : ℝ) ^ t := pow_pos (Nat.cast_pos.mpr (by omega)) t
      rw [div_pow, mul_div_assoc', le_div_iff₀ hpow_pos]
      have hmul := mul_le_mul_of_nonneg_left hsum hchoose_pos.le
      have hcancel : (r.choose t : ℝ) *
          ((#(G.cliqueFinset t) : ℝ) * ((r : ℝ) ^ t / (r.choose t : ℝ))) =
          (#(G.cliqueFinset t) : ℝ) * (r : ℝ) ^ t := by field_simp [hchoose_pos.ne']
      linarith
    · rw [cliqueFinset_eq_empty_iff.mpr (hG.mono (by omega)), card_empty, Nat.cast_zero]
      positivity

/-- Cleared-denominator form of `copyCount_top_le_choose_mul_div_pow` (`1 ≤ t`): in any
$K_{r+1}$-free finite graph `G`, `r^t * G.copyCount K_t ≤ r.choose t * |V|^t`. -/
theorem pow_mul_copyCount_top_le_choose_mul_card_pow {V : Type*} [Fintype V] (G : SimpleGraph V)
    {r t : ℕ} (ht : 1 ≤ t) (hG : G.CliqueFree (r + 1)) :
    (r : ℝ) ^ t * (G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) ≤
      (r.choose t : ℝ) * (Fintype.card V : ℝ) ^ t := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Nat.cast_zero, zero_pow (by omega), zero_mul, Nat.choose_eq_zero_of_lt (by omega : 0 < t),
      Nat.cast_zero, zero_mul]
  · have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
    have h := mul_le_mul_of_nonneg_left
      (copyCount_top_le_choose_mul_div_pow G hr ht hG) (pow_nonneg hr_pos.le t)
    rwa [show (r : ℝ) ^ t * ((r.choose t : ℝ) * ((Fintype.card V : ℝ) / (r : ℝ)) ^ t) =
      (r.choose t : ℝ) * (Fintype.card V : ℝ) ^ t by rw [div_pow]; field_simp [hr_pos.ne']] at h

/-! ### 5. Attainment, Sharpness, and Counterexample Witnesses -/

/-- Simultaneous attainment witness on $K_{2, 2, 2} = \mathrm{completeEquipartiteGraph}\ 3\ 2$
at `r = 3, t = 3`: $K_4$-free with `8` triangles, attaining `216 = 6^3` and `8 = (6/3)^3`. -/
theorem completeEquipartiteGraph_three_two_zykov_witness :
    (completeEquipartiteGraph 3 2).CliqueFree 4 ∧
      (completeEquipartiteGraph 3 2).copyCount (⊤ : SimpleGraph (Fin 3)) = 8 ∧
      ∑ T ∈ (completeEquipartiteGraph 3 2).cliqueFinset 3,
        zykovWeight (completeEquipartiteGraph 3 2) 3 T = 216 ∧
      (216 : ℝ) = (Fintype.card (Fin 3 × Fin 2) : ℝ) ^ 3 ∧
      ((completeEquipartiteGraph 3 2).copyCount (⊤ : SimpleGraph (Fin 3)) : ℝ) =
        ((3 : ℕ).choose 3 : ℝ) * ((Fintype.card (Fin 3 × Fin 2) : ℝ) / 3) ^ 3 := by
  have hcopy : (completeEquipartiteGraph 3 2).copyCount (⊤ : SimpleGraph (Fin 3)) = 8 := by
    rw [copyCount_top_eq_card_cliqueFinset]; decide
  have hsum : ∑ T ∈ (completeEquipartiteGraph 3 2).cliqueFinset 3,
      zykovWeight (completeEquipartiteGraph 3 2) 3 T = 216 := by
    have heq := (sum_zykovWeight_eq_card_pow_iff (completeEquipartiteGraph 3 2)
      (by decide : 2 ≤ 3)).mpr ⟨3, le_rfl, 2, by decide, ⟨Iso.refl⟩⟩
    rw [heq, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; norm_num
  refine ⟨cliqueFree_comap_top_fin Prod.fst (by decide), hcopy, hsum, ?_, ?_⟩ <;>
    · simp only [hcopy, Fintype.card_prod, Fintype.card_fin]; norm_num

/-- Counterexample witness on $K_{1, 2}$ (`completeBipartiteGraph (Fin 1) (Fin 2)`): at `t = 2`,
the localized Zykov sum is `8 < 9 = 3^2`, showing equality requires equal part sizes (`r ∣ n`). -/
theorem completeBipartiteGraph_one_two_zykov_lt_witness :
    (let _ := Classical.decRel (completeBipartiteGraph (Fin 1) (Fin 2)).Adj
    ∑ T ∈ (completeBipartiteGraph (Fin 1) (Fin 2)).cliqueFinset 2,
        zykovWeight (completeBipartiteGraph (Fin 1) (Fin 2)) 2 T = 8) ∧
      (8 : ℝ) < (Fintype.card (Fin 1 ⊕ Fin 2) : ℝ) ^ 2 ∧
      ¬ ∃ r ≥ 2, ∃ k ≥ 1,
        Nonempty (completeBipartiteGraph (Fin 1) (Fin 2) ≃g completeEquipartiteGraph r k) := by
  let _ := Classical.decRel (completeBipartiteGraph (Fin 1) (Fin 2)).Adj
  let p : Fin 1 ⊕ Fin 2 → Fin 2 := fun v ↦ if v.isLeft then 0 else 1
  have hG : completeBipartiteGraph (Fin 1) (Fin 2) =
      SimpleGraph.comap p (⊤ : SimpleGraph (Fin 2)) := by
    ext x y; rcases x with _ | _ <;> rcases y with _ | _ <;> simp [p]
  have hp0 : #(partFinset p 0) = 1 := by rw [partFinset_def]; decide
  have hp1 : #(partFinset p 1) = 2 := by rw [partFinset_def]; decide
  have hp_ne : ∀ i : Fin 2, (partFinset p i).Nonempty := fun i ↦ by
    fin_cases i <;> exact card_pos.mp (by simp [hp0, hp1])
  have hsum : ∑ T ∈ (completeBipartiteGraph (Fin 1) (Fin 2)).cliqueFinset 2,
      zykovWeight (completeBipartiteGraph (Fin 1) (Fin 2)) 2 T = 8 := by
    rw [← totalZykovWeight_eq_sum, hG, totalZykovWeight_comap_top_eq le_rfl hp_ne,
      show (univ : Finset (Fin 2)).powersetCard 2 = {{0, 1}} by decide, sum_singleton,
      prod_pair (by decide : (0 : Fin 2) ≠ 1), hp0, hp1, zykovAuxWeight_def]; norm_num
  have hlt : (8 : ℝ) < (Fintype.card (Fin 1 ⊕ Fin 2) : ℝ) ^ 2 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; norm_num
  exact ⟨hsum, hlt, fun hEq ↦ by
    linarith [(sum_zykovWeight_eq_card_pow_iff (completeBipartiteGraph (Fin 1) (Fin 2))
      (by decide : 2 ≤ 2)).mpr hEq]⟩

/-- Counterexample witness on $\overline{K_3} = (\bot : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ 3))$
(`3` equal independent singleton parts with no edges): at `t = 2`, the localized Zykov sum is
`0 < 9 = 3^2`, showing equality requires a *complete* multipartite graph. -/
theorem bot_fin_three_zykov_lt_witness :
    (∀ i : Fin 3, (⊥ : SimpleGraph (Fin 3)).IsIndepSet ({i} : Set (Fin 3))) ∧
      ∑ T ∈ (⊥ : SimpleGraph (Fin 3)).cliqueFinset 2,
        zykovWeight (⊥ : SimpleGraph (Fin 3)) 2 T = 0 ∧
      (0 : ℝ) < (Fintype.card (Fin 3) : ℝ) ^ 2 ∧
      ¬ ∃ r ≥ 2, ∃ k ≥ 1,
        Nonempty ((⊥ : SimpleGraph (Fin 3)) ≃g completeEquipartiteGraph r k) := by
  have hemp : (⊥ : SimpleGraph (Fin 3)).cliqueFinset 2 = ∅ := by decide
  have hsum : ∑ T ∈ (⊥ : SimpleGraph (Fin 3)).cliqueFinset 2,
      zykovWeight (⊥ : SimpleGraph (Fin 3)) 2 T = 0 := by rw [hemp, sum_empty]
  have hlt : (0 : ℝ) < (Fintype.card (Fin 3) : ℝ) ^ 2 := by rw [Fintype.card_fin]; norm_num
  exact ⟨fun _ _ _ _ _ _ h ↦ h, hsum, hlt, fun hEq ↦ by
    linarith [(sum_zykovWeight_eq_card_pow_iff (⊥ : SimpleGraph (Fin 3))
      (by decide : 2 ≤ 2)).mpr hEq]⟩

/-- Boundary witness on `(⊥ : SimpleGraph (Fin 0))` at `t = 2`: equality `0 = 0^2` holds in
`sum_zykovWeight_eq_card_pow_iff_isEmpty_or`, showing `[Nonempty V]` is needed for `r ≥ 2`. -/
theorem bot_fin_zero_zykov_eq_witness :
    ∑ T ∈ (⊥ : SimpleGraph (Fin 0)).cliqueFinset 2,
        zykovWeight (⊥ : SimpleGraph (Fin 0)) 2 T = (Fintype.card (Fin 0) : ℝ) ^ 2 ∧
      ¬ ∃ r ≥ 2, ∃ k ≥ 1,
        Nonempty ((⊥ : SimpleGraph (Fin 0)) ≃g completeEquipartiteGraph r k) := by
  refine ⟨(sum_zykovWeight_eq_card_pow_iff_isEmpty_or (⊥ : SimpleGraph (Fin 0))
    (by decide : 2 ≤ 2)).mpr (Or.inl inferInstance), fun ⟨r, hr, k, hk, ⟨e⟩⟩ ↦ ?_⟩
  have hcard := Fintype.card_congr e.toEquiv
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  have := Nat.mul_pos (by omega : 0 < r) (by omega : 0 < k); omega

end Papers.arxiv_2301_05678
