module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Fleischmann, Guillermo A. Gamboa Q.,
   Karthik C. S., Josef Matějka, Jakub Petr, "On Steiner Trees of the Regular Simplex",
   arXiv:2312.01252, https://arxiv.org/abs/2312.01252. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01252.TopologyAndSimplex

import Papers.arxiv_2312_01252.CoordinateBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Section 5.1 (Part 2): Simplex Faces, Ray Exits, and the `1 / √3` Terminal-Steiner Bound

This module formalizes the second half of Section 5.1 (`arxiv.tex:466-559`) of Fleischmann,
Gamboa, Karthik C. S., Matějka, and Petr, *On Steiner Trees of the Regular Simplex*
(`arXiv:2312.01252`), proved under standard Lean axioms:

* **Corollary 5.3 (`arxiv.tex:466-468`)**: all terminals of an optimal Steiner
  tree of the regular `n`-simplex (`2 ≤ n`) are leaves (`cor_5_5_terminals_are_leaves`), paired
  with the fixed-topology counterexample `cor_5_5_counterexample_fixed_topology`;
* **Lemma 5.4 (`arxiv.tex:474-477`)**: simplex-face ray-exit
  dichotomy (`lem_5_6_ray_exits_not_both_in_face`);
* **Corollary 5.5 (`arxiv.tex:487-489`)**: rays away from a terminal-
  adjacent Steiner point exit on `simplexFace n i` (`cor_5_7_other_rays_mem_simplexFace`);
* **Theorem 5.6 (`arxiv.tex:500-502`)**: strict `1 / √3` lower bound on
  terminal-to-Steiner edge lengths (`thm_5_8_terminal_steiner_dist_gt_inv_sqrt_three`);
* **Remark 5.7 (`arxiv.tex:557-559`)**: exact `√(2 / 3)` terminal-to-Steiner edge length for two
  terminals sharing an adjacent Steiner point (`rem_5_9_shared_steiner_terminal_dist`).
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_01252

open PaperLib PaperLib.EuclideanGeometry PaperLib.SimpleGraph

/-! ### 4. Corollary 5.3, Lemma 5.4, Corollary 5.5, Theorem 5.6, and Remark 5.7 -/

/-- **Corollary 5.3 (Repaired for Optimal Steiner Trees; `arxiv.tex:466-468`)**:
in any optimal Steiner tree `T` of the regular `n`-simplex (`2 ≤ n`), every terminal is a leaf
(`vertexDegree = 1`), and consequently `T.IsFull`. -/
theorem cor_5_5_terminals_are_leaves {n : ℕ} (hn : 2 ≤ n)
    (T : SteinerTree (regularSimplexTerminals n)) (hopt : T.IsOptimal) :
    (∀ p : ↥T.vertices, p.1 ∈ regularSimplexTerminals n → T.vertexDegree p = 1) ∧
      T.IsFull := by
  have hcard2 : 2 ≤ (regularSimplexTerminals n).card := by
    rw [card_regularSimplexTerminals]; exact hn
  have hne : (regularSimplexTerminals n).Nonempty :=
    regularSimplexTerminals_nonempty (by omega)
  have hleaf : ∀ p : ↥T.vertices, p.1 ∈ regularSimplexTerminals n → T.vertexDegree p = 1 := by
    intro p hp
    obtain ⟨k, hk⟩ := mem_regularSimplexTerminals_iff.mp hp
    have hkP : simplexVertex n k ∈ regularSimplexTerminals n := hk.symm ▸ hp
    have hp_eq : p = ⟨simplexVertex n k, T.subset_vertices hkP⟩ := Subtype.ext hk.symm
    rw [hp_eq]
    refine lem_3_4_extreme_coord_terminal_is_leaf hcard2 hkP (fun i ↦ ?_) T hopt.1
    by_cases hik : i = k
    · refine Or.inl fun q hq ↦ ?_
      obtain ⟨j, rfl⟩ := mem_regularSimplexTerminals_iff.mp hq
      subst hik; simp only [simplexVertex_apply]; split_ifs <;> norm_num
    · refine Or.inr fun q hq ↦ ?_
      obtain ⟨j, rfl⟩ := mem_regularSimplexTerminals_iff.mp hq
      simp only [simplexVertex_apply, hik, ↓reduceIte]; split_ifs <;> norm_num
  exact ⟨hleaf, (T.isFull_iff_forall_terminal_vertexDegree_eq_one hcard2
    (hopt.isCandidateOptimal hne).2).mpr hleaf⟩

/-- **Counterexample to Literal Fixed-Topology Corollary 5.3 (`arxiv.tex:466-468`)**:
on `regularSimplexTerminals 3`, the `2`-edge spanning path `e_0 — e_1 — e_2` (which has `0` Steiner
points and fixed terminal positions, hence satisfies `IsRelativelyMinimal`) has terminal `e_1` of
degree `2 ≠ 1`. -/
theorem cor_5_5_counterexample_fixed_topology :
    ∃ T : SteinerTree (regularSimplexTerminals 3),
      IsRelativelyMinimal T ∧
      ∃ p : ↥T.vertices, p.1 ∈ regularSimplexTerminals 3 ∧ T.vertexDegree p = 2 := by
  classical
  let P := regularSimplexTerminals 3
  let q0 : ↥P := ⟨simplexVertex 3 0, simplexVertex_mem_regularSimplexTerminals 3 0⟩
  let q1 : ↥P := ⟨simplexVertex 3 1, simplexVertex_mem_regularSimplexTerminals 3 1⟩
  let q2 : ↥P := ⟨simplexVertex 3 2, simplexVertex_mem_regularSimplexTerminals 3 2⟩
  have hne01 : q0 ≠ q1 := fun h ↦
    absurd (simplexVertex_injective 3 (congrArg Subtype.val h)) (by decide)
  have hne12 : q1 ≠ q2 := fun h ↦
    absurd (simplexVertex_injective 3 (congrArg Subtype.val h)) (by decide)
  have hne02 : q0 ≠ q2 := fun h ↦
    absurd (simplexVertex_injective 3 (congrArg Subtype.val h)) (by decide)
  have huniv : ∀ q : ↥P, q = q0 ∨ q = q1 ∨ q = q2 := by
    rintro ⟨x, hx⟩
    obtain ⟨i, rfl⟩ := mem_regularSimplexTerminals_iff.mp hx
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  let E_set : Finset (Sym2 ↥P) := {s(q0, q1), s(q1, q2)}
  let G : _root_.SimpleGraph ↥P := _root_.SimpleGraph.fromEdgeSet (E_set : Set (Sym2 ↥P))
  have hG_adj : ∀ u v : ↥P, G.Adj u v ↔ s(u, v) ∈ E_set := fun u v ↦ by
    rw [_root_.SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    rintro rfl
    simp only [E_set, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at h
    rcases h with (⟨rfl, h⟩ | ⟨rfl, h⟩) | (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact hne01 h
    · exact hne01 h.symm
    · exact hne12 h
    · exact hne12 h.symm
  have hG_edges_any : ∀ (inst : Fintype G.edgeSet),
      @_root_.SimpleGraph.edgeFinset _ G inst = E_set := fun inst ↦ by
    ext e
    rw [@_root_.SimpleGraph.mem_edgeFinset _ G e inst]
    induction e using Sym2.ind with
    | _ u v => exact hG_adj u v
  have hG_tree : G.IsTree := by
    rw [_root_.SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨{ preconnected := ?_, nonempty := ⟨q1⟩ }, ?_⟩
    · have hr1 : ∀ q : ↥P, G.Reachable q1 q := fun q ↦ by
        rcases huniv q with rfl | rfl | rfl
        · exact ((hG_adj q1 q0).mpr (by rw [Sym2.eq_swap]; simp [E_set])).reachable
        · exact _root_.SimpleGraph.Reachable.refl q1
        · exact ((hG_adj q1 q2).mpr (by simp [E_set])).reachable
      exact fun a b ↦ (hr1 a).symm.trans (hr1 b)
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_of_finset' E_set (fun e ↦ by
          rw [← @_root_.SimpleGraph.mem_edgeFinset _ G e (Fintype.ofFinite _), hG_edges_any _]),
        Finset.card_pair (by simp [hne01, hne02]), Fintype.card_coe,
        card_regularSimplexTerminals]
  let T : SteinerTree P := ⟨P, Finset.Subset.refl P, G, hG_tree⟩
  refine ⟨T, ⟨fun s hs ↦ (hs s.2).elim, fun f hf ↦ ?_⟩, q1, q1.2, ?_⟩
  · have hfeq : f = (Subtype.val : ↥P → _) := funext fun p ↦ hf p p.2
    rw [T.cost_eq_sum, hG_edges_any _, hfeq]
  · rw [T.vertexDegree_eq_degree]
    have hdeg_q1 : ∀ (inst : Fintype (G.neighborSet q1)),
        @_root_.SimpleGraph.degree _ G q1 inst = 2 := fun inst ↦ by
      rw [← @_root_.SimpleGraph.card_neighborFinset_eq_degree _ G q1 inst]
      have hN : @_root_.SimpleGraph.neighborFinset _ G q1 inst = {q0, q2} := by
        rw [Subsingleton.elim inst (by infer_instance)]
        ext q; rw [_root_.SimpleGraph.mem_neighborFinset, hG_adj]
        rcases huniv q with rfl | rfl | rfl <;>
          simp [E_set, hne01, hne12, hne02, hne01.symm, hne12.symm, hne02.symm]
      rw [hN, Finset.card_pair hne02]
    exact hdeg_q1 _

/-- Boundary ray-exit scalar `t > 0` from a strict interior point `s` of the regular `n`-simplex
along a zero-sum nonzero direction `d` (`∑ j, d j = 0`, `d ≠ 0`). -/
@[expose]
def simplexDirExitParam {n : ℕ} (s d : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  let S_neg : Finset (Fin n) := Finset.univ.filter fun j ↦ d j < 0
  exact if h : S_neg.Nonempty then S_neg.inf' h (fun j ↦ s j / (-d j)) else 0

theorem le_simplexDirExitParam_iff {n : ℕ} {s d : EuclideanSpace ℝ (Fin n)}
    (h : ∃ j : Fin n, d j < 0) {c : ℝ} :
    c ≤ simplexDirExitParam s d ↔ ∀ j : Fin n, d j < 0 → c ≤ s j / (-d j) := by
  classical
  let S_neg : Finset (Fin n) := Finset.univ.filter fun j ↦ d j < 0
  obtain ⟨j₀, hj₀⟩ := h
  have hne : S_neg.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have hparam_eq : simplexDirExitParam s d = S_neg.inf' hne (fun j ↦ s j / (-d j)) := by
    simp [simplexDirExitParam, S_neg, hne]
  simp only [hparam_eq, S_neg, Finset.le_inf'_iff, Finset.mem_filter, Finset.mem_univ, true_and]

theorem simplexDirExitParam_eq_zero_of_nonneg {n : ℕ} {s d : EuclideanSpace ℝ (Fin n)}
    (h : ∀ j : Fin n, 0 ≤ d j) :
    simplexDirExitParam s d = 0 := by
  classical
  let S_neg : Finset (Fin n) := Finset.univ.filter fun j ↦ d j < 0
  have hemp : ¬ S_neg.Nonempty := fun ⟨j, hj⟩ ↦
    not_lt_of_ge (h j) (Finset.mem_filter.mp hj).2
  simp [simplexDirExitParam, S_neg, hemp]

/-- Boundary ray-exit point `s + t • d` on the boundary of
`convexHull ℝ (regularSimplexTerminals n)` for the ray starting at `s` in direction `d`
(`arxiv.tex:475-477`). -/
@[expose]
def simplexDirExit {n : ℕ} (s d : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  s + simplexDirExitParam s d • d

theorem simplexDirExit_eq {n : ℕ} (s d : EuclideanSpace ℝ (Fin n)) :
    simplexDirExit s d = s + simplexDirExitParam s d • d :=
  rfl

/-- Fundamental properties of `simplexDirExit s d` for a strict interior point `s` (`∀ j, 0 < s j`,
`∑ j, s j = 1`) and a nonzero zero-sum direction `d` (`∑ j, d j = 0`, `d ≠ 0`):
1. `0 < simplexDirExitParam s d`;
2. `simplexDirExit s d ∈ convexHull ℝ (regularSimplexTerminals n)`;
3. `∃ j₀ : Fin n, (simplexDirExit s d) j₀ = 0`. -/
theorem simplexDirExit_mem_boundary {n : ℕ} {s d : EuclideanSpace ℝ (Fin n)}
    (hs_pos : ∀ j : Fin n, 0 < s j) (hs_sum : ∑ j : Fin n, s j = 1)
    (hd_sum : ∑ j : Fin n, d j = 0) (hd_ne : d ≠ 0) :
    0 < simplexDirExitParam s d ∧
      simplexDirExit s d ∈
        convexHull ℝ ((regularSimplexTerminals n : Finset _) : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ j₀ : Fin n, simplexDirExit s d j₀ = 0 := by
  classical
  let S_neg : Finset (Fin n) := Finset.univ.filter fun j ↦ d j < 0
  have hneg_ne : S_neg.Nonempty := by
    by_contra hnot
    rw [Finset.not_nonempty_iff_eq_empty] at hnot
    have hnn : ∀ j : Fin n, 0 ≤ d j := fun j ↦ by
      by_contra hlt
      push Not at hlt
      have : j ∈ S_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
      rw [hnot] at this; exact Finset.notMem_empty j this
    have hall0 : ∀ j : Fin n, d j = 0 := fun j ↦
      le_antisymm ((Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ j)).trans hd_sum.le)
        (hnn j)
    exact hd_ne (by ext j; exact hall0 j)
  have hparam_eq : simplexDirExitParam s d = S_neg.inf' hneg_ne (fun j ↦ s j / (-d j)) := by
    simp [simplexDirExitParam, S_neg, hneg_ne]
  have ht_pos : 0 < simplexDirExitParam s d := by
    rw [hparam_eq, Finset.lt_inf'_iff]
    intro j hj
    have hdj : d j < 0 := (Finset.mem_filter.mp hj).2
    exact div_pos (hs_pos j) (neg_pos.mpr hdj)
  refine ⟨ht_pos, ?_, ?_⟩
  · rw [mem_convexHull_regularSimplexTerminals_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · simp only [simplexDirExit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hdj : d j < 0
      · have hle : simplexDirExitParam s d ≤ s j / (-d j) := by
          rw [hparam_eq]
          exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdj⟩)
        have hmul : simplexDirExitParam s d * (-d j) ≤ s j :=
          (le_div_iff₀ (neg_pos.mpr hdj)).mp hle
        linarith
      · push Not at hdj
        nlinarith [hs_pos j, ht_pos]
    · simp only [simplexDirExit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs_sum, hd_sum, mul_zero, add_zero]
  · obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hneg_ne (fun j ↦ s j / (-d j))
    refine ⟨j₀, ?_⟩
    have hdj₀ : d j₀ < 0 := (Finset.mem_filter.mp hj₀_mem).2
    have hne : d j₀ ≠ 0 := hdj₀.ne
    change s j₀ + simplexDirExitParam s d * d j₀ = 0
    rw [hparam_eq, hj₀_eq]
    field_simp [hne]
    ring

/-- If `u` and `v` both have strictly positive coordinates summing to `1` (`u ≠ v`), the ray from
`u` through `v` has the exact same boundary exit as the ray from `v` in direction `v - u`. -/
theorem simplexDirExit_step_eq {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu_pos : ∀ j : Fin n, 0 < u j) (_hv_pos : ∀ j : Fin n, 0 < v j)
    (hu_sum : ∑ j : Fin n, u j = 1) (hv_sum : ∑ j : Fin n, v j = 1) (huv : u ≠ v) :
    simplexDirExit v (v - u) = simplexDirExit u (v - u) := by
  classical
  let d := v - u
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr huv.symm
  have hd_sum : ∑ j : Fin n, d j = 0 := by
    simp only [d, PiLp.sub_apply, Finset.sum_sub_distrib, hv_sum, hu_sum, sub_self]
  let S_neg : Finset (Fin n) := Finset.univ.filter fun j ↦ d j < 0
  have hneg_ne : S_neg.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := (simplexDirExit_mem_boundary hu_pos hu_sum hd_sum hd_ne).2.2
    by_contra hnot
    rw [Finset.not_nonempty_iff_eq_empty] at hnot
    have hdj₀ : 0 ≤ d j₀ := by
      by_contra hlt; push Not at hlt
      have : j₀ ∈ S_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hlt⟩
      rw [hnot] at this; exact Finset.notMem_empty j₀ this
    have ht_pos := (simplexDirExit_mem_boundary hu_pos hu_sum hd_sum hd_ne).1
    simp only [simplexDirExit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hj₀
    nlinarith [hu_pos j₀]
  have hparam_rel : simplexDirExitParam u d = simplexDirExitParam v d + 1 := by
    have hu_p : simplexDirExitParam u d = S_neg.inf' hneg_ne (fun j ↦ u j / (-d j)) := by
      simp [simplexDirExitParam, S_neg, hneg_ne]
    have hv_p : simplexDirExitParam v d = S_neg.inf' hneg_ne (fun j ↦ v j / (-d j)) := by
      simp [simplexDirExitParam, S_neg, hneg_ne]
    have hpoint : ∀ j ∈ S_neg, u j / (-d j) = v j / (-d j) + 1 := fun j hj ↦ by
      have hdj : d j < 0 := (Finset.mem_filter.mp hj).2
      have hne : d j ≠ 0 := hdj.ne
      have hvu : v j = u j + d j := by simp [d]
      rw [hvu]
      field_simp [hne]
      ring
    rw [hu_p, hv_p]
    apply le_antisymm
    · obtain ⟨j₀, hj₀_in, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hneg_ne (fun j ↦ v j / (-d j))
      calc S_neg.inf' hneg_ne (fun j ↦ u j / (-d j))
          ≤ u j₀ / (-d j₀) := Finset.inf'_le _ hj₀_in
        _ = v j₀ / (-d j₀) + 1 := hpoint j₀ hj₀_in
        _ = S_neg.inf' hneg_ne (fun j ↦ v j / (-d j)) + 1 := by rw [hj₀_eq]
    · obtain ⟨j₀, hj₀_in, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hneg_ne (fun j ↦ u j / (-d j))
      have hle_j₀ : S_neg.inf' hneg_ne (fun j ↦ v j / (-d j)) ≤ v j₀ / (-d j₀) :=
        Finset.inf'_le _ hj₀_in
      calc S_neg.inf' hneg_ne (fun j ↦ v j / (-d j)) + 1
          ≤ v j₀ / (-d j₀) + 1 := by linarith
        _ = u j₀ / (-d j₀) := (hpoint j₀ hj₀_in).symm
        _ = S_neg.inf' hneg_ne (fun j ↦ u j / (-d j)) := by rw [hj₀_eq]
  simp only [simplexDirExit]
  change v + simplexDirExitParam v d • d = u + simplexDirExitParam u d • d
  rw [hparam_rel]
  have hv_eq : v = u + d := by simp [d]
  rw [hv_eq]
  module

/-- When the target point is a terminal `simplexVertex n k`, `simplexDirExit s (e_k - s) = e_k`. -/
theorem simplexDirExit_simplexVertex {n : ℕ} (hn : 2 ≤ n)
    {s : EuclideanSpace ℝ (Fin n)} (hs_pos : ∀ j : Fin n, 0 < s j)
    (hs_sum : ∑ j : Fin n, s j = 1) (k : Fin n) :
    simplexDirExit s (simplexVertex n k - s) = simplexVertex n k := by
  classical
  let d := simplexVertex n k - s
  have hsk_lt1 : s k < 1 := by
    obtain ⟨m, hm_ne⟩ : ∃ m : Fin n, m ≠ k := by
      by_cases hk0 : k.1 = 0
      · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
        have hval := congrArg Fin.val h; dsimp only at hval; omega
      · exact ⟨⟨0, by omega⟩, fun h ↦ hk0 (congrArg Fin.val h).symm⟩
    have hpair : s m + s k ≤ ∑ j : Fin n, s j := by
      rw [← Finset.sum_pair hm_ne]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ ↦ (hs_pos j).le
    linarith [hs_pos m]
  let S_neg : Finset (Fin n) := Finset.univ.filter fun j ↦ d j < 0
  have hS_eq : S_neg = (Finset.univ : Finset (Fin n)).erase k := by
    ext j
    simp only [S_neg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, d,
      PiLp.sub_apply, simplexVertex_apply]
    by_cases hjk : j = k
    · subst hjk; simp; linarith
    · simp [hjk, hs_pos j]
  have hS_ne : S_neg.Nonempty := by
    rw [hS_eq]
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    omega
  have hparam1 : simplexDirExitParam s d = 1 := by
    have hp : simplexDirExitParam s d = S_neg.inf' hS_ne (fun j ↦ s j / (-d j)) := by
      simp [simplexDirExitParam, S_neg, hS_ne]
    rw [hp]
    have hconst : ∀ j ∈ S_neg, s j / (-d j) = 1 := fun j hj ↦ by
      have hjk : j ≠ k := (Finset.mem_erase.mp (hS_eq ▸ hj)).1
      simp only [d, PiLp.sub_apply, simplexVertex_apply, hjk, ↓reduceIte, zero_sub, neg_neg]
      exact div_self (hs_pos j).ne'
    apply le_antisymm
    · obtain ⟨j₀, hj₀⟩ := hS_ne
      exact (Finset.inf'_le _ hj₀).trans (hconst j₀ hj₀).le
    · exact Finset.le_inf' hS_ne _ fun j hj ↦ (hconst j hj).ge
  simp [simplexDirExit, hparam1, d]

/-- Strict coordinate positivity for every Steiner point of an optimal Steiner tree on
`regularSimplexTerminals n` (`3 ≤ n`). -/
private lemma steiner_pos_and_sum_regularSimplex {n : ℕ} (hn : 3 ≤ n)
    {T : SteinerTree (regularSimplexTerminals n)} (hopt : T.IsOptimal)
    {s : ↥T.vertices} (hsP : s.1 ∉ regularSimplexTerminals n) :
    (∀ j : Fin n, 0 < (s : EuclideanSpace ℝ (Fin n)) j) ∧
      ∑ j : Fin n, (s : EuclideanSpace ℝ (Fin n)) j = 1 := by
  have hP_ne := regularSimplexTerminals_nonempty (d := n) (by omega)
  have hfull := (cor_5_5_terminals_are_leaves (by omega) T hopt).2
  have hvary : ∀ j : Fin n, ∃ p ∈ regularSimplexTerminals n,
      ∃ q ∈ regularSimplexTerminals n, p j ≠ q j := by
    intro j
    obtain ⟨m, hm_ne⟩ : ∃ m : Fin n, m ≠ j := by
      by_cases hj0 : j.1 = 0
      · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
        have hval := congrArg Fin.val h; dsimp only at hval; omega
      · exact ⟨⟨0, by omega⟩, fun h ↦ hj0 (congrArg Fin.val h).symm⟩
    refine ⟨simplexVertex n j, simplexVertex_mem_regularSimplexTerminals n j,
      simplexVertex n m, simplexVertex_mem_regularSimplexTerminals n m, ?_⟩
    simp [simplexVertex_apply, hm_ne.symm]
  have hconv := (mem_convexHull_regularSimplexTerminals_iff.mp
    (T.vertices_subset_convexHull hP_ne hopt.1 s.2))
  refine ⟨fun j ↦ ?_, hconv.2⟩
  have hlt := (lem_3_2_strict_coord_bounds_of_isFull hP_ne hvary T hfull hopt hsP j).1
  have hinf_ge0 : 0 ≤ (regularSimplexTerminals n).inf' hP_ne (fun p ↦ p j) :=
    (Finset.le_inf'_iff hP_ne _).mpr fun p hp ↦
      (mem_convexHull_regularSimplexTerminals_iff.mp (subset_convexHull ℝ _ hp)).1 j
  linarith

/-- Any optimal Steiner tree of `regularSimplexTerminals n` (`1 ≤ n`) containing a Steiner point and
an incident edge must have `3 ≤ n`. -/
private lemma three_le_of_isOptimal_steinerPoint {n : ℕ} (i : Fin n)
    {T : SteinerTree (regularSimplexTerminals n)} (hopt : T.IsOptimal)
    {s u : ↥T.vertices} (hsP : s.1 ∉ regularSimplexTerminals n)
    (hsu : T.graph.Adj s u) : 3 ≤ n := by
  classical
  by_contra hlt
  have hsp_pos : 0 < T.steinerPoints.card :=
    Finset.card_pos.mpr ⟨s.1, T.mem_steinerPoints.mpr ⟨s.2, hsP⟩⟩
  by_cases hn2 : 2 ≤ n
  · have hle := thm_2_3_card_steinerPoints_le
      (by rw [card_regularSimplexTerminals]; exact hn2) T hopt
    rw [card_regularSimplexTerminals] at hle
    omega
  · have hn1 : n = 1 := by have := i.isLt; omega
    subst hn1
    obtain ⟨T₀, hT₀_V⟩ := exists_spanning_steinerTree
      (regularSimplexTerminals_nonempty (d := 1) (by decide))
    have hT₀_0 : T₀.cost = 0 := by
      have hc0 := T₀.isTree.card_edgeFinset
      have hcard1 : T₀.vertices.card = 1 := by rw [hT₀_V, card_regularSimplexTerminals]
      rw [Fintype.card_coe, hcard1] at hc0
      have hemp : T₀.graph.edgeFinset = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [SteinerTree.cost_eq_sum]
      simp [hemp]
    have hpos : 0 < dist s.1 u.1 :=
      dist_pos.mpr fun h ↦ T.graph.ne_of_adj hsu (Subtype.ext h)
    have hle_T : dist s.1 u.1 ≤ T.cost := by
      rw [SteinerTree.cost_eq_sum, ← edgeLength_mk (Subtype.val : ↥T.vertices → _) s u]
      exact Finset.single_le_sum (fun e _ ↦ edgeLength_nonneg _ e) (T.graph.mem_edgeFinset.mpr hsu)
    exact not_lt_of_ge (hopt.1 T₀) (by linarith)

/-- **Lemma 5.4 (`arxiv.tex:474-477`)**:
let `T` be an optimal Steiner tree of the regular `n`-simplex, `s` a Steiner point of `T` with three
distinct neighbors `u, v, w`, `a = simplexDirExit (s : _) ((s : _) - (u : _))` the boundary
intersection of the ray from `u` through `s`, and `b = simplexDirExit (s : _) ((v : _) - (s : _))`,
`c = simplexDirExit (s : _) ((w : _) - (s : _))` the boundary intersections of the rays from `s`
through `v` and `w`. If `a ∉ simplexFace n i`, then `b ∉ simplexFace n i` or `c ∉ simplexFace n i`.
-/
theorem lem_5_6_ray_exits_not_both_in_face {n : ℕ}
    {T : SteinerTree (regularSimplexTerminals n)} (hopt : T.IsOptimal)
    {s u v w : ↥T.vertices} (hsP : s.1 ∉ regularSimplexTerminals n)
    (hsu : T.graph.Adj s u) (hsv : T.graph.Adj s v) (hsw : T.graph.Adj s w)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (i : Fin n)
    (ha : simplexDirExit s.1 (s.1 - u.1) ∉ simplexFace n i) :
    simplexDirExit s.1 (v.1 - s.1) ∉ simplexFace n i ∨
      simplexDirExit s.1 (w.1 - s.1) ∉ simplexFace n i := by
  classical
  have hn3 : 3 ≤ n := three_le_of_isOptimal_steinerPoint i hopt hsP hsu
  have hP_ne := regularSimplexTerminals_nonempty (d := n) (by omega)
  obtain ⟨hs_pos, hs_sum⟩ := steiner_pos_and_sum_regularSimplex hn3 hopt hsP
  have hv_sum_all : ∀ z : ↥T.vertices, ∑ j : Fin n, z.1 j = 1 :=
    fun z ↦ (mem_convexHull_regularSimplexTerminals_iff.mp
      (T.vertices_subset_convexHull hP_ne hopt.1 z.2)).2
  let a := simplexDirExit s.1 (s.1 - u.1)
  let b := simplexDirExit s.1 (v.1 - s.1)
  let c := simplexDirExit s.1 (w.1 - s.1)
  have hda_ne : s.1 - u.1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ T.graph.ne_of_adj hsu (Subtype.ext h)
  have hdb_ne : v.1 - s.1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ T.graph.ne_of_adj hsv.symm (Subtype.ext h)
  have hdc_ne : w.1 - s.1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ T.graph.ne_of_adj hsw.symm (Subtype.ext h)
  obtain ⟨hta_pos, ha_conv, j₀, haj₀⟩ := simplexDirExit_mem_boundary hs_pos hs_sum
    (by simp [Finset.sum_sub_distrib, hs_sum, hv_sum_all u]) hda_ne
  obtain ⟨htb_pos, hb_conv, _⟩ := simplexDirExit_mem_boundary hs_pos hs_sum
    (by simp [Finset.sum_sub_distrib, hs_sum, hv_sum_all v]) hdb_ne
  obtain ⟨htc_pos, hc_conv, _⟩ := simplexDirExit_mem_boundary hs_pos hs_sum
    (by simp [Finset.sum_sub_distrib, hs_sum, hv_sum_all w]) hdc_ne
  by_contra! hboth
  obtain ⟨hb_face, hc_face⟩ := hboth
  have hai_pos : 0 < a i := by
    have hnn := (mem_convexHull_regularSimplexTerminals_iff.mp ha_conv).1 i
    have hne0 : a i ≠ 0 := fun h0 ↦ ha (mem_simplexFace_iff.mpr ⟨ha_conv, h0⟩)
    exact lt_of_le_of_ne hnn hne0.symm
  have hunit_pos_smul : ∀ (p : EuclideanSpace ℝ (Fin n)) (d : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      0 < t → d ≠ 0 →
      unitVec p (p + t • d) = ‖d‖⁻¹ • d := by
    intro p d t ht hd
    rw [unitVec_eq_smul_sub, add_sub_cancel_left, dist_eq_norm,
      sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le, mul_inv_rev,
      smul_smul]
    congr 1
    field_simp [ht.ne']
  have hua : unitVec s.1 a = -unitVec s.1 u.1 := by
    change unitVec s.1 (s.1 + simplexDirExitParam s.1 (s.1 - u.1) • (s.1 - u.1)) = _
    rw [hunit_pos_smul _ _ _ hta_pos hda_ne, unitVec_eq_smul_sub,
      dist_eq_norm, ← neg_sub u.1 s.1, smul_neg]
  have hub : unitVec s.1 b = unitVec s.1 v.1 := by
    change unitVec s.1 (s.1 + simplexDirExitParam s.1 (v.1 - s.1) • (v.1 - s.1)) = _
    rw [hunit_pos_smul _ _ _ htb_pos hdb_ne, unitVec_eq_smul_sub,
      dist_eq_norm, norm_sub_rev]
  have huc : unitVec s.1 c = unitVec s.1 w.1 := by
    change unitVec s.1 (s.1 + simplexDirExitParam s.1 (w.1 - s.1) • (w.1 - s.1)) = _
    rw [hunit_pos_smul _ _ _ htc_pos hdc_ne, unitVec_eq_smul_sub,
      dist_eq_norm, norm_sub_rev]
  have hN_s : T.graph.neighborFinset s = {u, v, w} := by
    have hsub : ({u, v, w} : Finset ↥T.vertices) ⊆ T.graph.neighborFinset s := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (T.graph.mem_neighborFinset _ _).mpr hsu
      · exact (T.graph.mem_neighborFinset _ _).mpr hsv
      · exact (T.graph.mem_neighborFinset _ _).mpr hsw
    have hc3 : ({u, v, w} : Finset ↥T.vertices).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
    have hd3 : (T.graph.neighborFinset s).card = 3 := by
      rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
      exact T.vertexDegree_eq_three_of_notMem hP_ne hopt hsP
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hsum0 :=
    (T.sum_unitVec_and_angle_of_isCandidateOptimal (hopt.isCandidateOptimal hP_ne) hsP).1
  rw [hN_s, Finset.sum_insert (by simp [huv, huw]), Finset.sum_pair hvw] at hsum0
  have hua_eq : unitVec s.1 a = unitVec s.1 b + unitVec s.1 c := by
    rw [hua, hub, huc, eq_neg_of_add_eq_zero_left hsum0, neg_neg]
  have hda_pos : 0 < dist s.1 a := by
    rw [dist_eq_norm]
    exact norm_pos_iff.mpr fun h ↦ by
      have : simplexDirExitParam s.1 (s.1 - u.1) • (s.1 - u.1) = 0 := by
        dsimp [a, simplexDirExit] at h; exact neg_eq_zero.mp (by abel_nf at h ⊢; exact h)
      exact hda_ne ((smul_eq_zero.mp this).resolve_left hta_pos.ne')
  have hdb_pos : 0 < dist s.1 b := by
    rw [dist_eq_norm]
    exact norm_pos_iff.mpr fun h ↦ by
      have : simplexDirExitParam s.1 (v.1 - s.1) • (v.1 - s.1) = 0 := by
        dsimp [b, simplexDirExit] at h; exact neg_eq_zero.mp (by abel_nf at h ⊢; exact h)
      exact hdb_ne ((smul_eq_zero.mp this).resolve_left htb_pos.ne')
  have hdc_pos : 0 < dist s.1 c := by
    rw [dist_eq_norm]
    exact norm_pos_iff.mpr fun h ↦ by
      have : simplexDirExitParam s.1 (w.1 - s.1) • (w.1 - s.1) = 0 := by
        dsimp [c, simplexDirExit] at h; exact neg_eq_zero.mp (by abel_nf at h ⊢; exact h)
      exact hdc_ne ((smul_eq_zero.mp this).resolve_left htc_pos.ne')
  let wa : ℝ := (dist s.1 a)⁻¹
  let wb : ℝ := (dist s.1 b)⁻¹
  let wc : ℝ := (dist s.1 c)⁻¹
  have hwa : 0 < wa := inv_pos.mpr hda_pos
  have hwb : 0 < wb := inv_pos.mpr hdb_pos
  have hwc : 0 < wc := inv_pos.mpr hdc_pos
  let D : ℝ := wb + wc
  have hD : 0 < D := add_pos hwb hwc
  let μ : ℝ := wa / D
  have hμ_pos : 0 < μ := div_pos hwa hD
  let x : EuclideanSpace ℝ (Fin n) := (wb / D) • b + (wc / D) • c
  have hx_eq : x = (1 - μ) • s.1 + μ • a := by
    have hvec : wa • (a - s.1) = wb • (b - s.1) + wc • (c - s.1) := by
      simpa [unitVec_eq_smul_sub, wa, wb, wc] using hua_eq
    have hdiv := congrArg ((D⁻¹ : ℝ) • ·) hvec
    have hsum1 : wb / D + wc / D = 1 := by dsimp [D]; field_simp [hD.ne']
    have hx_sub : x - s.1 = D⁻¹ • (wb • (b - s.1) + wc • (c - s.1)) := by
      calc x - s.1 = ((wb / D) • b + (wc / D) • c) - (wb / D + wc / D) • s.1 := by
            rw [hsum1, one_smul]
        _ = D⁻¹ • (wb • (b - s.1) + wc • (c - s.1)) := by
            simp only [div_eq_inv_mul, mul_smul]; module
    calc x = s.1 + (x - s.1) := by abel
      _ = s.1 + D⁻¹ • (wa • (a - s.1)) := by rw [hx_sub, ← hdiv]
      _ = (1 - μ) • s.1 + μ • a := by
          dsimp [μ]; simp only [div_eq_mul_inv, mul_comm wa D⁻¹, mul_smul]; module
  -- At coordinate j₀ (a j₀ = 0), x j₀ ≥ 0 forces 1 - μ ≥ 0!
  have h1_sub_μ_nn : 0 ≤ 1 - μ := by
    have hbj₀ : 0 ≤ b j₀ := (mem_convexHull_regularSimplexTerminals_iff.mp hb_conv).1 j₀
    have hcj₀ : 0 ≤ c j₀ := (mem_convexHull_regularSimplexTerminals_iff.mp hc_conv).1 j₀
    have hxj₀_nn : 0 ≤ x j₀ := by
      simp only [x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      positivity
    have hxj₀_eq : x j₀ = (1 - μ) * s.1 j₀ := by
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z j₀) hx_eq
      have haj₀' : a j₀ = 0 := haj₀
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, haj₀', mul_zero, add_zero] at h1
      exact h1
    rw [hxj₀_eq] at hxj₀_nn
    exact nonneg_of_mul_nonneg_left hxj₀_nn (hs_pos j₀)
  -- At coordinate i, b i = c i = 0 gives x i = 0, contradicting x i ≥ μ * a i > 0!
  have hbi0 : b i = 0 := (mem_simplexFace_iff.mp hb_face).2
  have hci0 : c i = 0 := (mem_simplexFace_iff.mp hc_face).2
  have hxi0 : x i = 0 := by simp [x, hbi0, hci0]
  have hxi_pos : 0 < x i := by
    have := congrArg (· i) hx_eq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    rw [this]
    have h1 : 0 ≤ (1 - μ) * s.1 i := mul_nonneg h1_sub_μ_nn (hs_pos i).le
    have h2 : 0 < μ * a i := mul_pos hμ_pos hai_pos
    linarith
  linarith

/-- **Corollary 5.5 (`arxiv.tex:487-489`)**:
in an optimal Steiner tree `T` of the regular `n`-simplex, if a Steiner point `s` is adjacent to
terminal `simplexVertex n i`, then for every other neighbor `w ≠ e_i` of `s`, the ray from `s`
through `w` intersects the boundary of the simplex in `simplexFace n i`. -/
theorem cor_5_7_other_rays_mem_simplexFace {n : ℕ} (i : Fin n)
    {T : SteinerTree (regularSimplexTerminals n)} (hopt : T.IsOptimal)
    {s w : ↥T.vertices} (hsP : s.1 ∉ regularSimplexTerminals n)
    (hsi : T.graph.Adj s ⟨simplexVertex n i,
      T.subset_vertices (simplexVertex_mem_regularSimplexTerminals n i)⟩)
    (hsw : T.graph.Adj s w)
    (hwi : w ≠ ⟨simplexVertex n i,
      T.subset_vertices (simplexVertex_mem_regularSimplexTerminals n i)⟩) :
    simplexDirExit s.1 (w.1 - s.1) ∈ simplexFace n i := by
  classical
  let ei : ↥T.vertices :=
    ⟨simplexVertex n i, T.subset_vertices (simplexVertex_mem_regularSimplexTerminals n i)⟩
  change T.graph.Adj s ei at hsi
  change w ≠ ei at hwi
  have hn3 : 3 ≤ n := three_le_of_isOptimal_steinerPoint i hopt hsP hsw
  by_contra hnot_face
  let Bad : Finset (↥T.vertices × ↥T.vertices) :=
    Finset.univ.filter fun uv ↦
      T.graph.Adj uv.1 uv.2 ∧
      uv.1.1 ∉ regularSimplexTerminals n ∧
      T.graph.dist ei uv.1 < T.graph.dist ei uv.2 ∧
      simplexDirExit uv.1.1 (uv.2.1 - uv.1.1) ∉ simplexFace n i
  have hsw_bad : (s, w) ∈ Bad := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsw, hsP, ?_, hnot_face⟩
    have hds1 : T.graph.dist ei s = 1 := (_root_.SimpleGraph.dist_eq_one_iff_adj).mpr hsi.symm
    have hdw_ne0 : T.graph.dist ei w ≠ 0 := fun h0 ↦
      hwi ((T.isTree.connected.dist_eq_zero_iff).mp h0).symm
    have hdw_ne1 : T.graph.dist ei w ≠ 1 := fun h1 ↦ by
      have hadj_ew := (_root_.SimpleGraph.dist_eq_one_iff_adj).mp h1
      have hleaf := (cor_5_5_terminals_are_leaves (by omega) T hopt).1 ei
        (simplexVertex_mem_regularSimplexTerminals n i)
      have hcard1 : (T.graph.neighborFinset ei).card = 1 := by
        rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
        exact hleaf
      have hws : w = s := Finset.card_le_one_iff.mp hcard1.le
        ((T.graph.mem_neighborFinset _ _).mpr hadj_ew)
          ((T.graph.mem_neighborFinset _ _).mpr hsi.symm)
      exact T.graph.ne_of_adj hsw hws.symm
    dsimp only
    omega
  obtain ⟨⟨u, v⟩, huv_bad, huv_max⟩ :=
    Bad.exists_max_image (fun uv ↦ T.graph.dist ei uv.1) ⟨(s, w), hsw_bad⟩
  obtain ⟨_, huv_adj, huP, hdist_uv, hexit_not⟩ := Finset.mem_filter.mp huv_bad
  dsimp only at huv_adj huP hdist_uv hexit_not
  obtain ⟨hu_pos, hu_sum⟩ := steiner_pos_and_sum_regularSimplex hn3 hopt huP
  by_cases hvP : v.1 ∈ regularSimplexTerminals n
  · -- If v ∈ P, then v ≠ ei (dist ei v > dist ei u), so simplexDirExit u (v - u) = v ∈ F_i!
    obtain ⟨k, hk⟩ := mem_regularSimplexTerminals_iff.mp hvP
    have hki : k ≠ i := fun h ↦ by
      subst h
      have hvei : v = ei := Subtype.ext hk.symm
      rw [hvei, T.graph.dist_self] at hdist_uv
      omega
    have hexit_eq : simplexDirExit u.1 (v.1 - u.1) = simplexVertex n k := by
      rw [← hk]
      exact simplexDirExit_simplexVertex (by omega) hu_pos hu_sum k
    refine hexit_not (hexit_eq ▸ mem_simplexFace_iff.mpr ⟨?_, ?_⟩)
    · exact subset_convexHull ℝ _ (simplexVertex_mem_regularSimplexTerminals n k)
    · simp [simplexVertex_apply, hki.symm]
  · -- v is a Steiner point: its other two neighbors w₁, w₂ move strictly farther from ei!
    obtain ⟨hv_pos, hv_sum⟩ := steiner_pos_and_sum_regularSimplex hn3 hopt hvP
    have hP_ne := regularSimplexTerminals_nonempty (d := n) (by omega)
    have hdeg_v : (T.graph.neighborFinset v).card = 3 := by
      rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
      exact T.vertexDegree_eq_three_of_notMem hP_ne hopt hvP
    have her_v : ((T.graph.neighborFinset v).erase u).card = 2 := by
      have := Finset.card_erase_add_one ((T.graph.mem_neighborFinset _ _).mpr huv_adj.symm)
      omega
    obtain ⟨w₁, w₂, hw12, her_eq⟩ := Finset.card_eq_two.mp her_v
    have hw₁_er : w₁ ∈ (T.graph.neighborFinset v).erase u :=
      her_eq ▸ Finset.mem_insert_self w₁ {w₂}
    have hw₂_er : w₂ ∈ (T.graph.neighborFinset v).erase u :=
      her_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)
    have hvw₁ : T.graph.Adj v w₁ :=
      (T.graph.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hw₁_er).2
    have hvw₂ : T.graph.Adj v w₂ :=
      (T.graph.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hw₂_er).2
    have huw₁ : u ≠ w₁ := (Finset.mem_erase.mp hw₁_er).1.symm
    have huw₂ : u ≠ w₂ := (Finset.mem_erase.mp hw₂_er).1.symm
    -- Show dist ei v < dist ei w_m for w_m ∈ {w₁, w₂}
    have hchild_dist : ∀ z : ↥T.vertices, T.graph.Adj v z → z ≠ u →
        T.graph.dist ei v < T.graph.dist ei z := by
      intro z hvz hzu
      have hbr_uv := T.isTree.isBridge_of_adj huv_adj
      have hei_u : ei ∈ T.graph.bridgeReachSet u v := by
        by_contra hnot
        have hei_v : ei ∈ T.graph.bridgeReachSet v u :=
          (T.isTree.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_uv ei).mpr hnot
        have hd := (T.isTree.isBridge_of_adj huv_adj.symm).dist_eq_add_one_add_of_adj
          huv_adj.symm hei_v (T.graph.self_mem_bridgeReachSet u v)
        rw [T.graph.dist_self, add_zero] at hd
        omega
      have hdisj := T.isTree.pairwise_disjoint_bridgeReachSet_neighborSet v
        (i := ⟨u, huv_adj.symm⟩) (j := ⟨z, hvz⟩) (fun h ↦ hzu (congrArg Subtype.val h).symm)
      have hei_not_z : ei ∉ T.graph.bridgeReachSet z v := Set.disjoint_left.mp hdisj hei_u
      have hbr_vz := T.isTree.isBridge_of_adj hvz
      have hei_vz : ei ∈ T.graph.bridgeReachSet v z := by
        by_contra hnot
        exact hei_not_z
          ((T.isTree.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_vz ei).mpr hnot)
      have hd := hbr_vz.dist_eq_add_one_add_of_adj hvz hei_vz
        (T.graph.self_mem_bridgeReachSet z v)
      rw [T.graph.dist_self, add_zero] at hd
      omega
    have hexit_step : simplexDirExit v.1 (v.1 - u.1) ∉ simplexFace n i := by
      rwa [simplexDirExit_step_eq hu_pos hv_pos hu_sum hv_sum
        (fun h ↦ T.graph.ne_of_adj huv_adj (Subtype.ext h))]
    rcases lem_5_6_ray_exits_not_both_in_face hopt hvP huv_adj.symm hvw₁ hvw₂ huw₁ huw₂ hw12 i
        hexit_step with hw₁_not | hw₂_not
    · have hbad₁ : (v, w₁) ∈ Bad := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hvw₁, hvP, hchild_dist w₁ hvw₁ huw₁.symm, hw₁_not⟩
      have hle := huv_max (v, w₁) hbad₁
      dsimp only at hle; omega
    · have hbad₂ : (v, w₂) ∈ Bad := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hvw₂, hvP, hchild_dist w₂ hvw₂ huw₂.symm, hw₂_not⟩
      have hle := huv_max (v, w₂) hbad₂
      dsimp only at hle; omega

private lemma law_of_cosines_inv_sqrt_three_bound {x y z nb_sq : ℝ}
    (hx_pos : 0 < x) (hy_pos : 0 < y) (hz_pos : 0 < z) (hnb_pos : 0 < nb_sq)
    (heb : 1 + nb_sq = x ^ 2 + x * z + z ^ 2)
    (hab_eb : y ^ 2 + y * z + z ^ 2 ≤ x ^ 2 + x * z + z ^ 2)
    (hab_ea : y ^ 2 + y * z + z ^ 2 ≤ x ^ 2 + x * y + y ^ 2) :
    1 / Real.sqrt 3 < x := by
  have hy_le_x : y ≤ x := by
    have h1 : 0 ≤ (x - y) * (x + y + z) := by linarith
    have hsum_pos : 0 < x + y + z := by positivity
    nlinarith
  have hz_le_x : z ≤ x := by
    have h1 : 0 ≤ (x - z) * (x + y + z) := by linarith
    have hsum_pos : 0 < x + y + z := by positivity
    nlinarith
  have h1_lt_3x2 : 1 < 3 * x ^ 2 := by
    calc (1 : ℝ) < 1 + nb_sq := by linarith
      _ = x ^ 2 + x * z + z ^ 2 := heb
      _ ≤ 3 * x ^ 2 := by nlinarith [hx_pos, hz_pos, hz_le_x]
  have hsq_lt : (1 / Real.sqrt 3) ^ 2 < x ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  by_contra! hle
  have := pow_le_pow_left₀ hx_pos.le hle 2
  linarith

/-- **Theorem 5.6 (`arxiv.tex:500-502`)**:
for any `n : ℕ` and any optimal Steiner tree `T` of the regular `n`-simplex, if `p` is a terminal
and `s` is an adjacent Steiner point in `T`, then `1 / √3 < dist (s : _) (p : _)`. -/
theorem thm_5_8_terminal_steiner_dist_gt_inv_sqrt_three {n : ℕ}
    (T : SteinerTree (regularSimplexTerminals n)) (hopt : T.IsOptimal)
    {p s : ↥T.vertices} (hp : p.1 ∈ regularSimplexTerminals n)
    (hsP : s.1 ∉ regularSimplexTerminals n) (hadj : T.graph.Adj p s) :
    1 / Real.sqrt 3 < dist s.1 p.1 := by
  classical
  obtain ⟨i, hi⟩ := mem_regularSimplexTerminals_iff.mp hp
  have hp_eq : p = ⟨simplexVertex n i,
      T.subset_vertices (simplexVertex_mem_regularSimplexTerminals n i)⟩ := Subtype.ext hi.symm
  subst hp_eq
  have hn3 : 3 ≤ n := three_le_of_isOptimal_steinerPoint i hopt hsP hadj.symm
  have hP_ne := regularSimplexTerminals_nonempty (d := n) (by omega)
  let ei : ↥T.vertices :=
    ⟨simplexVertex n i, T.subset_vertices (simplexVertex_mem_regularSimplexTerminals n i)⟩
  change T.graph.Adj ei s at hadj
  have hdeg_s : (T.graph.neighborFinset s).card = 3 := by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
    exact T.vertexDegree_eq_three_of_notMem hP_ne hopt hsP
  have her_s : ((T.graph.neighborFinset s).erase ei).card = 2 := by
    have := Finset.card_erase_add_one ((T.graph.mem_neighborFinset _ _).mpr hadj.symm)
    omega
  obtain ⟨w₁, w₂, hw12, her_eq⟩ := Finset.card_eq_two.mp her_s
  have hw₁_er : w₁ ∈ (T.graph.neighborFinset s).erase ei :=
    her_eq ▸ Finset.mem_insert_self w₁ {w₂}
  have hw₂_er : w₂ ∈ (T.graph.neighborFinset s).erase ei :=
    her_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)
  have hsw₁ : T.graph.Adj s w₁ := (T.graph.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hw₁_er).2
  have hsw₂ : T.graph.Adj s w₂ := (T.graph.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hw₂_er).2
  have hw₁_ne : w₁ ≠ ei := (Finset.mem_erase.mp hw₁_er).1
  have hw₂_ne : w₂ ≠ ei := (Finset.mem_erase.mp hw₂_er).1
  let a := simplexDirExit s.1 (w₁.1 - s.1)
  let b := simplexDirExit s.1 (w₂.1 - s.1)
  have ha_face : a ∈ simplexFace n i :=
    cor_5_7_other_rays_mem_simplexFace i hopt hsP hadj.symm hsw₁ hw₁_ne
  have hb_face : b ∈ simplexFace n i :=
    cor_5_7_other_rays_mem_simplexFace i hopt hsP hadj.symm hsw₂ hw₂_ne
  obtain ⟨hs_pos, hs_sum⟩ := steiner_pos_and_sum_regularSimplex hn3 hopt hsP
  have hv_sum_all : ∀ z : ↥T.vertices, ∑ j : Fin n, z.1 j = 1 :=
    fun z ↦ (mem_convexHull_regularSimplexTerminals_iff.mp
      (T.vertices_subset_convexHull hP_ne hopt.1 z.2)).2
  have hdw₁_ne : w₁.1 - s.1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ T.graph.ne_of_adj hsw₁.symm (Subtype.ext h)
  have hdw₂_ne : w₂.1 - s.1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ T.graph.ne_of_adj hsw₂.symm (Subtype.ext h)
  have hta_pos := (simplexDirExit_mem_boundary hs_pos hs_sum
    (by simp [Finset.sum_sub_distrib, hs_sum, hv_sum_all w₁]) hdw₁_ne).1
  have htb_pos := (simplexDirExit_mem_boundary hs_pos hs_sum
    (by simp [Finset.sum_sub_distrib, hs_sum, hv_sum_all w₂]) hdw₂_ne).1
  let u₀ := unitVec s.1 ei.1
  let u₁ := unitVec s.1 w₁.1
  let u₂ := unitVec s.1 w₂.1
  have hcand := hopt.isCandidateOptimal hP_ne
  have hse_ne : s.1 ≠ ei.1 := fun h ↦ T.graph.ne_of_adj hadj.symm (Subtype.ext h)
  have hsw₁_ne : s.1 ≠ w₁.1 := fun h ↦ T.graph.ne_of_adj hsw₁ (Subtype.ext h)
  have hsw₂_ne : s.1 ≠ w₂.1 := fun h ↦ T.graph.ne_of_adj hsw₂ (Subtype.ext h)
  have hip01 : ⟪u₀, u₁⟫ = -(1 / 2) := by
    rw [inner_unitVec_eq_cos_angle hse_ne hsw₁_ne,
      T.angle_eq_two_pi_div_three_of_isCandidateOptimal hcand hsP hadj.symm hsw₁ hw₁_ne.symm,
      show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hip02 : ⟪u₀, u₂⟫ = -(1 / 2) := by
    rw [inner_unitVec_eq_cos_angle hse_ne hsw₂_ne,
      T.angle_eq_two_pi_div_three_of_isCandidateOptimal hcand hsP hadj.symm hsw₂ hw₂_ne.symm,
      show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hip12 : ⟪u₁, u₂⟫ = -(1 / 2) := by
    rw [inner_unitVec_eq_cos_angle hsw₁_ne hsw₂_ne,
      T.angle_eq_two_pi_div_three_of_isCandidateOptimal hcand hsP hsw₁ hsw₂ hw12,
      show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  let x : ℝ := dist s.1 ei.1
  let y : ℝ := simplexDirExitParam s.1 (w₁.1 - s.1) * dist s.1 w₁.1
  let z : ℝ := simplexDirExitParam s.1 (w₂.1 - s.1) * dist s.1 w₂.1
  have hx_pos : 0 < x := dist_pos.mpr hse_ne
  have hy_pos : 0 < y := mul_pos hta_pos (dist_pos.mpr hsw₁_ne)
  have hz_pos : 0 < z := mul_pos htb_pos (dist_pos.mpr hsw₂_ne)
  have hei_vec : ei.1 - s.1 = x • u₀ := by
    simp only [x, u₀, unitVec_eq_smul_sub, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
  have ha_vec : a - s.1 = y • u₁ := by
    dsimp [a, simplexDirExit, y, u₁]
    rw [add_sub_cancel_left, unitVec_eq_smul_sub, smul_smul]
    have hd1 : dist s.1 w₁.1 ≠ 0 := (dist_pos.mpr hsw₁_ne).ne'
    congr 1; field_simp [hd1]
  have hb_vec : b - s.1 = z • u₂ := by
    dsimp [b, simplexDirExit, z, u₂]
    rw [add_sub_cancel_left, unitVec_eq_smul_sub, smul_smul]
    have hd2 : dist s.1 w₂.1 ≠ 0 := (dist_pos.mpr hsw₂_ne).ne'
    congr 1; field_simp [hd2]
  have hu₀_n : ‖u₀‖ = 1 := norm_unitVec hse_ne
  have hu₁_n : ‖u₁‖ = 1 := norm_unitVec hsw₁_ne
  have hu₂_n : ‖u₂‖ = 1 := norm_unitVec hsw₂_ne
  have hlaw_eb : ‖ei.1 - b‖ ^ 2 = x ^ 2 + x * z + z ^ 2 := by
    have : ei.1 - b = (ei.1 - s.1) - (b - s.1) := by abel
    rw [this, hei_vec, hb_vec, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg hx_pos.le, Real.norm_of_nonneg hz_pos.le, hu₀_n, hu₂_n,
      real_inner_smul_left, real_inner_smul_right, hip02]
    ring
  have hlaw_ea : ‖ei.1 - a‖ ^ 2 = x ^ 2 + x * y + y ^ 2 := by
    have : ei.1 - a = (ei.1 - s.1) - (a - s.1) := by abel
    rw [this, hei_vec, ha_vec, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg hx_pos.le, Real.norm_of_nonneg hy_pos.le, hu₀_n, hu₁_n,
      real_inner_smul_left, real_inner_smul_right, hip01]
    ring
  have hlaw_ab : ‖a - b‖ ^ 2 = y ^ 2 + y * z + z ^ 2 := by
    have : a - b = (a - s.1) - (b - s.1) := by abel
    rw [this, ha_vec, hb_vec, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg hy_pos.le, Real.norm_of_nonneg hz_pos.le, hu₁_n, hu₂_n,
      real_inner_smul_left, real_inner_smul_right, hip12]
    ring
  have hface_norm_le1 : ∀ q ∈ simplexFace n i, ‖q‖ ^ 2 ≤ 1 ∧ 0 < ‖q‖ ^ 2 ∧
      ‖ei.1 - q‖ ^ 2 = 1 + ‖q‖ ^ 2 := by
    intro q hq
    obtain ⟨hqi0, hq_nn, hq_sum⟩ := hq
    have hq_le1 : ∀ j : Fin n, q j ≤ 1 := fun j ↦
      (Finset.single_le_sum (fun k _ ↦ hq_nn k) (Finset.mem_univ j)).trans hq_sum.le
    have hnorm_sq : ‖q‖ ^ 2 = ∑ j : Fin n, (q j) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Finset.sum_congr rfl fun _ _ ↦ Real.norm_eq_abs _ ▸ sq_abs _
    have hle1 : ‖q‖ ^ 2 ≤ 1 := by
      rw [hnorm_sq, ← hq_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      nlinarith [hq_nn j, hq_le1 j]
    have hpos_q : 0 < ‖q‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ by rw [h0] at hq_sum; simp at hq_sum)
    have hip_eq0 : ⟪ei.1, q⟫ = 0 := by
      change ⟪simplexVertex n i, q⟫ = 0
      rw [simplexVertex_eq_single, EuclideanSpace.inner_single_left, hqi0]
      simp
    have hdiff_eq : ‖ei.1 - q‖ ^ 2 = 1 + ‖q‖ ^ 2 := by
      rw [norm_sub_sq_real, hip_eq0]
      have : ‖ei.1‖ = 1 := norm_simplexVertex n i
      rw [this]; ring
    exact ⟨hle1, hpos_q, hdiff_eq⟩
  obtain ⟨ha_le1, _, hea_eq⟩ := hface_norm_le1 a ha_face
  obtain ⟨hb_le1, hb_pos, heb_eq⟩ := hface_norm_le1 b hb_face
  have hab_nn : 0 ≤ ⟪a, b⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    simp only [star_trivial]
    exact mul_nonneg (hb_face.2.1 j) (ha_face.2.1 j)
  have hab_le_eb : y ^ 2 + y * z + z ^ 2 ≤ x ^ 2 + x * z + z ^ 2 := by
    rw [← hlaw_ab, ← hlaw_eb, norm_sub_sq_real, heb_eq]
    linarith [ha_le1, hab_nn]
  have hab_le_ea : y ^ 2 + y * z + z ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := by
    rw [← hlaw_ab, ← hlaw_ea, norm_sub_sq_real, hea_eq]
    linarith [hb_le1, hab_nn]
  exact law_of_cosines_inv_sqrt_three_bound hx_pos hy_pos hz_pos hb_pos
    (heb_eq.symm.trans hlaw_eb) hab_le_eb hab_le_ea

/-- **Remark 5.7 (`arxiv.tex:557-559, 605-607`)**:
if two distinct terminals `p₁, p₂ ∈ regularSimplexTerminals n` share an adjacent Steiner point `s`
in a candidate-optimal, relatively minimal (and in particular any optimal) Steiner tree `T` with
degree-`1` terminals, then `dist (p₁ : _) (s : _) = √(2 / 3)` and
`dist (p₂ : _) (s : _) = √(2 / 3)`. -/
theorem rem_5_9_shared_steiner_terminal_dist {n : ℕ}
    {T : SteinerTree (regularSimplexTerminals n)}
    (hcand : T.IsCandidateOptimal) (hrel : IsRelativelyMinimal T)
    {p₁ p₂ s : ↥T.vertices}
    (hp₁ : p₁.1 ∈ regularSimplexTerminals n)
    (hp₂ : p₂.1 ∈ regularSimplexTerminals n)
    (hp₁₂ : p₁ ≠ p₂)
    (hdeg₁ : T.vertexDegree p₁ = 1) (hdeg₂ : T.vertexDegree p₂ = 1)
    (hsP : s.1 ∉ regularSimplexTerminals n)
    (hs₁ : T.graph.Adj s p₁) (hs₂ : T.graph.Adj s p₂) :
    dist p₁.1 s.1 = Real.sqrt (2 / 3) ∧
      dist p₂.1 s.1 = Real.sqrt (2 / 3) := by
  classical
  -- Build the height-1 InducedFullBinarySubtree on {s, p₁, p₂}
  let zero_root : (BinaryTree.fullBinary 0).Vertices := (BinaryTree.fullBinary 0).rootVertex
  let fb1L : (BinaryTree.fullBinary 1).Vertices := Sum.inr (Sum.inl zero_root)
  let fb1R : (BinaryTree.fullBinary 1).Vertices := Sum.inr (Sum.inr zero_root)
  let emb_fn : (BinaryTree.fullBinary 1).Vertices → ↥T.vertices
    | .inl () => s
    | .inr (.inl _) => p₁
    | .inr (.inr _) => p₂
  have hemb_inj : Function.Injective emb_fn := by
    intro a b hab
    rcases a with ⟨⟨⟩⟩ | (⟨⟩ | ⟨⟩) <;> rcases b with ⟨⟨⟩⟩ | (⟨⟩ | ⟨⟩)
    all_goals dsimp only [emb_fn] at hab
    all_goals try rfl
    · exact (T.graph.ne_of_adj hs₁ hab).elim
    · exact (T.graph.ne_of_adj hs₂ hab).elim
    · exact (T.graph.ne_of_adj hs₁.symm hab).elim
    · exact (hp₁₂ hab).elim
    · exact (T.graph.ne_of_adj hs₂.symm hab).elim
    · exact (hp₁₂.symm hab).elim
  have hp₁_not_p₂ : ¬ T.graph.Adj p₁ p₂ := by
    intro hadj12
    have hcard1 : (T.graph.neighborFinset p₁).card = 1 := by
      rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
      exact hdeg₁
    have hsp₂ : s = p₂ := Finset.card_le_one_iff.mp hcard1.le
      ((T.graph.mem_neighborFinset _ _).mpr hs₁.symm) ((T.graph.mem_neighborFinset _ _).mpr hadj12)
    exact hsP (by rw [hsp₂]; exact hp₂)
  have hadj_fb1 : ∀ a b : (BinaryTree.fullBinary 1).Vertices,
      (BinaryTree.fullBinary 1).toRootedGraph.Adj a b ↔
        (SimpleGraph.BinaryTree.node (BinaryTree.fullBinary 0)
          (BinaryTree.fullBinary 0)).toRootedGraph.Adj a b := fun _ _ ↦ Iff.rfl
  let T' : InducedFullBinarySubtree T 1 :=
    { one_le_height := le_rfl
      emb :=
        { toFun := emb_fn
          inj' := hemb_inj
          map_rel_iff' := fun {a b} ↦ by
            rw [hadj_fb1]
            change T.graph.Adj (emb_fn a) (emb_fn b) ↔
              (SimpleGraph.BinaryTree.node (BinaryTree.fullBinary 0)
                (BinaryTree.fullBinary 0)).toRootedGraph.Adj a b
            rcases a with ⟨⟨⟩⟩ | (ua | va) <;> rcases b with ⟨⟨⟩⟩ | (ub | vb) <;>
              dsimp only [emb_fn] <;>
              simp only [BinaryTree.toRootedGraph_node_adj_inl_inl,
                BinaryTree.toRootedGraph_node_adj_inl_inr_inl,
                BinaryTree.toRootedGraph_node_adj_inl_inr_inr,
                BinaryTree.toRootedGraph_node_adj_inr_inl_inl,
                BinaryTree.toRootedGraph_node_adj_inr_inr_inl,
                BinaryTree.toRootedGraph_node_adj_inr_inl_inr_inl,
                BinaryTree.toRootedGraph_node_adj_inr_inr_inr_inr,
                BinaryTree.toRootedGraph_node_adj_inr_inl_inr_inr,
                BinaryTree.toRootedGraph_node_adj_inr_inr_inr_inl]
            · exact ⟨fun h ↦ False.elim (T.graph.loopless.irrefl _ h), False.elim⟩
            · exact ⟨fun _ ↦ by rcases ub with ⟨⟩; rfl, fun _ ↦ hs₁⟩
            · exact ⟨fun _ ↦ by rcases vb with ⟨⟩; rfl, fun _ ↦ hs₂⟩
            · exact ⟨fun _ ↦ by rcases ua with ⟨⟩; rfl, fun _ ↦ hs₁.symm⟩
            · exact ⟨fun h ↦ False.elim (T.graph.loopless.irrefl _ h),
                fun h ↦ False.elim ((BinaryTree.toRootedGraph_leaf_adj ua ub).mp h)⟩
            · exact ⟨fun h ↦ False.elim (hp₁_not_p₂ h), False.elim⟩
            · exact ⟨fun _ ↦ by rcases va with ⟨⟩; rfl, fun _ ↦ hs₂.symm⟩
            · exact ⟨fun h ↦ False.elim (hp₁_not_p₂ h.symm), False.elim⟩
            · exact ⟨fun h ↦ False.elim (T.graph.loopless.irrefl _ h),
                fun h ↦ False.elim ((BinaryTree.toRootedGraph_leaf_adj va vb).mp h)⟩ }
      leaf_mem_terminals := fun x hx ↦ by
        rcases x with ⟨⟨⟩⟩ | (_ | _)
        · exact nomatch hx
        · exact hp₁
        · exact hp₂
      internal_notMem_terminals := fun x hx ↦ by
        rcases x with ⟨⟨⟩⟩ | (⟨⟩ | ⟨⟩)
        · exact hsP
        · exact nomatch hx
        · exact nomatch hx
      leaf_degree_one := fun x hx ↦ by
        rcases x with ⟨⟨⟩⟩ | (_ | _)
        · exact nomatch hx
        · exact hdeg₁
        · exact hdeg₂ }
  obtain ⟨i₁, hi₁⟩ := mem_regularSimplexTerminals_iff.mp hp₁
  obtain ⟨i₂, hi₂⟩ := mem_regularSimplexTerminals_iff.mp hp₂
  have hi12 : s.1 i₁ = s.1 i₂ :=
    (lem_5_2_induced_fullBinary_symmetries hrel T').1 s (Or.inr T'.root_eq.symm) i₁ i₂
      (hi₁ ▸ T'.mem_terminals_of_isLeaf (x := fb1L) rfl)
      (hi₂ ▸ T'.mem_terminals_of_isLeaf (x := fb1R) rfl)
  have hdist_eq : dist s.1 p₁.1 = dist s.1 p₂.1 := by
    rw [← hi₁, ← hi₂, dist_comm s.1 (simplexVertex n i₁),
      dist_comm s.1 (simplexVertex n i₂), dist_eq_norm, dist_eq_norm,
      ← Real.sqrt_sq (norm_nonneg (simplexVertex n i₁ - s.1)),
      ← Real.sqrt_sq (norm_nonneg (simplexVertex n i₂ - s.1))]
    congr 1
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_simplexVertex, norm_simplexVertex]
    have hip1 : ⟪simplexVertex n i₁, s.1⟫ = s.1 i₁ := by
      simp [simplexVertex_eq_single, EuclideanSpace.inner_single_left]
    have hip2 : ⟪simplexVertex n i₂, s.1⟫ = s.1 i₂ := by
      simp [simplexVertex_eq_single, EuclideanSpace.inner_single_left]
    rw [hip1, hip2, hi12]
  have hp12_dist : dist p₁.1 p₂.1 = Real.sqrt 2 :=
    dist_eq_sqrt_two_of_mem_regularSimplexTerminals hp₁ hp₂ fun h ↦ hp₁₂ (Subtype.ext h)
  let L : ℝ := dist s.1 p₁.1
  have hL_pos : 0 < L := dist_pos.mpr fun h ↦ T.graph.ne_of_adj hs₁ (Subtype.ext h)
  let u₁ := unitVec s.1 p₁.1
  let u₂ := unitVec s.1 p₂.1
  have hip : ⟪u₁, u₂⟫ = -(1 / 2) := by
    rw [inner_unitVec_eq_cos_angle
        (fun h ↦ T.graph.ne_of_adj hs₁ (Subtype.ext h))
        (fun h ↦ T.graph.ne_of_adj hs₂ (Subtype.ext h)),
      T.angle_eq_two_pi_div_three_of_isCandidateOptimal hcand hsP hs₁ hs₂ hp₁₂,
      show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsub1 : p₁.1 - s.1 = L • u₁ := by
    simp only [L, u₁, unitVec_eq_smul_sub, smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul]
  have hsub2 : p₂.1 - s.1 = L • u₂ := by
    have hd2_pos : 0 < dist s.1 p₂.1 := hdist_eq ▸ hL_pos
    rw [show L = dist s.1 p₂.1 from hdist_eq]
    simp only [u₂, unitVec_eq_smul_sub, smul_smul, mul_inv_cancel₀ hd2_pos.ne', one_smul]
  have h2_eq_3L2 : (2 : ℝ) = 3 * L ^ 2 := by
    calc (2 : ℝ) = (Real.sqrt 2) ^ 2 := (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
      _ = ‖p₁.1 - p₂.1‖ ^ 2 := by rw [← dist_eq_norm, hp12_dist]
      _ = ‖(p₁.1 - s.1) - (p₂.1 - s.1)‖ ^ 2 := by congr 2; abel
      _ = 3 * L ^ 2 := by
          rw [hsub1, hsub2, norm_sub_sq_real, norm_smul, norm_smul,
            Real.norm_of_nonneg hL_pos.le,
            norm_unitVec (fun h ↦ T.graph.ne_of_adj hs₁ (Subtype.ext h)),
            norm_unitVec (fun h ↦ T.graph.ne_of_adj hs₂ (Subtype.ext h)),
            real_inner_smul_left, real_inner_smul_right, hip]
          ring
  have hL_eq : L = Real.sqrt (2 / 3) := by
    rw [← Real.sqrt_sq hL_pos.le]
    congr 1
    linarith
  exact ⟨by rw [dist_comm]; exact hL_eq, by rw [dist_comm, ← hdist_eq]; exact hL_eq⟩

/-- Non-vacuity witness for Sections 4 and 5.1 on `regularSimplexTerminals 4`:
there exists an optimal full Steiner tree on `4` simplex terminals with `2` Steiner points whose
terminal-to-Steiner edges all strictly exceed `1 / √3`, and
`(goodBinaryOfLeaves 1 4).toUnrootedGraph` is a `4`-leaf semi-regular full Steiner topology. -/
theorem nonvacuity_sections_4_and_5_1 :
    IsSemiRegularTree (BinaryTree.goodBinaryOfLeaves 1 4).toUnrootedGraph ∧
      ∃ T : SteinerTree (regularSimplexTerminals 4),
        T.IsOptimal ∧
        T.IsFull ∧
        T.steinerPoints.card = 2 ∧
        ∀ (p s : ↥T.vertices),
          p.1 ∈ regularSimplexTerminals 4 →
          s.1 ∉ regularSimplexTerminals 4 →
          T.graph.Adj p s →
          1 / Real.sqrt 3 < dist s.1 p.1 := by
  have hne_leaf : BinaryTree.goodBinaryOfLeaves 1 4 ≠ BinaryTree.leaf := fun h ↦ by
    have hc := BinaryTree.leafCount_goodBinaryOfLeaves (k := 1) (d := 4) (by decide) (by decide)
    rw [h] at hc
    cases hc
  have hsr : IsSemiRegularTree (BinaryTree.goodBinaryOfLeaves 1 4).toUnrootedGraph :=
    (thm_4_5_unique_semiRegular_fullSteiner (k := 1) (d := 4)
      (by rw [leafFinset_card_toUnrootedGraph hne_leaf,
        BinaryTree.leafCount_goodBinaryOfLeaves (by decide) (by decide)])
      (by decide) (by decide)).mpr ⟨_root_.SimpleGraph.Iso.refl⟩
  obtain ⟨T, hopt⟩ :=
    exists_isOptimal_steinerTree (regularSimplexTerminals_nonempty (d := 4) (by decide))
  have hfull := (cor_5_5_terminals_are_leaves (by decide) T hopt).2
  have hsp2 : T.steinerPoints.card = 2 := by
    rw [hfull.2, card_regularSimplexTerminals]
  exact ⟨hsr, T, hopt, hfull, hsp2, fun p s hp hs hadj ↦
    thm_5_8_terminal_steiner_dist_gt_inv_sqrt_three T hopt hp hs hadj⟩

end Papers.arxiv_2312_01252

