module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Porupsánszki, "On edge-girth-regular
   graphs: lower bounds and new families", arXiv:2305.17014, https://arxiv.org/abs/2305.17014.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17014.LowerBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge Distance Spheres around an Edge in Edge-Girth-Regular Graphs

This module develops edge distance spheres $D_i(u, v)$ around an edge $\{u, v\}$ and establishes
their exact cardinalities $2 (k - 1)^i$ up to the half-girth radius $g / 2 - 1$ for even-girth
edge-girth-regular graphs in Lean under standard Lean axioms.

## Main declarations

- **Edge distance and spheres**:
  `Papers.arxiv_2305_17014.edgeDist`, `Papers.arxiv_2305_17014.edgeDistSphere`,
  `Papers.arxiv_2305_17014.exists_unique_path_to_edge_of_edgeDist_eq`,
  `Papers.arxiv_2305_17014.IsEGR.card_edgeDistSphere_le_half`,
  `Papers.arxiv_2305_17014.IsEGR.card_edgeDistSphere_half`,
  `Papers.arxiv_2305_17014.IsEGR.sum_card_edgeDistSphere_le_half`.

## Source correspondence

Corresponds to `main.tex` (`\label{one}`, lines 45–69), supporting
the even-girth Moore and DFJR bounds (Theorem 1.2 and Theorem 1.3).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset
open SimpleGraph

namespace Papers.arxiv_2305_17014

/-! ### 1. Edge Distance Spheres around an Edge -/

/-- Distance from a vertex `x` to an adjacent pair `(u, v)` (`u` and `v` adjacent in `G`):
$d_G(x, \{u, v\}) = \min(\mathrm{edist}_G(u, x), \mathrm{edist}_G(v, x))$. -/
noncomputable def edgeDist {V : Type*} (G : SimpleGraph V) (u v x : V) : ℕ∞ :=
  min (G.edist u x) (G.edist v x)

lemma edgeDist_def {V : Type*} (G : SimpleGraph V) (u v x : V) :
    edgeDist G u v x = min (G.edist u x) (G.edist v x) :=
  rfl

/-- Edge distance sphere $D_i(u, v) = \{x \in V \mid \min(\mathrm{edist}_G(u, x),
\mathrm{edist}_G(v, x)) = i\}$ around an edge $\{u, v\}$ in a finite simple graph $G$. -/
noncomputable def edgeDistSphere {V : Type*} (G : SimpleGraph V) [Fintype V] (u v : V)
    (i : ℕ) : Finset V :=
  (@Finset.univ V _).filter fun x ↦ @decide (edgeDist G u v x = i) (Classical.propDecidable _)

lemma edgeDistSphere_def {V : Type*} (G : SimpleGraph V) [Fintype V] (u v : V) (i : ℕ) :
    edgeDistSphere G u v i =
      (@Finset.univ V _).filter
        fun x ↦ @decide (edgeDist G u v x = i) (Classical.propDecidable _) :=
  rfl

@[simp, grind =]
lemma mem_edgeDistSphere {V : Type*} {G : SimpleGraph V} [Fintype V] {u v x : V} {i : ℕ} :
    x ∈ edgeDistSphere G u v i ↔ edgeDist G u v x = i := by
  simp [edgeDistSphere_def]

lemma disjoint_edgeDistSphere {V : Type*} (G : SimpleGraph V) [Fintype V] (u v : V) {i j : ℕ}
    (hij : i ≠ j) :
    Disjoint (edgeDistSphere G u v i) (edgeDistSphere G u v j) := by
  rw [Finset.disjoint_left]
  intro x hi hj
  rw [mem_edgeDistSphere] at hi hj
  exact hij (Nat.cast_injective (hi.symm.trans hj))

lemma edgeDist_eq_zero_iff {V : Type*} {G : SimpleGraph V} {u v x : V} :
    edgeDist G u v x = 0 ↔ x = u ∨ x = v := by
  simp only [edgeDist_def, min_eq_iff, edist_eq_zero_iff]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, by simp⟩
    · exact Or.inr ⟨rfl, by simp⟩

@[simp]
lemma card_edgeDistSphere_zero {V : Type*} (G : SimpleGraph V) [Fintype V] {u v : V}
    (huv : G.Adj u v) :
    (edgeDistSphere G u v 0).card = 2 := by
  classical
  have heq : edgeDistSphere G u v 0 = {u, v} := by
    ext x
    simp [mem_edgeDistSphere, edgeDist_eq_zero_iff]
  rw [heq, Finset.card_pair huv.ne]

/-! #### Unique-tree structure up to radius `r - 1` when `g = 2r` -/

section EdgeTreeHelpers

private lemma edist_triangle_edge_symm {V : Type*} {G : SimpleGraph V} {u v x : V}
    (huv : G.Adj u v) :
    G.edist u x ≤ G.edist v x + 1 ∧ G.edist v x ≤ G.edist u x + 1 := by
  have h1 : G.edist u v = 1 := edist_eq_one_iff_adj.mpr huv
  have h2 : G.edist v u = 1 := edist_eq_one_iff_adj.mpr huv.symm
  exact ⟨G.edist_triangle.trans (by rw [h1, add_comm]),
    G.edist_triangle.trans (by rw [h2, add_comm])⟩

lemma exists_unique_path_to_edge_of_edgeDist_eq {V : Type*} {G : SimpleGraph V}
    {u v x : V} {i : ℕ} (huv : G.Adj u v) (hed : edgeDist G u v x = i)
    (hg : (2 * i + 2 : ℕ∞) ≤ G.egirth) :
    (∃! p : G.Walk u x, p.IsPath ∧ p.length = i ∧ G.edist v x = i + 1) ∨
      (∃! q : G.Walk v x, q.IsPath ∧ q.length = i ∧ G.edist u x = i + 1) := by
  have hg_lt : (2 * i : ℕ∞) < G.egirth :=
    lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * i < 2 * i + 2)) hg
  have htri := edist_triangle_edge_symm (x := x) huv
  rcases min_cases (G.edist u x) (G.edist v x) with ⟨hmin, hle⟩ | ⟨hmin, hlt⟩
  · have hux : G.edist u x = i := by rwa [edgeDist_def, hmin] at hed
    have hvx : G.edist v x = ((i + 1 : ℕ) : ℕ∞) := by
      have hvx_le : G.edist v x ≤ ((i + 1 : ℕ) : ℕ∞) := by
        calc G.edist v x ≤ G.edist u x + 1 := htri.2
          _ = (i : ℕ∞) + 1 := by rw [hux]
          _ = ((i + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      refine le_antisymm hvx_le ?_
      by_contra! hvx_lt
      have hvx_le_i : G.edist v x ≤ i := by
        cases hve : G.edist v x with
        | top => rw [hve] at hvx_lt; exact absurd hvx_lt (by simp)
        | coe d =>
          rw [hve] at hvx_lt
          exact_mod_cast (by have := Nat.cast_lt.mp hvx_lt; omega : d ≤ i)
      have hvx_eq : G.edist v x = i := le_antisymm hvx_le_i (hux ▸ hle)
      obtain ⟨p, hp, hpl, _⟩ := exists_unique_path_of_edist_eq hux hg_lt
      obtain ⟨q, hq, hql, _⟩ := exists_unique_path_of_edist_eq hvx_eq hg_lt
      classical
      by_cases huq : u ∈ q.support
      · obtain ⟨q₁, q₂, hq₁_path, _, hq_eq⟩ := hq.mem_support_iff_exists_append.mp huq
        have hq_split : q₁.length + q₂.length = i := by
          have h1 := congrArg Walk.length hq_eq
          rw [Walk.length_append, hql] at h1
          exact h1.symm
        have hq₁_pos : 1 ≤ q₁.length := by
          by_contra! hzero
          have hq₁0 : q₁.length = 0 := by omega
          exact huv.ne (Walk.eq_of_length_eq_zero hq₁0).symm
        by_cases hs : s(u, v) ∈ q₁.edges
        · have hsnd : q₁.snd = u := (hq₁_path.eq_snd_of_mem_edges (Sym2.eq_swap ▸ hs)).symm
          have hq₁_len1 : q₁.length = 1 := by
            cases q₁ with
            | nil => simp at hq₁_pos
            | @cons _ w _ hadj rest =>
              simp only [Walk.snd_cons] at hsnd
              cases rest with
              | nil => simp
              | cons hadj2 rest2 =>
                exfalso
                have hdup := hq₁_path.support_nodup
                simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hdup
                rw [hsnd] at hdup
                exact hdup.2.1 rest2.end_mem_support
          rw [hq₁_len1] at hq_split
          have hed_ux : G.edist u x ≤ (i - 1 : ℕ) := q₂.edist_le.trans (by
            exact_mod_cast (by omega : q₂.length ≤ i - 1))
          rw [hux] at hed_ux
          have := Nat.cast_le.mp hed_ux
          omega
        · have hc : (Walk.cons huv q₁).IsCycle :=
            (Walk.cons_isCycle_iff q₁ huv).mpr ⟨hq₁_path, hs⟩
          have hlt_eg : ((Walk.cons huv q₁).length : ℕ∞) < G.egirth := by
            refine lt_of_lt_of_le ?_ hg
            rw [Walk.length_cons]
            exact_mod_cast (by omega : q₁.length + 1 < 2 * i + 2)
          exact not_le_of_gt hlt_eg hc.egirth_le_length
      · have hcons_path : (Walk.cons huv q).IsPath := hq.cons huq
        have hne : Walk.cons huv q ≠ p := fun heq ↦ by
          have := congrArg Walk.length heq
          rw [Walk.length_cons, hpl, hql] at this
          omega
        obtain ⟨_, _, _, c, hc, hcl⟩ :=
          hcons_path.exists_isCycle_length_le_add_of_ne hp hne
        have hlt_eg : (c.length : ℕ∞) < G.egirth := by
          refine lt_of_lt_of_le ?_ hg
          rw [Walk.length_cons, hpl, hql] at hcl
          exact_mod_cast (by omega : c.length < 2 * i + 2)
        exact not_le_of_gt hlt_eg hc.egirth_le_length
    left
    obtain ⟨p, hp, hpl, huniq⟩ := exists_unique_path_of_edist_eq hux hg_lt
    exact ⟨p, ⟨hp, hpl, hvx⟩, fun q ⟨hq, hql, _⟩ ↦ huniq q hq hql⟩
  · have hvx : G.edist v x = i := by rwa [edgeDist_def, hmin] at hed
    have hux : G.edist u x = ((i + 1 : ℕ) : ℕ∞) := by
      have hux_le : G.edist u x ≤ ((i + 1 : ℕ) : ℕ∞) := by
        calc G.edist u x ≤ G.edist v x + 1 := htri.1
          _ = (i : ℕ∞) + 1 := by rw [hvx]
          _ = ((i + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      refine le_antisymm hux_le ?_
      have h_ge : ((i + 1 : ℕ) : ℕ∞) ≤ G.edist u x := by
        have hlt' : (i : ℕ∞) < G.edist u x := hvx ▸ hlt
        cases hue : G.edist u x with
        | top => exact le_top
        | coe d =>
          rw [hue] at hlt'
          exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hlt')
      exact h_ge
    right
    obtain ⟨q, hq, hql, huniq⟩ := exists_unique_path_of_edist_eq hvx hg_lt
    exact ⟨q, ⟨hq, hql, hux⟩, fun p ⟨hp, hpl, _⟩ ↦ huniq p hp hpl⟩

lemma edgeDist_comm {V : Type*} {G : SimpleGraph V} (u v x : V) :
    edgeDist G u v x = edgeDist G v u x :=
  min_comm _ _

lemma edgeDist_adj_succ_of_path_left {V : Type*} {G : SimpleGraph V}
    {u v x y : V} {m : ℕ} (huv : G.Adj u v) (hg : (2 * (m + 2) + 2 : ℕ∞) ≤ G.egirth)
    {p : G.Walk u x} (hp : p.IsPath) (hpl : p.length = m + 1)
    (hvp : G.edist v x = ((m + 1 : ℕ) + 1 : ℕ∞))
    (hy : G.Adj x y) (hne : y ≠ p.penultimate) :
    edgeDist G u v y = ((m + 2 : ℕ) : ℕ∞) := by
  have hp_not_nil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hy_not_in_p : y ∉ p.support := fun hm ↦ by
    obtain ⟨p₁, p₂, hp₁_p, hp₂_p, hp₁_eq⟩ := hp.mem_support_iff_exists_append.mp hm
    have hp₂_pos : 1 ≤ p₂.length := by
      by_contra! hz
      have hz0 : p₂.length = 0 := by omega
      cases p₂ with
      | nil => exact hy.ne rfl
      | cons _ _ => simp at hz0
    have h_cyc : (Walk.cons hy p₂).IsCycle :=
      (Walk.cons_isCycle_iff p₂ hy).mpr ⟨hp₂_p, fun he ↦ by
        have hsnd := (hp₂_p.eq_snd_of_mem_edges (Sym2.eq_swap ▸ he)).symm
        have hp₂_len1 : p₂.length = 1 := by
          cases p₂ with
          | nil => simp at hp₂_pos
          | @cons _ w _ hadj rest =>
            simp only [Walk.snd_cons] at hsnd
            cases rest with
            | nil => simp
            | cons _ rest2 =>
              exfalso
              have hdup := hp₂_p.support_nodup
              simp only [Walk.support_cons, List.nodup_cons] at hdup
              rw [hsnd] at hdup
              exact hdup.2.1 rest2.end_mem_support
        have hp₁_len : p₁.length = m := by
          have := congrArg Walk.length hp₁_eq
          rw [Walk.length_append, hpl, hp₂_len1] at this
          omega
        have hpen_eq : p.penultimate = y := by
          rw [hp₁_eq, penultimate_append_of_not_nil p₁ (Walk.not_nil_iff_lt_length.mpr (by omega))]
          cases p₂ with
          | nil => simp at hp₂_len1
          | cons _ rest =>
            cases rest with
            | nil => rfl
            | cons _ _ => simp at hp₂_len1
        exact hne hpen_eq.symm⟩
    have hlt_eg : ((Walk.cons hy p₂).length : ℕ∞) < G.egirth := by
      have hp₂_le : p₂.length ≤ m + 1 := by
        have := congrArg Walk.length hp₁_eq; rw [Walk.length_append, hpl] at this; omega
      refine lt_of_lt_of_le ?_ hg
      rw [Walk.length_cons]
      exact_mod_cast (by omega : p₂.length + 1 < 2 * (m + 2) + 2)
    exact not_le_of_gt hlt_eg h_cyc.egirth_le_length
  have hp_cat_path : (p.concat hy).IsPath := hp.concat hy_not_in_p hy
  have hp_cat_len : (p.concat hy).length = m + 2 := by rw [Walk.length_concat, hpl]
  have huy_eq : G.edist u y = ((m + 2 : ℕ) : ℕ∞) := by
    have hlen2 : (2 * (p.concat hy).length : ℕ∞) < G.egirth := by
      rw [hp_cat_len]
      exact lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * (m + 2) < 2 * (m + 2) + 2)) hg
    have := edist_eq_length_of_isPath_of_two_mul_lt_egirth hp_cat_path hlen2
    rwa [hp_cat_len] at this
  have hvy_ge : ((m + 2 : ℕ) : ℕ∞) ≤ G.edist v y := by
    by_contra! hlt
    have hvy_le : G.edist v y ≤ ((m + 1 : ℕ) : ℕ∞) := by
      cases hvye : G.edist v y with
      | top => rw [hvye] at hlt; simp at hlt
      | coe d =>
        rw [hvye] at hlt
        exact_mod_cast (by have := Nat.cast_lt.mp hlt; omega : d ≤ m + 1)
    have hvy_ne_top : G.edist v y ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top) hvy_le
    obtain ⟨qy, hqy, hqy_len⟩ := (reachable_of_edist_ne_top hvy_ne_top).exists_path_of_dist
    have hqy_le : qy.length ≤ m + 1 := by
      have := (reachable_of_edist_ne_top hvy_ne_top).coe_dist_eq_edist
      rw [← hqy_len] at this
      rw [← this] at hvy_le
      exact Nat.cast_le.mp hvy_le
    by_cases huqy : u ∈ qy.support
    · obtain ⟨q₁, q₂, hq₁_p, hq₂_p, hq₁_eq⟩ := hqy.mem_support_iff_exists_append.mp huqy
      have hq₁_pos : 1 ≤ q₁.length := by
        by_contra! hz
        have hz0 : q₁.length = 0 := by omega
        exact huv.ne (Walk.eq_of_length_eq_zero hz0).symm
      by_cases hs : s(u, v) ∈ q₁.edges
      · have hsnd : q₁.snd = u := (hq₁_p.eq_snd_of_mem_edges (Sym2.eq_swap ▸ hs)).symm
        have hq₁_len1 : q₁.length = 1 := by
          cases q₁ with
          | nil => simp at hq₁_pos
          | @cons _ w _ hadj rest =>
            simp only [Walk.snd_cons] at hsnd
            cases rest with
            | nil => simp
            | cons _ rest2 =>
              exfalso
              have hdup := hq₁_p.support_nodup
              simp only [Walk.support_cons, List.nodup_cons] at hdup
              rw [hsnd] at hdup
              exact hdup.2.1 rest2.end_mem_support
        have hq₂_le : q₂.length ≤ m := by
          have := congrArg Walk.length hq₁_eq
          rw [Walk.length_append, hq₁_len1] at this
          omega
        have hne_p : q₂ ≠ p.concat hy := fun heq ↦ by
          have := congrArg Walk.length heq
          rw [hp_cat_len] at this
          omega
        obtain ⟨_, _, _, c, hc, hcl⟩ :=
          hq₂_p.exists_isCycle_length_le_add_of_ne hp_cat_path hne_p
        have hlt_eg : (c.length : ℕ∞) < G.egirth := by
          refine lt_of_lt_of_le ?_ hg
          rw [hp_cat_len] at hcl
          exact_mod_cast (by omega : c.length < 2 * (m + 2) + 2)
        exact not_le_of_gt hlt_eg hc.egirth_le_length
      · have hc : (Walk.cons huv q₁).IsCycle :=
          (Walk.cons_isCycle_iff q₁ huv).mpr ⟨hq₁_p, hs⟩
        have hlt_eg : ((Walk.cons huv q₁).length : ℕ∞) < G.egirth := by
          have hq₁_le : q₁.length ≤ m + 1 := by
            have := congrArg Walk.length hq₁_eq; rw [Walk.length_append] at this; omega
          refine lt_of_lt_of_le ?_ hg
          rw [Walk.length_cons]
          exact_mod_cast (by omega : q₁.length + 1 < 2 * (m + 2) + 2)
        exact not_le_of_gt hlt_eg hc.egirth_le_length
    · have hcons_p : (Walk.cons huv qy).IsPath := hqy.cons huqy
      have hne_w : Walk.cons huv qy ≠ p.concat hy := by
        intro heq
        have h1 := congrArg Walk.length heq
        rw [Walk.length_cons, hp_cat_len] at h1
        have hqy_len1 : qy.length = m + 1 := by omega
        have hpen_eq : (Walk.cons huv qy).penultimate = (p.concat hy).penultimate :=
          congrArg Walk.penultimate heq
        rw [Walk.penultimate_concat] at hpen_eq
        have hqy_not_nil : ¬ qy.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
        have hpen_qy : (Walk.cons huv qy).penultimate = qy.penultimate :=
          Walk.penultimate_cons_of_not_nil huv qy hqy_not_nil
        rw [hpen_qy] at hpen_eq
        have hed_vx : G.edist v x ≤ (m : ℕ∞) := by
          have h1' := qy.dropLast.edist_le
          have hlen_d : qy.dropLast.length = m := by
            change (qy.take (qy.length - 1)).length = m
            rw [Walk.take_length, hqy_len1]; omega
          rw [hlen_d] at h1'
          exact hpen_eq ▸ h1'
        rw [hvp] at hed_vx
        norm_cast at hed_vx
        omega
      obtain ⟨_, _, _, c, hc, hcl⟩ := hcons_p.exists_isCycle_length_le_add_of_ne hp_cat_path hne_w
      have hlt_eg : (c.length : ℕ∞) < G.egirth := by
        refine lt_of_lt_of_le ?_ hg
        rw [Walk.length_cons, hp_cat_len] at hcl
        exact_mod_cast (by omega : c.length < 2 * (m + 2) + 2)
      exact not_le_of_gt hlt_eg hc.egirth_le_length
  rw [edgeDist_def, huy_eq, min_eq_left (huy_eq ▸ hvy_ge)]

private lemma card_edgeDistSphere_eq_of_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : G.IsRegularOfDegree k) {u v : V} (huv : G.Adj u v)
    {i : ℕ} (hg : (2 * i + 2 : ℕ∞) ≤ G.egirth) :
    (edgeDistSphere G u v i).card = 2 * (k - 1) ^ i := by
  induction i with
  | zero => simpa using card_edgeDistSphere_zero G huv
  | succ i ih =>
    classical
    have hg_prev : (2 * i + 2 : ℕ∞) ≤ G.egirth :=
      le_trans (by exact_mod_cast (by omega : 2 * i + 2 ≤ 2 * (i + 1) + 2)) hg
    have ih_card : (edgeDistSphere G u v i).card = 2 * (k - 1) ^ i := ih hg_prev
    have hk_pos : 1 ≤ k := by
      have hdeg := hk u
      rw [← card_neighborFinset_eq_degree] at hdeg
      have hne : (G.neighborFinset u).Nonempty := ⟨v, (mem_neighborFinset G u v).mpr huv⟩
      have := hne.card_pos
      omega
    have h_bi : edgeDistSphere G u v (i + 1) =
        (edgeDistSphere G u v i).biUnion
          (fun x ↦ (G.neighborFinset x).filter fun y ↦ edgeDist G u v y = (i + 1 : ℕ)) := by
      ext y
      simp only [mem_edgeDistSphere, Finset.mem_biUnion, Finset.mem_filter, mem_neighborFinset]
      refine ⟨fun hy ↦ ?_, fun ⟨_, _, _, hy⟩ ↦ hy⟩
      rcases exists_unique_path_to_edge_of_edgeDist_eq huv hy hg with
          ⟨p, ⟨hp, hpl, hvy⟩, _⟩ | ⟨q, ⟨hq, hql, huy⟩, _⟩
      · have hp_not_nil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
        let x := p.penultimate
        have hxy : G.Adj x y := p.adj_penultimate hp_not_nil
        refine ⟨x, ?_, hxy, hy⟩
        have hp'_path : p.dropLast.IsPath := hp.dropLast
        have hp'_len : p.dropLast.length = i := by
          change (p.take (p.length - 1)).length = i
          rw [Walk.take_length, hpl]; omega
        have hlt2 : (2 * p.dropLast.length : ℕ∞) < G.egirth := by
          rw [hp'_len]
          exact lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * i < 2 * (i + 1) + 2)) hg
        have hux : G.edist u x = i := by
          have := edist_eq_length_of_isPath_of_two_mul_lt_egirth hp'_path hlt2
          rwa [hp'_len] at this
        have hvx : (i : ℕ∞) ≤ G.edist v x := by
          have htri_y : G.edist v y ≤ G.edist v x + G.edist x y := G.edist_triangle
          rw [hvy, edist_eq_one_iff_adj.mpr hxy] at htri_y
          cases hvxe : G.edist v x with
          | top => exact le_top
          | coe d =>
            rw [hvxe] at htri_y
            norm_cast at htri_y ⊢
            omega
        rw [edgeDist_def, hux, min_eq_left (hux ▸ hvx)]
      · have hq_not_nil : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
        let x := q.penultimate
        have hxy : G.Adj x y := q.adj_penultimate hq_not_nil
        refine ⟨x, ?_, hxy, hy⟩
        have hq'_path : q.dropLast.IsPath := hq.dropLast
        have hq'_len : q.dropLast.length = i := by
          change (q.take (q.length - 1)).length = i
          rw [Walk.take_length, hql]; omega
        have hlt2 : (2 * q.dropLast.length : ℕ∞) < G.egirth := by
          rw [hq'_len]
          exact lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * i < 2 * (i + 1) + 2)) hg
        have hvx : G.edist v x = i := by
          have := edist_eq_length_of_isPath_of_two_mul_lt_egirth hq'_path hlt2
          rwa [hq'_len] at this
        have hux : (i : ℕ∞) ≤ G.edist u x := by
          have htri_y : G.edist u y ≤ G.edist u x + G.edist x y := G.edist_triangle
          rw [huy, edist_eq_one_iff_adj.mpr hxy] at htri_y
          cases huxe : G.edist u x with
          | top => exact le_top
          | coe d =>
            rw [huxe] at htri_y
            norm_cast at htri_y ⊢
            omega
        rw [edgeDist_def, hvx, min_eq_right (hvx ▸ hux)]
    have h_disj : (edgeDistSphere G u v i : Set V).PairwiseDisjoint
        (fun x ↦ (G.neighborFinset x).filter fun y ↦ edgeDist G u v y = (i + 1 : ℕ)) := by
      intro x₁ hx₁ x₂ hx₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy₁ hy₂
      simp only [Finset.mem_filter, mem_neighborFinset] at hy₁ hy₂
      rw [Finset.mem_coe, mem_edgeDistSphere] at hx₁ hx₂
      rcases exists_unique_path_to_edge_of_edgeDist_eq huv hy₁.2 hg with
          ⟨p, ⟨_, _, hvy⟩, huniq⟩ | ⟨q, ⟨_, _, huy⟩, huniq⟩
      · have hp_u_of : ∀ x (hx : edgeDist G u v x = i) (hxy : G.Adj x y),
            ∃ p' : G.Walk u y, p'.IsPath ∧ p'.length = i + 1 ∧ p'.penultimate = x := by
          intro x hx hxy
          rcases exists_unique_path_to_edge_of_edgeDist_eq huv hx hg_prev with
              ⟨r, ⟨hr, hrl, _⟩, _⟩ | ⟨r, ⟨hr, hrl, _⟩, _⟩
          · by_cases hyr : y ∈ r.support
            · exfalso
              obtain ⟨r₁, _, _, _, hr_eq⟩ := hr.mem_support_iff_exists_append.mp hyr
              have hr₁_le : r₁.length ≤ i := by
                have := congrArg Walk.length hr_eq; rw [Walk.length_append] at this; omega
              have hed_y : G.edist u y ≤ (i : ℕ∞) := r₁.edist_le.trans (by exact_mod_cast hr₁_le)
              have hed_ge : ((i + 1 : ℕ) : ℕ∞) ≤ G.edist u y := by
                have := hy₁.2; rw [edgeDist_def] at this; exact this ▸ min_le_left _ _
              have hle := Nat.cast_le.mp (hed_ge.trans hed_y)
              omega
            · exact ⟨r.concat hxy, hr.concat hyr hxy, by rw [Walk.length_concat, hrl],
                Walk.penultimate_concat r hxy⟩
          · exfalso
            have hvx_i : G.edist v x = i := by
              have hle_vx : G.edist v x ≤ (i : ℕ∞) := r.edist_le.trans (by exact_mod_cast hrl.le)
              have hmin_ge : (i : ℕ∞) ≤ G.edist v x := by
                have := hx; rw [edgeDist_def] at this; exact this ▸ min_le_right _ _
              exact le_antisymm hle_vx hmin_ge
            have hvy_le : G.edist v y ≤ ((i + 1 : ℕ) : ℕ∞) := by
              calc G.edist v y ≤ G.edist v x + G.edist x y := G.edist_triangle
                _ = (i : ℕ∞) + 1 := by rw [hvx_i, edist_eq_one_iff_adj.mpr hxy]
                _ = ((i + 1 : ℕ) : ℕ∞) := by push_cast; rfl
            rw [hvy] at hvy_le
            norm_cast at hvy_le
            omega
        obtain ⟨p₁, hp₁, hpl₁, hpen₁⟩ := hp_u_of x₁ hx₁ hy₁.1
        obtain ⟨p₂, hp₂, hpl₂, hpen₂⟩ := hp_u_of x₂ hx₂ hy₂.1
        have h_eq1 := huniq p₁ ⟨hp₁, hpl₁, hvy⟩
        have h_eq2 := huniq p₂ ⟨hp₂, hpl₂, hvy⟩
        exact hne (hpen₁.symm.trans ((congrArg Walk.penultimate (h_eq1.trans h_eq2.symm)).trans
          hpen₂))
      · have hq_v_of : ∀ x (hx : edgeDist G u v x = i) (hxy : G.Adj x y),
            ∃ q' : G.Walk v y, q'.IsPath ∧ q'.length = i + 1 ∧ q'.penultimate = x := by
          intro x hx hxy
          rcases exists_unique_path_to_edge_of_edgeDist_eq huv hx hg_prev with
              ⟨r, ⟨hr, hrl, _⟩, _⟩ | ⟨r, ⟨hr, hrl, _⟩, _⟩
          · exfalso
            have hux_i : G.edist u x = i := by
              have hle_ux : G.edist u x ≤ (i : ℕ∞) := r.edist_le.trans (by exact_mod_cast hrl.le)
              have hmin_ge : (i : ℕ∞) ≤ G.edist u x := by
                have := hx; rw [edgeDist_def] at this; exact this ▸ min_le_left _ _
              exact le_antisymm hle_ux hmin_ge
            have huy_le : G.edist u y ≤ ((i + 1 : ℕ) : ℕ∞) := by
              calc G.edist u y ≤ G.edist u x + G.edist x y := G.edist_triangle
                _ = (i : ℕ∞) + 1 := by rw [hux_i, edist_eq_one_iff_adj.mpr hxy]
                _ = ((i + 1 : ℕ) : ℕ∞) := by push_cast; rfl
            rw [huy] at huy_le
            norm_cast at huy_le
            omega
          · by_cases hyr : y ∈ r.support
            · exfalso
              obtain ⟨r₁, _, _, _, hr_eq⟩ := hr.mem_support_iff_exists_append.mp hyr
              have hr₁_le : r₁.length ≤ i := by
                have := congrArg Walk.length hr_eq; rw [Walk.length_append] at this; omega
              have hed_y : G.edist v y ≤ (i : ℕ∞) := r₁.edist_le.trans (by exact_mod_cast hr₁_le)
              have hed_ge : ((i + 1 : ℕ) : ℕ∞) ≤ G.edist v y := by
                have := hy₁.2; rw [edgeDist_def] at this; exact this ▸ min_le_right _ _
              have hle := Nat.cast_le.mp (hed_ge.trans hed_y)
              omega
            · exact ⟨r.concat hxy, hr.concat hyr hxy, by rw [Walk.length_concat, hrl],
                Walk.penultimate_concat r hxy⟩
        obtain ⟨q₁, hq₁, hql₁, hpen₁⟩ := hq_v_of x₁ hx₁ hy₁.1
        obtain ⟨q₂, hq₂, hql₂, hpen₂⟩ := hq_v_of x₂ hx₂ hy₂.1
        have h_eq1 := huniq q₁ ⟨hq₁, hql₁, huy⟩
        have h_eq2 := huniq q₂ ⟨hq₂, hql₂, huy⟩
        exact hne (hpen₁.symm.trans ((congrArg Walk.penultimate (h_eq1.trans h_eq2.symm)).trans
          hpen₂))
    have h_fib : ∀ x ∈ edgeDistSphere G u v i,
        ((G.neighborFinset x).filter fun y ↦ edgeDist G u v y = (i + 1 : ℕ)).card = k - 1 := by
      intro x hx
      rw [mem_edgeDistSphere] at hx
      have h_exists_prev : ∃ z₀ ∈ G.neighborFinset x,
          (G.neighborFinset x).filter (fun y ↦ edgeDist G u v y = (i + 1 : ℕ)) =
            (G.neighborFinset x).erase z₀ := by
        cases i with
        | zero =>
          rw [Nat.cast_zero, edgeDist_eq_zero_iff] at hx
          rcases hx with hxu | hxv
          · refine ⟨v, (mem_neighborFinset G x v).mpr (hxu ▸ huv), ?_⟩
            ext y
            rw [Finset.mem_filter, Finset.mem_erase, mem_neighborFinset]
            refine ⟨fun ⟨hy, hed⟩ ↦ ⟨?_, hy⟩, fun ⟨hne, hy⟩ ↦ ⟨hy, ?_⟩⟩
            · intro hyeq; subst hyeq; simp [edgeDist_def] at hed
            · have huy : G.edist u y = 1 := edist_eq_one_iff_adj.mpr (hxu ▸ hy)
              have hvy : (1 : ℕ∞) ≤ G.edist v y := by
                by_contra! hlt
                have hvy0 : G.edist v y = 0 := by
                  cases hvye : G.edist v y with
                  | top => rw [hvye] at hlt; simp at hlt
                  | coe d =>
                    rw [hvye] at hlt
                    have : d = 0 := by have := Nat.cast_lt.mp hlt; omega
                    simp [this]
                exact hne (edist_eq_zero_iff.mp hvy0).symm
              rw [edgeDist_def, ← hxu]
              have hxy : G.edist x y = 1 := edist_eq_one_iff_adj.mpr hy
              rw [hxy, min_eq_left (hxy ▸ hvy)]
              simp
          · refine ⟨u, (mem_neighborFinset G x u).mpr (hxv ▸ huv.symm), ?_⟩
            ext y
            rw [Finset.mem_filter, Finset.mem_erase, mem_neighborFinset]
            refine ⟨fun ⟨hy, hed⟩ ↦ ⟨?_, hy⟩, fun ⟨hne, hy⟩ ↦ ⟨hy, ?_⟩⟩
            · intro hyeq; subst hyeq; simp [edgeDist_def] at hed
            · have huy : (1 : ℕ∞) ≤ G.edist u y := by
                by_contra! hlt
                have huy0 : G.edist u y = 0 := by
                  cases huye : G.edist u y with
                  | top => rw [huye] at hlt; simp at hlt
                  | coe d =>
                    rw [huye] at hlt
                    have : d = 0 := by have := Nat.cast_lt.mp hlt; omega
                    simp [this]
                exact hne (edist_eq_zero_iff.mp huy0).symm
              rw [edgeDist_def, ← hxv]
              have hxy : G.edist x y = 1 := edist_eq_one_iff_adj.mpr hy
              rw [hxy, min_eq_right (hxy ▸ huy)]
              simp
        | succ m =>
          rcases exists_unique_path_to_edge_of_edgeDist_eq huv hx hg_prev with
              ⟨p, ⟨hp, hpl, hvp⟩, _⟩ | ⟨q, ⟨hq, hql, huq⟩, _⟩
          · have hp_not_nil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
            let z₀ := p.penultimate
            have hxz₀ : G.Adj x z₀ := (p.adj_penultimate hp_not_nil).symm
            have huz₀ : G.edist u z₀ = (m : ℕ∞) := by
              have hlen_d : p.dropLast.length = m := by
                change (p.take (p.length - 1)).length = m
                rw [Walk.take_length, hpl]; omega
              have hlt2 : (2 * p.dropLast.length : ℕ∞) < G.egirth := by
                rw [hlen_d]
                exact lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * m < 2 * (m + 2) + 2)) hg
              have := edist_eq_length_of_isPath_of_two_mul_lt_egirth hp.dropLast hlt2
              rwa [hlen_d] at this
            refine ⟨z₀, (mem_neighborFinset G x z₀).mpr hxz₀, ?_⟩
            ext y
            simp only [Finset.mem_filter, Finset.mem_erase, mem_neighborFinset]
            refine ⟨fun ⟨hy, hed⟩ ↦ ⟨?_, hy⟩, fun ⟨hne, hy⟩ ↦ ⟨hy, ?_⟩⟩
            · intro rfl
              have hle : edgeDist G u v z₀ ≤ (m : ℕ∞) := by
                rw [edgeDist_def, huz₀]; exact min_le_left _ _
              rw [hed] at hle
              have := Nat.cast_le.mp hle
              omega
            · exact_mod_cast edgeDist_adj_succ_of_path_left huv hg hp hpl hvp hy hne
          · have hq_not_nil : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
            let z₀ := q.penultimate
            have hxz₀ : G.Adj x z₀ := (q.adj_penultimate hq_not_nil).symm
            have hvz₀ : G.edist v z₀ = (m : ℕ∞) := by
              have hlen_d : q.dropLast.length = m := by
                change (q.take (q.length - 1)).length = m
                rw [Walk.take_length, hql]; omega
              have hlt2 : (2 * q.dropLast.length : ℕ∞) < G.egirth := by
                rw [hlen_d]
                exact lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * m < 2 * (m + 2) + 2)) hg
              have := edist_eq_length_of_isPath_of_two_mul_lt_egirth hq.dropLast hlt2
              rwa [hlen_d] at this
            refine ⟨z₀, (mem_neighborFinset G x z₀).mpr hxz₀, ?_⟩
            ext y
            simp only [Finset.mem_filter, Finset.mem_erase, mem_neighborFinset]
            refine ⟨fun ⟨hy, hed⟩ ↦ ⟨?_, hy⟩, fun ⟨hne, hy⟩ ↦ ⟨hy, ?_⟩⟩
            · intro rfl
              have hle : edgeDist G u v z₀ ≤ (m : ℕ∞) := by
                rw [edgeDist_def, hvz₀]; exact min_le_right _ _
              rw [hed] at hle
              have := Nat.cast_le.mp hle
              omega
            · rw [edgeDist_comm u v y]
              exact_mod_cast edgeDist_adj_succ_of_path_left huv.symm hg hq hql huq hy hne
      rcases h_exists_prev with ⟨z₀, hz₀, hfilt⟩
      rw [hfilt, Finset.card_erase_of_mem hz₀, card_neighborFinset_eq_degree, hk x]
    rw [h_bi, Finset.card_biUnion h_disj, Finset.sum_congr rfl h_fib, Finset.sum_const,
      smul_eq_mul, ih_card]
    ring

end EdgeTreeHelpers

/-- For any $\mathrm{egr}(n, k, g, \lambda)$ graph of even girth $g = 2r \ge 4$ and any edge
$\{u, v\}$, the edge distance sphere $D_i(u, v)$ has cardinality $2 (k - 1)^i$ for all
$i \le g / 2 - 1$. -/
theorem IsEGR.card_edgeDistSphere_le_half {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsEGR G n k g lam) (heven : Even g)
    {u v : V} (huv : G.Adj u v) {i : ℕ} (hi : i ≤ g / 2 - 1) :
    (edgeDistSphere G u v i).card = 2 * (k - 1) ^ i := by
  have hg3 := h.three_le_girth
  obtain ⟨r, rfl⟩ := heven
  have hr2 : 2 ≤ r := by omega
  have hi' : i ≤ r - 1 := by omega
  have heg : (2 * i + 2 : ℕ∞) ≤ G.egirth := by
    rw [h.egirth_eq]
    exact_mod_cast (by omega : 2 * i + 2 ≤ r + r)
  exact card_edgeDistSphere_eq_of_le h.2.1 huv heg

/-- In an $\mathrm{egr}(n, k, g, \lambda)$ graph of even girth $g$, the sphere $D_{g/2 - 1}(u, v)$
around any edge $\{u, v\}$ has cardinality $2 (k - 1)^{g/2 - 1}$. -/
theorem IsEGR.card_edgeDistSphere_half {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsEGR G n k g lam) (heven : Even g)
    {u v : V} (huv : G.Adj u v) :
    (edgeDistSphere G u v (g / 2 - 1)).card = 2 * (k - 1) ^ (g / 2 - 1) :=
  h.card_edgeDistSphere_le_half heven huv le_rfl

/-- The sum of the sizes of the edge distance spheres $D_0(u,v), \dots, D_{g/2 - 1}(u,v)$ equals
the Moore bound $n_0(k, g)$ when $g$ is even. -/
theorem IsEGR.sum_card_edgeDistSphere_le_half {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsEGR G n k g lam) (heven : Even g)
    {u v : V} (huv : G.Adj u v) :
    ∑ i ∈ Finset.range (g / 2), (edgeDistSphere G u v i).card = mooreOrderBound k g := by
  have hg3 := h.three_le_girth
  obtain ⟨r, rfl⟩ := heven
  have hr2 : 2 ≤ r := by omega
  have hdiv : (r + r) / 2 = r := by omega
  rw [hdiv]
  have hsum_spheres :
      ∑ i ∈ Finset.range r, (edgeDistSphere G u v i).card =
        ∑ i ∈ Finset.range r, 2 * (k - 1) ^ i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact h.card_edgeDistSphere_le_half ⟨r, rfl⟩ huv (by
      have := Finset.mem_range.mp hi; omega)
  rw [hsum_spheres, ← Finset.mul_sum, mooreOrderBound_of_even ⟨r, rfl⟩, mooreBoundEven_def, hdiv]

end Papers.arxiv_2305_17014
