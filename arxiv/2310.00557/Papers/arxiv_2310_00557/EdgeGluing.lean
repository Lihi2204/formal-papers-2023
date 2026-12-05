module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Guilherme Zeus Dantas e Moura,
   Runtian Zhou, "Outerplanar Tur\'an number of a cycle", arXiv:2310.00557,
   https://arxiv.org/abs/2310.00557v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Noncrossing
public import Papers.arxiv_2310_00557.FanChains

import Papers.arxiv_2310_00557.Defs

/-!
# Boundary-Edge 2-Sum Gluing of Outerplanar Graphs

This module defines `edgeGlue`, which glues a graph `G₁` along its boundary edge `0–1` onto the
boundary edge `0–(n₂ - 1)` of `G₂`, and proves preservation of non-crossing outerplanarity, edge
counts, and `C_k`-freeness for Ervin Győri, Guilherme Zeus Dantas e Moura, and Runtian Zhou,
*"Outerplanar Tur\'an number of a cycle"* (`arXiv:2310.00557v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_00557.edgeLeftEmb`, `Papers.arxiv_2310_00557.edgeRightEmb`
- `Papers.arxiv_2310_00557.edgeGlue`, `Papers.arxiv_2310_00557.edgeGlue_def`
- `Papers.arxiv_2310_00557.edgeGlue_adj_zero_one`
- `Papers.arxiv_2310_00557.edgeGlue_hasNoncrossingEdges`
- `Papers.arxiv_2310_00557.edgeGlue_ncard_edgeSet`
- `Papers.arxiv_2310_00557.edgeGlue_cycleGraph_free`

## Source correspondence

- `outerplanarck.tex`, lines 356–442 (Section 4).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_00557

open Function Set SimpleGraph

/-- Order embedding of the left summand `Fin n₂` into `Fin (n₁ + n₂ - 2)` for `edgeGlue`. -/
def edgeLeftEmb {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) : Fin n₂ ↪o Fin (n₁ + n₂ - 2) :=
  OrderEmbedding.ofStrictMono (fun j ↦ ⟨j.val, by omega⟩) fun _ _ h ↦ h

/-- Pointwise evaluation of `edgeLeftEmb`. -/
@[simp]
theorem edgeLeftEmb_apply {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (j : Fin n₂) :
    edgeLeftEmb hn₁ j = ⟨j.val, by omega⟩ := by rfl

/-- Order embedding of the right summand `Fin n₁` into `Fin (n₁ + n₂ - 2)` sending `0 ↦ 0` and
`i ↦ i + (n₂ - 2)` for `1 ≤ i`. -/
def edgeRightEmb {n₁ n₂ : ℕ} (hn₂ : 3 ≤ n₂) : Fin n₁ ↪o Fin (n₁ + n₂ - 2) :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ if i.val = 0 then ⟨0, by omega⟩ else ⟨i.val + (n₂ - 2), by omega⟩)
    fun a b hab ↦ by
      change a.val < b.val at hab
      change (if a.val = 0 then (⟨0, by omega⟩ : Fin (n₁ + n₂ - 2))
          else ⟨a.val + (n₂ - 2), by omega⟩).val <
        (if b.val = 0 then (⟨0, by omega⟩ : Fin (n₁ + n₂ - 2))
          else ⟨b.val + (n₂ - 2), by omega⟩).val
      split_ifs with ha hb hb
      · omega
      · change 0 < b.val + (n₂ - 2); omega
      · change a.val + (n₂ - 2) < 0; omega
      · change a.val + (n₂ - 2) < b.val + (n₂ - 2); omega

/-- Pointwise evaluation of `edgeRightEmb`. -/
@[simp]
theorem edgeRightEmb_apply {n₁ n₂ : ℕ} (hn₂ : 3 ≤ n₂) (i : Fin n₁) :
    edgeRightEmb hn₂ i =
      if i.val = 0 then ⟨0, by omega⟩ else ⟨i.val + (n₂ - 2), by omega⟩ := by rfl

/-- Glue `G₁` along its boundary edge `0–1` onto the boundary edge `0–(n₂ - 1)` of `G₂`,
producing a simple graph on `n₁ + n₂ - 2` vertices (`2 ≤ n₁`, `3 ≤ n₂`). -/
def edgeGlue {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)) :
    SimpleGraph (Fin (n₁ + n₂ - 2)) :=
  G₂.map (edgeLeftEmb hn₁).toEmbedding ⊔ G₁.map (edgeRightEmb hn₂).toEmbedding

/-- Unapplied unfolding of `edgeGlue`. -/
theorem edgeGlue_def {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)) :
    edgeGlue hn₁ hn₂ G₁ G₂ =
      G₂.map (edgeLeftEmb hn₁).toEmbedding ⊔ G₁.map (edgeRightEmb hn₂).toEmbedding := by rfl

private lemma edgeLeft_bounds {n₁ n₂ : ℕ} {hn₁ : 2 ≤ n₁} {G₂ : SimpleGraph (Fin n₂)}
    {u v : Fin (n₁ + n₂ - 2)} (h : (G₂.map (edgeLeftEmb hn₁).toEmbedding).Adj u v) :
    u.val < n₂ ∧ v.val < n₂ ∧ u ≠ v := by
  have hne := h.ne
  rw [map_adj] at h
  rcases h with ⟨a, b, _, rfl, rfl⟩
  exact ⟨a.isLt, b.isLt, hne⟩

private lemma edgeRight_bounds {n₁ n₂ : ℕ} {hn₂ : 3 ≤ n₂} {G₁ : SimpleGraph (Fin n₁)}
    {u v : Fin (n₁ + n₂ - 2)} (h : (G₁.map (edgeRightEmb hn₂).toEmbedding).Adj u v) :
    (u.val = 0 ∨ n₂ - 1 ≤ u.val) ∧ (v.val = 0 ∨ n₂ - 1 ≤ v.val) ∧ u ≠ v := by
  have hne := h.ne
  rw [map_adj] at h
  rcases h with ⟨a, b, _, rfl, rfl⟩
  have hval : ∀ x : Fin n₁,
      ((edgeRightEmb hn₂) x).val = 0 ∨ n₂ - 1 ≤ ((edgeRightEmb hn₂) x).val := fun x ↦ by
    rw [edgeRightEmb_apply]
    split_ifs with hx
    · exact Or.inl rfl
    · right; change n₂ - 1 ≤ x.val + (n₂ - 2); omega
  exact ⟨hval a, hval b, hne⟩

/-- `edgeGlue` preserves the boundary adjacency `0–1` from `G₂`. -/
theorem edgeGlue_adj_zero_one {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (G₁ : SimpleGraph (Fin n₁)) {G₂ : SimpleGraph (Fin n₂)}
    (h01 : G₂.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) :
    (edgeGlue hn₁ hn₂ G₁ G₂).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
  Or.inl ((map_adj_apply (G := G₂) (f := (edgeLeftEmb hn₁).toEmbedding)).mpr h01)

/-- `edgeGlue` preserves `HasNoncrossingEdges`. -/
theorem edgeGlue_hasNoncrossingEdges {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 3 ≤ n₂)
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (hnc1 : G₁.HasNoncrossingEdges) (hnc2 : G₂.HasNoncrossingEdges) :
    (edgeGlue hn₁ hn₂ G₁ G₂).HasNoncrossingEdges := by
  rw [hasNoncrossingEdges_iff]
  rintro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd⟩
  change a.val < b.val at hab; change b.val < c.val at hbc; change c.val < d.val at hcd
  rcases hac with hac2 | hac1 <;> rcases hbd with hbd2 | hbd1
  · exact (map_hasNoncrossingEdges _ hnc2).not_adj_of_lt hab hbc hcd hac2 hbd2
  · obtain ⟨_, hc, _⟩ := edgeLeft_bounds hac2
    obtain ⟨hb, _, _⟩ := edgeRight_bounds hbd1
    rcases hb with _ | _ <;> omega
  · obtain ⟨_, hc, _⟩ := edgeRight_bounds hac1
    obtain ⟨_, hd, _⟩ := edgeLeft_bounds hbd2
    rcases hc with _ | _ <;> omega
  · exact (map_hasNoncrossingEdges _ hnc1).not_adj_of_lt hab hbc hcd hac1 hbd1

private lemma edgeGlue_shared_mem {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 3 ≤ n₂)
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (h01 : G₁.Adj ⟨0, by omega⟩ ⟨1, by omega⟩)
    (h0last : G₂.Adj ⟨0, by omega⟩ ⟨n₂ - 1, by omega⟩) :
    (G₂.map (edgeLeftEmb hn₁).toEmbedding).Adj ⟨0, by omega⟩ ⟨n₂ - 1, by omega⟩ ∧
      (G₁.map (edgeRightEmb hn₂).toEmbedding).Adj ⟨0, by omega⟩ ⟨n₂ - 1, by omega⟩ := by
  refine ⟨(map_adj_apply (G := G₂) (f := (edgeLeftEmb hn₁).toEmbedding)).mpr h0last, ?_⟩
  have h0 : edgeRightEmb (n₁ := n₁) hn₂ ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
  have h1 : edgeRightEmb (n₁ := n₁) hn₂ ⟨1, by omega⟩ = ⟨n₂ - 1, by omega⟩ := by
    apply Fin.ext
    rw [edgeRightEmb_apply]
    change (if (1 : ℕ) = 0 then (⟨0, by omega⟩ : Fin (n₁ + n₂ - 2))
      else ⟨1 + (n₂ - 2), by omega⟩).val = n₂ - 1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    change 1 + (n₂ - 2) = n₂ - 1
    omega
  rw [← h0, ← h1]
  exact (map_adj_apply (G := G₁) (f := (edgeRightEmb hn₂).toEmbedding)).mpr h01

/-- Gluing `G₁` and `G₂` along one shared boundary edge yields
`G₁.edgeSet.ncard + G₂.edgeSet.ncard - 1` edges. -/
theorem edgeGlue_ncard_edgeSet {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 3 ≤ n₂)
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (h01 : G₁.Adj ⟨0, by omega⟩ ⟨1, by omega⟩)
    (h0last : G₂.Adj ⟨0, by omega⟩ ⟨n₂ - 1, by omega⟩) :
    (edgeGlue hn₁ hn₂ G₁ G₂).edgeSet.ncard = G₁.edgeSet.ncard + G₂.edgeSet.ncard - 1 := by
  let H₂ := G₂.map (edgeLeftEmb hn₁).toEmbedding
  let H₁ := G₁.map (edgeRightEmb hn₂).toEmbedding
  let e₀ : Sym2 (Fin (n₁ + n₂ - 2)) := s(⟨0, by omega⟩, ⟨n₂ - 1, by omega⟩)
  obtain ⟨he₀2, he₀1⟩ := edgeGlue_shared_mem hn₁ hn₂ h01 h0last
  have hinter : H₂.edgeSet ∩ H₁.edgeSet = {e₀} := by
    ext e; induction e using Sym2.ind with | _ u v =>
    change (H₂.Adj u v ∧ H₁.Adj u v) ↔ s(u, v) = e₀
    refine ⟨fun ⟨h2, h1⟩ ↦ ?_, fun heq ↦ ?_⟩
    · obtain ⟨hu2, hv2, hne⟩ := edgeLeft_bounds h2
      obtain ⟨hu1, hv1, _⟩ := edgeRight_bounds h1
      simp only [e₀, Sym2.eq_iff, Fin.ext_iff]
      have hne_val : u.val ≠ v.val := fun h ↦ hne (Fin.ext h)
      rcases hu1 with ha0 | hage <;> rcases hv1 with hb0 | hbge
      · exact absurd (ha0.trans hb0.symm) hne_val
      · exact Or.inl ⟨ha0, by omega⟩
      · exact Or.inr ⟨by omega, hb0⟩
      · omega
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨he₀2, he₀1⟩
      · exact ⟨he₀2.symm, he₀1.symm⟩
  have hunion := Set.ncard_union_add_ncard_inter H₂.edgeSet H₁.edgeSet
  rw [← edgeSet_sup, hinter, Set.ncard_singleton] at hunion
  have hcard2 : H₂.edgeSet.ncard = G₂.edgeSet.ncard := by
    rw [edgeSet_map,
      Set.ncard_image_of_injective _ (edgeLeftEmb hn₁).toEmbedding.sym2Map.injective]
  have hcard1 : H₁.edgeSet.ncard = G₁.edgeSet.ncard := by
    rw [edgeSet_map,
      Set.ncard_image_of_injective _ (edgeRightEmb hn₂).toEmbedding.sym2Map.injective]
  change (H₂ ⊔ H₁).edgeSet.ncard = _
  omega

private lemma edgeGlue_walk_hit_boundary {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 3 ≤ n₂)
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    {a b : Fin (n₁ + n₂ - 2)} (w : (edgeGlue hn₁ hn₂ G₁ G₂).Walk a b)
    (ha : 0 < a.val ∧ a.val < n₂ - 1) (hb : n₂ ≤ b.val) :
    (⟨0, by omega⟩ : Fin (n₁ + n₂ - 2)) ∈ w.support ∨
      (⟨n₂ - 1, by omega⟩ : Fin (n₁ + n₂ - 2)) ∈ w.support := by
  induction w with
  | nil => omega
  | @cons x y _ hadj r ih =>
      rcases hadj with h2 | h1
      · obtain ⟨_, hy, _⟩ := edgeLeft_bounds h2
        by_cases hy0 : y.val = 0
        · have hy_eq : y = ⟨0, by omega⟩ := Fin.ext hy0
          exact Or.inl (List.mem_cons_of_mem x (hy_eq ▸ r.start_mem_support))
        · by_cases hyn : y.val = n₂ - 1
          · have hy_eq : y = ⟨n₂ - 1, by omega⟩ := Fin.ext hyn
            exact Or.inr (List.mem_cons_of_mem x (hy_eq ▸ r.start_mem_support))
          · exact (ih ⟨by omega, by omega⟩ hb).imp
              (List.mem_cons_of_mem x) (List.mem_cons_of_mem x)
      · obtain ⟨hx, _, _⟩ := edgeRight_bounds h1
        rcases hx with _ | _ <;> omega

private lemma nodup_walk_avoid_end_prefix {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b z : V} (r : G.Walk a b) (hnd : r.support.Nodup) (hz : z ∈ r.support) (hzb : z ≠ b) :
    b ∉ (r.takeUntil z hz).support := by
  let r₁ := r.takeUntil z hz
  let r₂ := r.dropUntil z hz
  have hr_eq : r₁.append r₂ = r := Walk.take_spec r hz
  have hr_nd : (r₁.support ++ r₂.support.tail).Nodup := by
    rw [← Walk.support_append, hr_eq]; exact hnd
  have hb_in_r₂ : b ∈ r₂.support.tail := end_mem_tail_of_ne hzb r₂
  exact fun hm ↦ (List.nodup_append.mp hr_nd).2.2 b hm b hb_in_r₂ rfl

private lemma walk_len_ge_two_of_internal {V : Type*} {G : SimpleGraph V}
    {u v x : V} (hne : u ≠ v) (hx_u : u ≠ x) (hx_v : x ≠ v) (q : G.Walk u v)
    (hx : x ∈ q.support) : 2 ≤ q.length := by
  classical
  have hsub : ({u, x, v} : Finset V) ⊆ q.support.toFinset := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [List.mem_toFinset]
    rcases hz with rfl | rfl | rfl
    · exact q.start_mem_support
    · exact hx
    · exact q.end_mem_support
  have hcard3 : ({u, x, v} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hx_v]
    · simp [hx_u, hne]
  have hle := hcard3 ▸ Finset.card_le_card hsub
  have := List.toFinset_card_le q.support; rw [Walk.length_support] at this; omega

private lemma walk_closed_nodup_nil {V : Type*} {G : SimpleGraph V} {v : V}
    {r : G.Walk v v} (h : r.support.Nodup) : r = .nil := by
  cases r with
  | nil => rfl
  | cons _ r' =>
      simp only [Walk.support_cons, List.nodup_cons] at h
      exact absurd r'.end_mem_support h.1

private lemma edgeGlue_edges_left {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 3 ≤ n₂)
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (h01 : G₁.Adj ⟨0, by omega⟩ ⟨1, by omega⟩)
    (h0last : G₂.Adj ⟨0, by omega⟩ ⟨n₂ - 1, by omega⟩)
    {u v : Fin (n₁ + n₂ - 2)} (w : (edgeGlue hn₁ hn₂ G₁ G₂).Walk u v)
    (hw : ∀ z ∈ w.support, z.val < n₂) :
    ∀ e ∈ w.edges, e ∈ (G₂.map (edgeLeftEmb hn₁).toEmbedding).edgeSet := fun e he ↦ by
  induction e using Sym2.ind with | _ a b =>
  have ha := hw a (Walk.fst_mem_support_of_mem_edges w he)
  have hb := hw b (Walk.snd_mem_support_of_mem_edges w he)
  exact (w.adj_of_mem_edges he).elim id fun h1 ↦ by
    obtain ⟨ha1, hb1, hne⟩ := edgeRight_bounds h1
    have hne_val : a.val ≠ b.val := fun h ↦ hne (Fin.ext h)
    obtain ⟨he₀2, _⟩ := edgeGlue_shared_mem hn₁ hn₂ h01 h0last
    rcases ha1 with ha0 | hage <;> rcases hb1 with hb0 | hbge
    · omega
    · have ha' : a = ⟨0, by omega⟩ := Fin.ext ha0
      have hb' : b = ⟨n₂ - 1, by omega⟩ := Fin.ext (by change b.val = n₂ - 1; omega)
      rw [ha', hb']; exact he₀2
    · have ha' : a = ⟨n₂ - 1, by omega⟩ := Fin.ext (by change a.val = n₂ - 1; omega)
      have hb' : b = ⟨0, by omega⟩ := Fin.ext hb0
      rw [ha', hb']; exact he₀2.symm
    · omega

private lemma nodup_walk_S₂_bound {n₁ n₂ k : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 3 ≤ n₂)
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (h01 : G₁.Adj ⟨0, by omega⟩ ⟨1, by omega⟩)
    (h0last : G₂.Adj ⟨0, by omega⟩ ⟨n₂ - 1, by omega⟩)
    (hlong : ∀ w : G₂.Walk ⟨0, by omega⟩ ⟨n₂ - 1, by omega⟩,
      s(⟨0, by omega⟩, ⟨n₂ - 1, by omega⟩) ∉ w.edges → k ≤ w.length)
    (q : (edgeGlue hn₁ hn₂ G₁ G₂).Walk ⟨0, by omega⟩ ⟨n₂ - 1, by omega⟩)
    (hq_nd : q.support.Nodup) {y₂ : Fin (n₁ + n₂ - 2)} (hy₂ : y₂ ∈ q.support)
    (hy₂_pos : 0 < y₂.val ∧ y₂.val < n₂ - 1) :
    (∀ z ∈ q.support, z.val < n₂) ∧ k ≤ q.length := by
  let u₀ : Fin (n₁ + n₂ - 2) := ⟨0, by omega⟩
  let v₀ : Fin (n₁ + n₂ - 2) := ⟨n₂ - 1, by omega⟩
  have hne_uv : u₀ ≠ v₀ := Fin.ne_of_lt (by change 0 < n₂ - 1; omega)
  have hall_aux : ∀ {x y : Fin (n₁ + n₂ - 2)} (w : (edgeGlue hn₁ hn₂ G₁ G₂).Walk x y),
      x = u₀ → y = v₀ → w.support.Nodup → y₂ ∈ w.support →
        ∀ z ∈ w.support, z.val < n₂ := by
    intro x y w hx hy hw_nd hy₂_w z hz
    by_contra hge
    have hz_ge : n₂ ≤ z.val := not_lt.mp hge
    cases w with
    | nil => exact absurd (hx.symm.trans hy) hne_uv
    | @cons _ a _ hadj1 r =>
        subst hx hy
        simp only [Walk.support_cons, List.nodup_cons] at hw_nd
        by_cases hav : a = v₀
        · subst hav
          obtain rfl := walk_closed_nodup_nil hw_nd.2
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false, Fin.ext_iff] at hy₂_w
          have hu0 : u₀.val = 0 := rfl
          have hv0 : v₀.val = n₂ - 1 := rfl
          omega
        · by_cases ha_lt : a.val < n₂
          · have ha_mid : 0 < a.val ∧ a.val < n₂ - 1 :=
              ⟨Nat.pos_of_ne_zero fun h0 ↦ hadj1.ne.symm (Fin.ext h0),
                by have : a.val ≠ n₂ - 1 := fun hn ↦ hav (Fin.ext hn); omega⟩
            have hz_r : z ∈ r.support := mem_tail_of_ne_head
              (Fin.ne_of_gt (by change 0 < z.val; omega)) hz
            have hv_not := nodup_walk_avoid_end_prefix r hw_nd.2 hz_r
              (Fin.ne_of_gt (by change n₂ - 1 < z.val; omega))
            have hu_not : u₀ ∉ (r.takeUntil z hz_r).support :=
              fun hm ↦ hw_nd.1 (Walk.support_takeUntil_subset_support r hz_r hm)
            exact (edgeGlue_walk_hit_boundary hn₁ hn₂ _ ha_mid hz_ge).elim hu_not hv_not
          · have hy_r : y₂ ∈ r.support := mem_tail_of_ne_head (Fin.ne_of_gt hy₂_pos.1) hy₂_w
            have hv_not := nodup_walk_avoid_end_prefix r hw_nd.2 hy_r (Fin.ne_of_lt hy₂_pos.2)
            have hu_not : u₀ ∉ (r.takeUntil y₂ hy_r).support :=
              fun hm ↦ hw_nd.1 (Walk.support_takeUntil_subset_support r hy_r hm)
            have hhit := edgeGlue_walk_hit_boundary hn₁ hn₂ (r.takeUntil y₂ hy_r).reverse
              hy₂_pos (not_lt.mp ha_lt)
            simp only [Walk.support_reverse, List.mem_reverse] at hhit
            change u₀ ∈ (r.takeUntil y₂ hy_r).support ∨
              v₀ ∈ (r.takeUntil y₂ hy_r).support at hhit
            exact hhit.elim hu_not hv_not
  have hall_lt : ∀ z ∈ q.support, z.val < n₂ := hall_aux q rfl rfl hq_nd hy₂
  have hq_len2 : 2 ≤ q.length := walk_len_ge_two_of_internal hne_uv
    (Fin.ne_of_lt hy₂_pos.1) (Fin.ne_of_lt hy₂_pos.2) q hy₂
  have hnot_e₀_aux : ∀ {x y : Fin (n₁ + n₂ - 2)} (w : (edgeGlue hn₁ hn₂ G₁ G₂).Walk x y),
      x = u₀ → y = v₀ → w.support.Nodup → 2 ≤ w.length → s(u₀, v₀) ∉ w.edges := by
    intro x y w hx hy hw_nd hw_len
    cases w with
    | nil => simp at hw_len
    | @cons _ a _ _ r =>
        subst hx hy
        simp only [Walk.edges_cons, List.mem_cons, not_or]
        simp only [Walk.support_cons, List.nodup_cons] at hw_nd
        refine ⟨fun heq ↦ ?_, fun hm ↦ hw_nd.1 (Walk.fst_mem_support_of_mem_edges r hm)⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, hva⟩ | ⟨_, hvu⟩
        · subst hva
          obtain rfl := walk_closed_nodup_nil hw_nd.2
          simp at hw_len
        · exact hne_uv hvu.symm
  have hnot_e₀ : s(u₀, v₀) ∉ q.edges := hnot_e₀_aux q rfl rfl hq_nd hq_len2
  have hedges2 := edgeGlue_edges_left hn₁ hn₂ h01 h0last q hall_lt
  obtain ⟨qG₂, hqG₂_len, hqG₂_edges⟩ := walk_pullback_map (edgeLeftEmb hn₁).toEmbedding
    (q.transfer _ hedges2) (u := ⟨0, by omega⟩) (v := ⟨n₂ - 1, by omega⟩) rfl rfl
  rw [Walk.length_transfer] at hqG₂_len
  rw [Walk.edges_transfer] at hqG₂_edges
  refine ⟨hall_lt, hqG₂_len ▸ hlong qG₂ fun hm ↦ hnot_e₀ ?_⟩
  rw [← hqG₂_edges]
  exact List.mem_map_of_mem (f := (edgeLeftEmb hn₁).toEmbedding.sym2Map) hm

/-- When `G₁` and `G₂` are `C_k`-free and every walk between `0` and `n₂ - 1` in `G₂` avoiding
their shared edge has length at least `k`, `edgeGlue hn₁ hn₂ G₁ G₂` is `C_k`-free. -/
theorem edgeGlue_cycleGraph_free {n₁ n₂ k : ℕ} (hk : 3 ≤ k) (hn₁ : 2 ≤ n₁) (hn₂ : 3 ≤ n₂)
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (h01 : G₁.Adj ⟨0, by omega⟩ ⟨1, by omega⟩)
    (h0last : G₂.Adj ⟨0, by omega⟩ ⟨n₂ - 1, by omega⟩)
    (hF1 : (cycleGraph k).Free G₁) (hF2 : (cycleGraph k).Free G₂)
    (hlong : ∀ w : G₂.Walk ⟨0, by omega⟩ ⟨n₂ - 1, by omega⟩,
      s(⟨0, by omega⟩, ⟨n₂ - 1, by omega⟩) ∉ w.edges → k ≤ w.length) :
    (cycleGraph k).Free (edgeGlue hn₁ hn₂ G₁ G₂) := by
  let H₂ := G₂.map (edgeLeftEmb hn₁).toEmbedding
  let H₁ := G₁.map (edgeRightEmb hn₂).toEmbedding
  rw [cycleGraph_free_iff_forall_isCycle hk]
  intro v c hc hlen
  by_cases hall2 : ∀ x ∈ c.support, x.val < n₂
  · have hedges := edgeGlue_edges_left hn₁ hn₂ h01 h0last c hall2
    exact (cycleGraph_free_iff_forall_isCycle hk).mp (cycleGraph_free_map hk _ hF2) v
      (c.transfer H₂ hedges) (hc.transfer hedges) ((c.length_transfer hedges).trans hlen)
  · by_cases hall1 : ∀ x ∈ c.support, x.val = 0 ∨ n₂ - 1 ≤ x.val
    · have hedges : ∀ e ∈ c.edges, e ∈ H₁.edgeSet := fun e he ↦ by
        induction e using Sym2.ind with | _ a b =>
        have ha := hall1 a (Walk.fst_mem_support_of_mem_edges c he)
        have hb := hall1 b (Walk.snd_mem_support_of_mem_edges c he)
        exact (c.adj_of_mem_edges he).elim (fun h2 ↦ by
          obtain ⟨ha2, hb2, hne⟩ := edgeLeft_bounds h2
          have hne_val : a.val ≠ b.val := fun h ↦ hne (Fin.ext h)
          obtain ⟨_, he₀1⟩ := edgeGlue_shared_mem hn₁ hn₂ h01 h0last
          rcases ha with ha0 | hage <;> rcases hb with hb0 | hbge
          · omega
          · have ha' : a = ⟨0, by omega⟩ := Fin.ext ha0
            have hb' : b = ⟨n₂ - 1, by omega⟩ := Fin.ext (by change b.val = n₂ - 1; omega)
            rw [ha', hb']; exact he₀1
          · have ha' : a = ⟨n₂ - 1, by omega⟩ := Fin.ext (by change a.val = n₂ - 1; omega)
            have hb' : b = ⟨0, by omega⟩ := Fin.ext hb0
            rw [ha', hb']; exact he₀1.symm
          · omega) id
      exact (cycleGraph_free_iff_forall_isCycle hk).mp (cycleGraph_free_map hk _ hF1) v
        (c.transfer H₁ hedges) (hc.transfer hedges) ((c.length_transfer hedges).trans hlen)
    · push Not at hall2 hall1
      obtain ⟨x₁, hx₁, hx₁_ge⟩ := hall2
      obtain ⟨x₂, hx₂, hx₂_ne0, hx₂_lt⟩ := hall1
      have hx₂_pos : 0 < x₂.val ∧ x₂.val < n₂ - 1 := ⟨Nat.pos_of_ne_zero hx₂_ne0, by omega⟩
      let u₀ : Fin (n₁ + n₂ - 2) := ⟨0, by omega⟩
      let v₀ : Fin (n₁ + n₂ - 2) := ⟨n₂ - 1, by omega⟩
      have hboth_mem : u₀ ∈ c.support ∧ v₀ ∈ c.support := by
        have hx₁' : x₁ ∈ (c.rotate x₂ hx₂).support :=
          (mem_support_rotate_iff hc.ne_nil hx₂).mpr hx₁
        obtain ⟨hp_eq, _, _, hdisj, _⟩ := split_cycle_at (hc.rotate hx₂)
          (Fin.ne_of_lt (by change x₂.val < x₁.val; omega)) hx₁'
        let p₁ := (c.rotate x₂ hx₂).takeUntil x₁ hx₁'
        let p₂ := (c.rotate x₂ hx₂).dropUntil x₁ hx₁'
        have hhit1 := edgeGlue_walk_hit_boundary hn₁ hn₂ p₁ hx₂_pos hx₁_ge
        have hhit2 := edgeGlue_walk_hit_boundary hn₁ hn₂ p₂.reverse hx₂_pos hx₁_ge
        rw [Walk.support_reverse, List.mem_reverse, List.mem_reverse] at hhit2
        have hmem_c : ∀ z, (z ∈ p₁.support ∨ z ∈ p₂.support) → z ∈ c.support := fun z hz ↦ by
          rw [← mem_support_rotate_iff hc.ne_nil hx₂, ← hp_eq, Walk.support_append,
            List.mem_append]
          exact hz.elim Or.inl fun h2 ↦
            if hzx : z = x₁ then Or.inl (by rw [hzx]; exact p₁.end_mem_support)
            else Or.inr (mem_tail_of_ne_head hzx h2)
        rcases hhit1 with h1u | h1v <;> rcases hhit2 with h2u | h2v
        · exact absurd (mem_tail_of_ne_head (Fin.ne_of_lt (by change 0 < x₁.val; omega)) h2u)
            (hdisj u₀ (mem_tail_of_ne_head (Fin.ne_of_lt hx₂_pos.1) h1u))
        · exact ⟨hmem_c u₀ (Or.inl h1u), hmem_c v₀ (Or.inr h2v)⟩
        · exact ⟨hmem_c u₀ (Or.inr h2u), hmem_c v₀ (Or.inl h1v)⟩
        · exact absurd (mem_tail_of_ne_head (Fin.ne_of_lt (by change n₂ - 1 < x₁.val; omega)) h2v)
            (hdisj v₀ (mem_tail_of_ne_head (Fin.ne_of_gt hx₂_pos.2) h1v))
      have hne_uv : u₀ ≠ v₀ := Fin.ne_of_lt (by change 0 < n₂ - 1; omega)
      have hv₀' : v₀ ∈ (c.rotate u₀ hboth_mem.1).support :=
        (mem_support_rotate_iff hc.ne_nil hboth_mem.1).mpr hboth_mem.2
      obtain ⟨hq_eq, hq₁_nd, hq₂_nd, _, hsplit⟩ :=
        split_cycle_at (hc.rotate hboth_mem.1) hne_uv hv₀'
      let q₁ := (c.rotate u₀ hboth_mem.1).takeUntil v₀ hv₀'
      let q₂ := (c.rotate u₀ hboth_mem.1).dropUntil v₀ hv₀'
      have hlen_c₀ : q₁.length + q₂.length = c.length := by
        rw [← Walk.length_append, hq_eq, Walk.length_rotate]
      have hx₂_sp := hsplit x₂ ((mem_support_rotate_iff hc.ne_nil hboth_mem.1).mpr hx₂)
      have hx₁_sp := hsplit x₁ ((mem_support_rotate_iff hc.ne_nil hboth_mem.1).mpr hx₁)
      have hx₁_ne_u : u₀ ≠ x₁ := Fin.ne_of_lt (by change 0 < x₁.val; omega)
      have hx₁_ne_v : x₁ ≠ v₀ := (Fin.ne_of_lt (by change n₂ - 1 < x₁.val; omega)).symm
      rcases hx₂_sp with hx₂_q1 | hx₂_q2
      · obtain ⟨hall_q1, hk_q1⟩ :=
          nodup_walk_S₂_bound hn₁ hn₂ h01 h0last hlong q₁ hq₁_nd hx₂_q1 hx₂_pos
        rcases hx₁_sp with hx₁_q1 | hx₁_q2
        · exact absurd (hall_q1 x₁ hx₁_q1) (not_lt.mpr hx₁_ge)
        · have h2 := walk_len_ge_two_of_internal hne_uv hx₁_ne_u hx₁_ne_v q₂.reverse hx₁_q2
          rw [Walk.length_reverse] at h2; omega
      · obtain ⟨hall_q2, hk_q2⟩ :=
          nodup_walk_S₂_bound hn₁ hn₂ h01 h0last hlong q₂.reverse hq₂_nd hx₂_q2 hx₂_pos
        rw [Walk.length_reverse] at hk_q2
        rcases hx₁_sp with hx₁_q1 | hx₁_q2
        · have h2 := walk_len_ge_two_of_internal hne_uv hx₁_ne_u hx₁_ne_v q₁ hx₁_q1; omega
        · exact absurd (hall_q2 x₁ hx₁_q2) (not_lt.mpr hx₁_ge)

end Papers.arxiv_2310_00557
