module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Kardoš, Edita Máčajová, Jean Paul
   Zerafa, "Three-Cuts are a Charm: Acyclicity in 3-Connected Cubic Graphs", arXiv:2309.06944,
   https://arxiv.org/abs/2309.06944, DOI: https://doi.org/10.1007/s00493-024-00126-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06944.EdgeReduceOps

/-!
# Edge-Smoothing and Exclusion of Five-Cycles at Distance Two

This module establishes the triangle-freeness, non-Klee property, perfect-matching extension, and
cycle-smoothing surgery for deleting an edge $t_3 t_4$ of a 5-cycle $(t_1, t_2, t_3, t_4, t_5)$
and smoothing $t_3$ and $t_4$ (realized as `edgeReduce G t₃ t₄ t₂ t'₃ t₅ t'₄`), proving that a
5-cycle at line-graph distance 2 from the prescribed edge $e$ yields a hitting perfect matching
from the inductive hypothesis.

## Main declarations
- `smoothEdge_triangle_free`, `smoothEdge_not_isKleeGraph`
- `edgeReduceIsoSwap`, `edgeReduceIsoSwap_val`, `fiveCycleSmoothExtendPM`,
  `fiveCycleSmoothExtendPM_of_mem`, `fiveCycleSmoothExtendPM_of_notMem`,
  `fiveCycleSmooth_extend_pm`, `fiveCycleSmooth_extend_pm_either`
- `cycle_smooth_vertex`, `cycle_replace_three_path_by_two`
- `claim7_no_fiveCycle_at_dist_two`, `claim7_no_fiveCycle_through_two_dist_two_edges`

## Source correspondence
In `Manuscript.tex`:
- Section 3 (lines 475–495): `smoothEdge_triangle_free`, `smoothEdge_not_isKleeGraph`,
  `fiveCycleSmoothExtendPM`, `fiveCycleSmooth_extend_pm`, `claim7_no_fiveCycle_at_dist_two`,
  `claim7_no_fiveCycle_through_two_dist_two_edges`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2309_06944

open SimpleGraph

/-! ### 1. Triangle-Freeness and Non-Klee Property of Edge-Smoothing -/

section SmoothEdgeTriangles

variable {V : Type*}

/-- Deleting an edge `uv` (with `N(u) = {v, a₁, a₂}` and `N(v) = {u, b₁, b₂}`) and smoothing `u`
and `v` produces a triangle-free graph when `G` is finite cubic cyclically 5-edge-connected. -/
theorem smoothEdge_triangle_free [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h5 : IsCyclicallyEdgeConnected G 5) {u v a₁ a₂ b₁ b₂ : V} (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, a₁, a₂}) (hNv : G.neighborSet v = {u, b₁, b₂})
    (T : SimpleCycle (edgeReduce G u v a₁ a₂ b₁ b₂)) : T.length ≠ 3 := by
  intro hT3
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, ha₁b₁, ha₁₂, ha₁b₂, ha₂b₁, hb₁₂, ha₂b₂⟩, _⟩ :=
    hG.edge_neighborhood_six_distinct_of_cyc5 h5 huv hNu hNv
  have hua₁ : G.Adj u a₁ := by rw [← mem_neighborSet, hNu]; simp
  have hua₂ : G.Adj u a₂ := by rw [← mem_neighborSet, hNu]; simp
  have hvb₁ : G.Adj v b₁ := by rw [← mem_neighborSet, hNv]; simp
  have hvb₂ : G.Adj v b₂ := by rw [← mem_neighborSet, hNv]; simp
  obtain ⟨x, y, z, hxy, hyz, hzx, _⟩ := cycle_exists_three_vertices_of_length_three hT3
  have hno_pair : ∀ {p q r : {w : V // w ≠ u ∧ w ≠ v}},
      (edgeReduce G u v a₁ a₂ b₁ b₂).Adj p r →
      (edgeReduce G u v a₁ a₂ b₁ b₂).Adj q r →
      ((p.1 = a₁ ∧ q.1 = a₂) ∨ (p.1 = b₁ ∧ q.1 = b₂)) → False := by
    intro p q r hpr hqr hpq
    have hrp : r.1 ≠ p.1 := fun h ↦ hpr.ne (Subtype.ext h.symm)
    have hrq : r.1 ≠ q.1 := fun h ↦ hqr.ne (Subtype.ext h.symm)
    rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hprG : G.Adj a₁ r.1 := by
        rcases hpr with h | ⟨_, hc⟩
        · exact hp ▸ h
        · exfalso; rcases hc with ⟨_, hr⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hrq (hr.trans hq.symm)
          · exact ha₁₂ (hp.symm.trans h1)
          · exact ha₁b₁ (hp.symm.trans h1)
          · exact ha₁b₂ (hp.symm.trans h1)
      have hqrG : G.Adj a₂ r.1 := by
        rcases hqr with h | ⟨_, hc⟩
        · exact hq ▸ h
        · exfalso; rcases hc with ⟨h1, _⟩ | ⟨_, hr⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact ha₁₂ (h1.symm.trans hq)
          · exact hrp (hr.trans hp.symm)
          · exact ha₂b₁ (h1.symm.trans hq)
          · exact ha₂b₂ (hq.symm.trans h1)
      rcases hG.eq_or_eq_of_four_cycle_of_cyc5 h5 hua₁.symm hua₂ hqrG hprG.symm with h | h
      · exact ha₁₂ h
      · exact r.2.1 h.symm
    · have hprG : G.Adj b₁ r.1 := by
        rcases hpr with h | ⟨_, hc⟩
        · exact hp ▸ h
        · exfalso; rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hr⟩ | ⟨h1, _⟩
          · exact ha₁b₁ (h1.symm.trans hp)
          · exact ha₂b₁ (hp.symm.trans h1)
          · exact hrq (hr.trans hq.symm)
          · exact hb₁₂ (hp.symm.trans h1)
      have hqrG : G.Adj b₂ r.1 := by
        rcases hqr with h | ⟨_, hc⟩
        · exact hq ▸ h
        · exfalso; rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hr⟩
          · exact ha₁b₂ (h1.symm.trans hq)
          · exact ha₂b₂ (h1.symm.trans hq)
          · exact hb₁₂ (h1.symm.trans hq)
          · exact hrp (hr.trans hp.symm)
      rcases hG.eq_or_eq_of_four_cycle_of_cyc5 h5 hvb₁.symm hvb₂ hqrG hprG.symm with h | h
      · exact hb₁₂ h
      · exact r.2.2 h.symm
  have hG_edge : ∀ {p q r : {w : V // w ≠ u ∧ w ≠ v}},
      (edgeReduce G u v a₁ a₂ b₁ b₂).Adj p q →
      (edgeReduce G u v a₁ a₂ b₁ b₂).Adj p r →
      (edgeReduce G u v a₁ a₂ b₁ b₂).Adj q r → G.Adj p.1 q.1 := by
    intro p q r hpq hpr hqr
    rcases hpq with hGpq | ⟨_, hc⟩
    · exact hGpq
    · exfalso; rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hno_pair hpr hqr (Or.inl ⟨h1, h2⟩)
      · exact hno_pair hqr hpr (Or.inl ⟨h2, h1⟩)
      · exact hno_pair hpr hqr (Or.inr ⟨h1, h2⟩)
      · exact hno_pair hqr hpr (Or.inr ⟨h2, h1⟩)
  exact hG.not_adj_of_adj_of_cyc5 h5 (hG_edge hxy hzx.symm hyz)
    (hG_edge hyz hxy.symm hzx) (hG_edge hzx hyz.symm hxy).symm

/-- Deleting an edge `uv` and smoothing `u` and `v` in a finite cubic cyclically 5-edge-connected
graph never produces a Klee-graph. -/
theorem smoothEdge_not_isKleeGraph [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5) {u v a₁ a₂ b₁ b₂ : V}
    (huv : G.Adj u v) (hNu : G.neighborSet u = {v, a₁, a₂})
    (hNv : G.neighborSet v = {u, b₁, b₂}) :
    ¬ IsKleeGraph (edgeReduce G u v a₁ a₂ b₁ b₂) := by
  intro hK
  have : Nonempty V := ⟨u⟩
  have h10 := hG.ten_le_card_of_isCyclicallyEdgeConnected_five h5
  have hcard := edgeReduce_card huv.ne
  have h2 := (hK.two_le_card_triangles_and_disjoint (by omega)).1
  have hne : ({T : SimpleCycle (edgeReduce G u v a₁ a₂ b₁ b₂) | T.length = 3}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.ncard_empty] at h2
    omega
  obtain ⟨T, hT3⟩ := hne
  exact smoothEdge_triangle_free hG h5 huv hNu hNv T hT3

end SmoothEdgeTriangles

/-! ### 2. Five-Cycle External-Neighbor Geometry -/

section FiveCycleGeometry

variable {V : Type*}

private lemma fin5_add_two_or_three (i j : Fin 5) (h0 : j ≠ i) (h1 : j ≠ i + 1)
    (h4 : j ≠ i - 1) : j = i + 2 ∨ j = i + 3 := by
  revert h0 h1 h4; fin_cases i <;> fin_cases j <;> decide

private lemma fin5_cases_diff (i j : Fin 5) (hne : i ≠ j) :
    j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ j = i + 3 := by
  revert hne; fin_cases i <;> fin_cases j <;> decide

private lemma five_cycle_external_neighbors [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h5 : IsCyclicallyEdgeConnected G 5) {t₁ t₂ t₃ t₄ t₅ β : V}
    (h12 : G.Adj t₁ t₂) (h23 : G.Adj t₂ t₃) (h34 : G.Adj t₃ t₄)
    (h45 : G.Adj t₄ t₅) (h51 : G.Adj t₅ t₁) (hβ1 : G.Adj β t₁)
    (hβ2 : β ≠ t₂) (hβ5 : β ≠ t₅) (hnd : [t₁, t₂, t₃, t₄, t₅].Nodup) :
    ∃ t'₂ t'₃ t'₄ t'₅ : V,
      G.neighborSet t₁ = {t₂, t₅, β} ∧
      G.neighborSet t₂ = {t₁, t₃, t'₂} ∧
      G.neighborSet t₃ = {t₄, t₂, t'₃} ∧
      G.neighborSet t₄ = {t₃, t₅, t'₄} ∧
      G.neighborSet t₅ = {t₄, t₁, t'₅} ∧
      Function.Injective ![t₁, t₂, t₃, t₄, t₅, β, t'₂, t'₃, t'₄, t'₅] := by
  let L : List V := [t₁, t₂, t₃, t₄, t₅]
  let t : Fin 5 → V := ![t₁, t₂, t₃, t₄, t₅]
  have ht_eqL : ∀ i : Fin 5, t i = L[i.1]'(by simp [L]) := fun i ↦ by fin_cases i <;> rfl
  have ht_inj : Function.Injective t := fun i j hij ↦ by
    rw [ht_eqL i, ht_eqL j, List.Nodup.getElem_inj_iff hnd] at hij
    exact Fin.ext hij
  have ht_adj : ∀ i : Fin 5, G.Adj (t i) (t (i + 1)) := fun i ↦ by fin_cases i <;> assumption
  have hex_third : ∀ {v a b : V}, G.Adj v a → G.Adj v b → a ≠ b →
      ∃ c : V, G.neighborSet v = {a, b, c} := fun {v a b} hva hvb hab ↦ by
    obtain ⟨x, y, z, _, _, _, hN⟩ := hG.exists_three_neighbors v
    have ha : a ∈ ({x, y, z} : Set V) := by rw [← hN]; exact hva
    have hb : b ∈ ({x, y, z} : Set V) := by rw [← hN]; exact hvb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact ⟨z, hN⟩
    · exact ⟨y, by rw [hN]; ext w; simp; tauto⟩
    · exact ⟨z, by rw [hN]; ext w; simp; tauto⟩
    · exact (hab rfl).elim
    · exact ⟨x, by rw [hN]; ext w; simp; tauto⟩
    · exact ⟨y, by rw [hN]; ext w; simp; tauto⟩
    · exact ⟨x, by rw [hN]; ext w; simp; tauto⟩
    · exact (hab rfl).elim
  have hNt1 : G.neighborSet t₁ = {t₂, t₅, β} := by
    obtain ⟨c, hNc⟩ := hex_third h12 h51.symm (ht_inj.ne (by decide : (1 : Fin 5) ≠ 4))
    have hβ_mem : β ∈ ({t₂, t₅, c} : Set V) := by rw [← hNc]; exact hβ1.symm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hβ_mem
    rcases hβ_mem with h | h | h
    · exact (hβ2 h).elim
    · exact (hβ5 h).elim
    · rw [hNc, h]
  obtain ⟨t'₂, hNt2⟩ := hex_third h12.symm h23 (ht_inj.ne (by decide : (0 : Fin 5) ≠ 2))
  obtain ⟨t'₃, hNt3⟩ := hex_third h34 h23.symm (ht_inj.ne (by decide : (3 : Fin 5) ≠ 1))
  obtain ⟨t'₄, hNt4⟩ := hex_third h34.symm h45 (ht_inj.ne (by decide : (2 : Fin 5) ≠ 4))
  obtain ⟨t'₅, hNt5⟩ := hex_third h45.symm h51 (ht_inj.ne (by decide : (3 : Fin 5) ≠ 0))
  let t' : Fin 5 → V := ![β, t'₂, t'₃, t'₄, t'₅]
  have ht'_adj : ∀ i : Fin 5, G.Adj (t i) (t' i) := fun i ↦ by
    fin_cases i
    · exact hβ1.symm
    · change G.Adj t₂ t'₂; rw [← mem_neighborSet, hNt2]; simp
    · change G.Adj t₃ t'₃; rw [← mem_neighborSet, hNt3]; simp
    · change G.Adj t₄ t'₄; rw [← mem_neighborSet, hNt4]; simp
    · change G.Adj t₅ t'₅; rw [← mem_neighborSet, hNt5]; simp
  have hthree_ne : ∀ {v a b c : V}, G.neighborSet v = {a, b, c} → c ≠ a ∧ c ≠ b := by
    intro v a b c hN
    have henc := hG v; rw [hN] at henc
    have h2le : ∀ x y : V, ({x, y} : Set V).encard ≤ 2 := fun x y ↦
      (Set.encard_insert_le {y} x).trans (by rw [Set.encard_singleton]; norm_num)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h; have h2 := h2le c b
      rw [show ({c, b, c} : Set V) = {c, b} by ext w; simp [or_comm]] at henc
      rw [henc] at h2; norm_num at h2
    · subst h; have h2 := h2le a c
      rw [show ({a, c, c} : Set V) = {a, c} by ext w; simp] at henc
      rw [henc] at h2; norm_num at h2
  have ht'_ne_nbr : ∀ i : Fin 5, t' i ≠ t (i + 1) ∧ t' i ≠ t (i - 1) := fun i ↦ by
    fin_cases i
    · exact hthree_ne hNt1
    · exact (hthree_ne hNt2).symm
    · exact hthree_ne hNt3
    · exact (hthree_ne hNt4).symm
    · exact (hthree_ne hNt5).symm
  have hno_chord : ∀ i j : Fin 5, j ≠ i → j ≠ i + 1 → j ≠ i - 1 → ¬ G.Adj (t i) (t j) := by
    intro i j h0 h1 h4 hadj
    rcases fin5_add_two_or_three i j h0 h1 h4 with rfl | rfl
    · exact hG.not_adj_of_adj_of_cyc5 h5 (ht_adj i) (ht_adj (i + 1)) (by
        simpa [add_assoc] using hadj)
    · have h1' : G.Adj (t (i + 3)) (t (i + 4)) := by simpa [add_assoc] using ht_adj (i + 3)
      have h2' : G.Adj (t (i + 4)) (t i) := by
        simpa [show (i + 4 : Fin 5) + 1 = i by omega] using ht_adj (i + 4)
      exact hG.not_adj_of_adj_of_cyc5 h5 h1' h2' hadj.symm
  have ht'_not_t : ∀ i j : Fin 5, t' i ≠ t j := fun i j heq ↦ by
    have hadj : G.Adj (t i) (t j) := heq ▸ ht'_adj i
    exact hno_chord i j (fun h ↦ G.loopless.irrefl (t i) (h ▸ hadj))
      (fun h ↦ (ht'_ne_nbr i).1 (heq.trans (congrArg t h)))
      (fun h ↦ (ht'_ne_nbr i).2 (heq.trans (congrArg t h))) hadj
  have ht'_inj : Function.Injective t' := by
    intro i j heq
    by_contra hne
    rcases fin5_cases_diff i j hne with rfl | rfl | rfl | rfl
    · exact hG.not_adj_of_adj_of_cyc5 h5 (ht'_adj i) (heq ▸ ht'_adj (i + 1)).symm (ht_adj i)
    · exact hG.not_adj_of_adj_of_cyc5 h5 (ht'_adj (j + 1)) (heq ▸ ht'_adj j).symm (ht_adj j).symm
    · have hc4 := hG.eq_or_eq_of_four_cycle_of_cyc5 h5 (ht_adj i) (by
          simpa [add_assoc] using ht_adj (i + 1)) (ht'_adj (i + 2)) (heq ▸ ht'_adj i).symm
      rcases hc4 with h | h
      · exact ht_inj.ne (by fin_cases i <;> decide) h
      · exact (ht'_not_t (i + 2) (i + 1)).symm h
    · have h1' : G.Adj (t (i + 3)) (t (i + 4)) := by simpa [add_assoc] using ht_adj (i + 3)
      have h2' : G.Adj (t (i + 4)) (t i) := by
        simpa [show (i + 4 : Fin 5) + 1 = i by omega] using ht_adj (i + 4)
      have hc4 := hG.eq_or_eq_of_four_cycle_of_cyc5 h5 h1' h2' (ht'_adj i)
        (heq.symm ▸ ht'_adj (i + 3)).symm
      rcases hc4 with h | h
      · exact ht_inj.ne (by fin_cases i <;> decide) h
      · exact (ht'_not_t i (i + 4)).symm h
  refine ⟨t'₂, t'₃, t'₄, t'₅, hNt1, hNt2, hNt3, hNt4, hNt5, ?_⟩
  let f : Fin 10 → V := ![t₁, t₂, t₃, t₄, t₅, β, t'₂, t'₃, t'₄, t'₅]
  have hf_val : ∀ k : Fin 10,
      f k = if h : k.1 < 5 then t ⟨k.1, h⟩ else t' ⟨k.1 - 5, by omega⟩ := fun k ↦ by
    fin_cases k <;> rfl
  intro a b hab
  change f a = f b at hab
  rw [hf_val a, hf_val b] at hab
  split_ifs at hab with ha hb hb
  · exact Fin.ext (Fin.mk.inj (ht_inj hab))
  · exact (ht'_not_t ⟨b.1 - 5, by omega⟩ ⟨a.1, ha⟩ hab.symm).elim
  · exact (ht'_not_t ⟨a.1 - 5, by omega⟩ ⟨b.1, hb⟩ hab).elim
  · have hEq : a.1 - 5 = b.1 - 5 := Fin.mk.inj (ht'_inj hab); exact Fin.ext (by omega)

end FiveCycleGeometry

/-! ### 3. Perfect-Matching Extension for Five-Cycle Edge Smoothing -/

section FiveCycleSmoothPM

variable {V : Type*}

/-- Graph isomorphism swapping the two deleted endpoints and two added edges of `edgeReduce`. -/
def edgeReduceIsoSwap (G : SimpleGraph V) (u v a₁ a₂ b₁ b₂ : V) :
    edgeReduce G u v a₁ a₂ b₁ b₂ ≃g edgeReduce G v u b₁ b₂ a₁ a₂ where
  toEquiv := Equiv.subtypeEquivRight fun _ ↦ and_comm
  map_rel_iff' := by
    intro x y; simp only [edgeReduce_adj, Equiv.subtypeEquivRight_apply_coe]; tauto

/-- `edgeReduceIsoSwap` preserves the underlying vertex value. -/
@[simp] lemma edgeReduceIsoSwap_val (G : SimpleGraph V) (u v a₁ a₂ b₁ b₂ : V)
    (x : {z : V // z ≠ u ∧ z ≠ v}) :
    (edgeReduceIsoSwap G u v a₁ a₂ b₁ b₂ x).1 = x.1 := by
  unfold edgeReduceIsoSwap; rfl

/-- Extend a perfect matching `M'` of `edgeReduce G t₃ t₄ t₂ t'₃ t₅ t'₄` containing `t₁ t₂` to a
perfect matching of `G`: add `t₃ t₄` when `t₅ t'₅ ∈ M'`, and otherwise replace `{t₁ t₂, t₅ t'₄}`
with `{t₁ t₅, t₂ t₃, t₄ t'₄}`. -/
noncomputable def fiveCycleSmoothExtendPM (t₁ t₂ t₃ t₄ t₅ t'₄ t'₅ : V)
    (ht₁ : t₁ ≠ t₃ ∧ t₁ ≠ t₄) (ht₂ : t₂ ≠ t₃ ∧ t₂ ≠ t₄)
    (ht₅ : t₅ ≠ t₃ ∧ t₅ ≠ t₄) (ht'₄ : t'₄ ≠ t₃ ∧ t'₄ ≠ t₄)
    (ht'₅ : t'₅ ≠ t₃ ∧ t'₅ ≠ t₄)
    (M' : Set (Sym2 {x : V // x ≠ t₃ ∧ x ≠ t₄})) : Set (Sym2 V) :=
  by
    classical
    exact if s(⟨t₅, ht₅⟩, ⟨t'₅, ht'₅⟩) ∈ M' then
      (Sym2.map Subtype.val '' M') ∪ {s(t₃, t₄)}
    else
      (Sym2.map Subtype.val '' (M' \ {s(⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩), s(⟨t₅, ht₅⟩, ⟨t'₄, ht'₄⟩)})) ∪
        {s(t₁, t₅), s(t₂, t₃), s(t₄, t'₄)}

lemma fiveCycleSmoothExtendPM_of_mem {t₁ t₂ t₃ t₄ t₅ t'₄ t'₅ : V}
    {ht₁ : t₁ ≠ t₃ ∧ t₁ ≠ t₄} {ht₂ : t₂ ≠ t₃ ∧ t₂ ≠ t₄}
    {ht₅ : t₅ ≠ t₃ ∧ t₅ ≠ t₄} {ht'₄ : t'₄ ≠ t₃ ∧ t'₄ ≠ t₄}
    {ht'₅ : t'₅ ≠ t₃ ∧ t'₅ ≠ t₄}
    {M' : Set (Sym2 {x : V // x ≠ t₃ ∧ x ≠ t₄})}
    (hmem : s(⟨t₅, ht₅⟩, ⟨t'₅, ht'₅⟩) ∈ M') :
    fiveCycleSmoothExtendPM t₁ t₂ t₃ t₄ t₅ t'₄ t'₅ ht₁ ht₂ ht₅ ht'₄ ht'₅ M' =
      (Sym2.map Subtype.val '' M') ∪ {s(t₃, t₄)} := by
  simp [fiveCycleSmoothExtendPM, hmem]

lemma fiveCycleSmoothExtendPM_of_notMem {t₁ t₂ t₃ t₄ t₅ t'₄ t'₅ : V}
    {ht₁ : t₁ ≠ t₃ ∧ t₁ ≠ t₄} {ht₂ : t₂ ≠ t₃ ∧ t₂ ≠ t₄}
    {ht₅ : t₅ ≠ t₃ ∧ t₅ ≠ t₄} {ht'₄ : t'₄ ≠ t₃ ∧ t'₄ ≠ t₄}
    {ht'₅ : t'₅ ≠ t₃ ∧ t'₅ ≠ t₄}
    {M' : Set (Sym2 {x : V // x ≠ t₃ ∧ x ≠ t₄})}
    (hnot : s(⟨t₅, ht₅⟩, ⟨t'₅, ht'₅⟩) ∉ M') :
    fiveCycleSmoothExtendPM t₁ t₂ t₃ t₄ t₅ t'₄ t'₅ ht₁ ht₂ ht₅ ht'₄ ht'₅ M' =
      (Sym2.map Subtype.val '' (M' \ {s(⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩), s(⟨t₅, ht₅⟩, ⟨t'₄, ht'₄⟩)})) ∪
        {s(t₁, t₅), s(t₂, t₃), s(t₄, t'₄)} := by
  simp [fiveCycleSmoothExtendPM, hnot]

private lemma six_distinct_three_pairs_unique {a₁ b₁ a₂ b₂ a₃ b₃ : V}
    (hinj : Function.Injective ![a₁, b₁, a₂, b₂, a₃, b₃]) :
    ∀ z ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Set V),
      ∃! w : V, s(z, w) ∈ ({s(a₁, b₁), s(a₂, b₂), s(a₃, b₃)} : Set (Sym2 V)) := by
  let v : Fin 6 → V := ![a₁, b₁, a₂, b₂, a₃, b₃]
  let mate : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
  let P3 : Set (Sym2 V) := {s(a₁, b₁), s(a₂, b₂), s(a₃, b₃)}
  have hmem : ∀ i : Fin 6, s(v i, v (mate i)) ∈ P3 := fun i ↦ by
    fin_cases i <;> simp [v, mate, P3, Sym2.eq_swap]
  have huniq : ∀ (i : Fin 6) (w : V), s(v i, w) ∈ P3 → w = v (mate i) := by
    intro i w hw
    have hpair : ∀ (a b : Fin 6), s(v i, w) = s(v a, v b) →
        (i = a ∧ w = v b) ∨ (i = b ∧ w = v a) := fun a b h ↦
      (Sym2.eq_iff.mp h).elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨hinj h1, h2⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inr ⟨hinj h1, h2⟩)
    simp only [P3, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with h | h | h
    · rcases hpair 0 1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · rcases hpair 2 3 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · rcases hpair 4 5 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨v (mate 0), hmem 0, huniq 0⟩
  · exact ⟨v (mate 1), hmem 1, huniq 1⟩
  · exact ⟨v (mate 2), hmem 2, huniq 2⟩
  · exact ⟨v (mate 3), hmem 3, huniq 3⟩
  · exact ⟨v (mate 4), hmem 4, huniq 4⟩
  · exact ⟨v (mate 5), hmem 5, huniq 5⟩

/-- Perfect-matching extension for smoothing edge `t₃ t₄` of a 5-cycle `(t₁, t₂, t₃, t₄, t₅)` when
`t₁ t₂ ∈ M'`. -/
theorem fiveCycleSmooth_extend_pm {G : SimpleGraph V}
    {t₁ t₂ t₃ t₄ t₅ t'₁ t'₂ t'₃ t'₄ t'₅ α' : V}
    (h23 : G.Adj t₂ t₃) (h34 : G.Adj t₃ t₄) (h51 : G.Adj t₅ t₁)
    (hNt4 : G.neighborSet t₄ = {t₃, t₅, t'₄}) (hNt5 : G.neighborSet t₅ = {t₄, t₁, t'₅})
    (hinj : Function.Injective ![t₁, t₂, t₃, t₄, t₅, t'₁, t'₂, t'₃, t'₄, t'₅])
    {M' : Set (Sym2 {x : V // x ≠ t₃ ∧ x ≠ t₄})}
    (hM' : IsPerfectMatchingSet (edgeReduce G t₃ t₄ t₂ t'₃ t₅ t'₄) M')
    (ht₁ : t₁ ≠ t₃ ∧ t₁ ≠ t₄) (ht₂ : t₂ ≠ t₃ ∧ t₂ ≠ t₄)
    (ht₅ : t₅ ≠ t₃ ∧ t₅ ≠ t₄) (ht'₁ : t'₁ ≠ t₃ ∧ t'₁ ≠ t₄)
    (ht'₃ : t'₃ ≠ t₃ ∧ t'₃ ≠ t₄) (ht'₄ : t'₄ ≠ t₃ ∧ t'₄ ≠ t₄)
    (ht'₅ : t'₅ ≠ t₃ ∧ t'₅ ≠ t₄) (hα' : α' ≠ t₃ ∧ α' ≠ t₄)
    (ht₁₂M' : s(⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩) ∈ M')
    (he'M' : s(⟨t'₁, ht'₁⟩, ⟨α', hα'⟩) ∈ M') :
    let M := fiveCycleSmoothExtendPM t₁ t₂ t₃ t₄ t₅ t'₄ t'₅ ht₁ ht₂ ht₅ ht'₄ ht'₅ M'
    IsPerfectMatchingSet G M ∧ s(t'₁, α') ∈ M ∧
      (∀ g ∈ M', g ≠ s(⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩) → g ≠ s(⟨t₅, ht₅⟩, ⟨t'₄, ht'₄⟩) →
        Sym2.map Subtype.val g ∈ M) ∧
      ((s(t₃, t₄) ∈ M ∧ s(t₅, t'₅) ∈ M) ∨
        (s(t₁, t₅) ∈ M ∧ s(t₂, t₃) ∈ M ∧ s(t₄, t'₄) ∈ M)) := by
  intro M
  have hne : ∀ i j : Fin 10, i ≠ j →
      (![t₁, t₂, t₃, t₄, t₅, t'₁, t'₂, t'₃, t'₄, t'₅] : Fin 10 → V) i ≠
      (![t₁, t₂, t₃, t₄, t₅, t'₁, t'₂, t'₃, t'₄, t'₅] : Fin 10 → V) j := fun i j hij ↦ hinj.ne hij
  have ht₁t'₃ : t₁ ≠ t'₃ := hne 0 7 (by decide)
  have ht₂₅_ne : t₂ ≠ t₅ := hne 1 4 (by decide)
  have ht₃₄_ne : t₃ ≠ t₄ := hne 2 3 (by decide)
  have ht₅t'₃ : t₅ ≠ t'₃ := hne 4 7 (by decide)
  have ht₅t'₄ : t₅ ≠ t'₄ := hne 4 8 (by decide)
  have ht'₁t₁ : t'₁ ≠ t₁ := hne 5 0 (by decide)
  have ht'₁t₂ : t'₁ ≠ t₂ := hne 5 1 (by decide)
  have ht'₁t₅ : t'₁ ≠ t₅ := hne 5 4 (by decide)
  have ht'₁t'₄ : t'₁ ≠ t'₄ := hne 5 8 (by decide)
  have ht'₄t'₅ : t'₄ ≠ t'₅ := hne 8 9 (by decide)
  have h4_4' : G.Adj t₄ t'₄ := by rw [← mem_neighborSet, hNt4]; simp
  have hnot_23' : s(⟨t₂, ht₂⟩, ⟨t'₃, ht'₃⟩) ∉ M' := fun hmem ↦
    ht₁t'₃ (congrArg Subtype.val (hM'.eq_of_mem_left (Sym2.eq_swap ▸ ht₁₂M') hmem))
  have hedge_G_of_ne : ∀ f ∈ M', f ≠ s(⟨t₅, ht₅⟩, ⟨t'₄, ht'₄⟩) →
      Sym2.map Subtype.val f ∈ G.edgeSet := by
    intro f hfM hfne
    have hfE := hM'.1 hfM
    induction f using Sym2.inductionOn with
    | _ x y =>
      rcases hfE with hGxy | ⟨_, hcases⟩
      · exact hGxy
      · exfalso
        rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hnot_23' ((Subtype.ext hx : x = ⟨t₂, ht₂⟩) ▸ (Subtype.ext hy : y = ⟨t'₃, ht'₃⟩) ▸
            hfM)
        · exact hnot_23' ((Subtype.ext hy : y = ⟨t₂, ht₂⟩) ▸ (Subtype.ext hx : x = ⟨t'₃, ht'₃⟩) ▸
            (Sym2.eq_swap ▸ hfM))
        · exact hfne (congrArg₂ (s(·, ·)) (Subtype.ext hx) (Subtype.ext hy))
        · exact hfne (Sym2.eq_swap.trans (congrArg₂ (s(·, ·)) (Subtype.ext hy) (Subtype.ext hx)))
  by_cases h55' : s(⟨t₅, ht₅⟩, ⟨t'₅, ht'₅⟩) ∈ M'
  · have hM_eq : M = (Sym2.map Subtype.val '' M') ∪ {s(t₃, t₄)} :=
      fiveCycleSmoothExtendPM_of_mem h55'
    have hnot_54' : s(⟨t₅, ht₅⟩, ⟨t'₄, ht'₄⟩) ∉ M' := fun hmem ↦
      ht'₄t'₅ (congrArg Subtype.val (hM'.eq_of_mem_left hmem h55'))
    have hPM : IsPerfectMatchingSet G M := by
      rw [hM_eq, ← Set.sdiff_empty (s := M')]
      refine isPerfectMatchingSet_surgery hM' {t₃, t₄} (fun x hx ↦ ?_) ∅ (Set.empty_subset _)
        (fun x ↦ ?_) (fun f hf ↦ hedge_G_of_ne f hf.1 fun heq ↦ hnot_54' (heq ▸ hf.1))
        {s(t₃, t₄)} (fun e he ↦ by simp only [Set.mem_singleton_iff] at he; rw [he]; exact h34)
        (fun e he z hz ↦ by
          simp only [Set.mem_singleton_iff] at he; rw [he, Sym2.mem_iff] at hz; simpa using hz)
        (fun z hz ↦ ?_)
      · by_contra h; push Not at hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
        exact h.2 (hx h.1)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          exists_false, iff_false, not_or]
        exact x.2
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · refine ⟨t₄, rfl, fun w hw ↦ ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hw
          exact hw.elim (fun h ↦ h.2) (fun h ↦ (ht₃₄_ne h.1).elim)
        · refine ⟨t₃, Sym2.eq_swap, fun w hw ↦ ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hw
          exact hw.elim (fun h ↦ (ht₃₄_ne h.1.symm).elim) (fun h ↦ h.2)
    refine ⟨hPM, ?_, fun g hg _ _ ↦ ?_, Or.inl ⟨?_, ?_⟩⟩
    · rw [hM_eq]; exact Or.inl ⟨s(⟨t'₁, ht'₁⟩, ⟨α', hα'⟩), he'M', rfl⟩
    · rw [hM_eq]; exact Or.inl ⟨g, hg, rfl⟩
    · rw [hM_eq]; exact Or.inr rfl
    · rw [hM_eq]; exact Or.inl ⟨s(⟨t₅, ht₅⟩, ⟨t'₅, ht'₅⟩), h55', rfl⟩
  · have hM_eq : M = (Sym2.map Subtype.val ''
        (M' \ {s(⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩), s(⟨t₅, ht₅⟩, ⟨t'₄, ht'₄⟩)})) ∪
        {s(t₁, t₅), s(t₂, t₃), s(t₄, t'₄)} :=
      fiveCycleSmoothExtendPM_of_notMem h55'
    have h54'_M' : s(⟨t₅, ht₅⟩, ⟨t'₄, ht'₄⟩) ∈ M' := by
      obtain ⟨w, hwM, _⟩ := hM'.2 ⟨t₅, ht₅⟩
      have hw_val : w.1 = t'₄ := by
        rcases hM'.1 hwM with hG5w | ⟨_, hcases⟩
        · have hmem : w.1 ∈ ({t₄, t₁, t'₅} : Set V) := by rw [← hNt5]; exact hG5w
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with hw4 | hw1 | hw5'
          · exact (w.2.2 hw4).elim
          · exfalso
            have h1 : s(⟨t₁, ht₁⟩, ⟨t₅, ht₅⟩) ∈ M' :=
              (Subtype.ext hw1 : w = ⟨t₁, ht₁⟩) ▸ (Sym2.eq_swap ▸ hwM)
            exact ht₂₅_ne (congrArg Subtype.val (hM'.eq_of_mem_left ht₁₂M' h1))
          · exact (h55' ((Subtype.ext hw5' : w = ⟨t'₅, ht'₅⟩) ▸ hwM)).elim
        · rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact (ht₂₅_ne h1.symm).elim
          · exact (ht₅t'₃ h1).elim
          · exact h2
          · exact (ht₅t'₄ h1).elim
      exact (Subtype.ext hw_val : w = ⟨t'₄, ht'₄⟩) ▸ hwM
    let R : Set (Sym2 {x : V // x ≠ t₃ ∧ x ≠ t₄}) :=
      {s(⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩), s(⟨t₅, ht₅⟩, ⟨t'₄, ht'₄⟩)}
    let B : Set V := {t₁, t₅, t₂, t₃, t₄, t'₄}
    let A : Set (Sym2 V) := {s(t₁, t₅), s(t₂, t₃), s(t₄, t'₄)}
    have hinj6 : Function.Injective ![t₁, t₅, t₂, t₃, t₄, t'₄] := by
      let σ : Fin 6 → Fin 10 := ![0, 4, 1, 2, 3, 8]
      have hσ : Function.Injective σ := by decide
      have heq : ![t₁, t₅, t₂, t₃, t₄, t'₄] =
          ![t₁, t₂, t₃, t₄, t₅, t'₁, t'₂, t'₃, t'₄, t'₅] ∘ σ := by ext i; fin_cases i <;> rfl
      rw [heq]; exact hinj.comp hσ
    have hPM : IsPerfectMatchingSet G M := by
      rw [hM_eq]
      refine isPerfectMatchingSet_surgery hM' B (fun x hx ↦ ?_) R (fun e he ↦ ?_)
        (fun x ↦ ?_) (fun f hf ↦ hedge_G_of_ne f hf.1 fun h ↦ hf.2 (Or.inr h))
        A (fun e he ↦ ?_) (fun e he z hz ↦ ?_) (six_distinct_three_pairs_unique hinj6)
      · by_contra h; push Not at hx
        simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
        exact h.2.2.2.2.1 (hx h.2.2.2.1)
      · rcases he with rfl | rfl
        · exact ht₁₂M'
        · exact h54'_M'
      · simp only [B, R, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
        · rcases hx with h | h | h | h | h | h
          · exact ⟨⟨t₂, ht₂⟩, Or.inl ((Subtype.ext h : x = ⟨t₁, ht₁⟩) ▸ rfl)⟩
          · exact ⟨⟨t'₄, ht'₄⟩, Or.inr ((Subtype.ext h : x = ⟨t₅, ht₅⟩) ▸ rfl)⟩
          · exact ⟨⟨t₁, ht₁⟩, Or.inl ((Subtype.ext h : x = ⟨t₂, ht₂⟩) ▸ Sym2.eq_swap)⟩
          · exact (x.2.1 h).elim
          · exact (x.2.2 h).elim
          · exact ⟨⟨t₅, ht₅⟩, Or.inr ((Subtype.ext h : x = ⟨t'₄, ht'₄⟩) ▸ Sym2.eq_swap)⟩
        · rcases hy with hy | hy
          · rcases Sym2.eq_iff.mp hy with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inl (congrArg Subtype.val h1)
            · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h1)))
          · rcases Sym2.eq_iff.mp hy with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inr (Or.inl (congrArg Subtype.val h1))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg Subtype.val h1)))))
      · simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at he
        rcases he with rfl | rfl | rfl
        · exact h51.symm
        · exact h23
        · exact h4_4'
      · simp only [A, B, Set.mem_insert_iff, Set.mem_singleton_iff] at he ⊢
        rcases he with rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
    have he'_notR : s(⟨t'₁, ht'₁⟩, ⟨α', hα'⟩) ∉ R := by
      rintro (heq | heq)
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ht'₁t₁ (congrArg Subtype.val h1)
        · exact ht'₁t₂ (congrArg Subtype.val h1)
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ht'₁t₅ (congrArg Subtype.val h1)
        · exact ht'₁t'₄ (congrArg Subtype.val h1)
    refine ⟨hPM, ?_, fun g hg hg12 hg54 ↦ ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
    · rw [hM_eq]; exact Or.inl ⟨s(⟨t'₁, ht'₁⟩, ⟨α', hα'⟩), ⟨he'M', he'_notR⟩, rfl⟩
    · rw [hM_eq]; exact Or.inl ⟨g, ⟨hg, fun hR ↦ hR.elim hg12 hg54⟩, rfl⟩
    · rw [hM_eq]; exact Or.inr (Or.inl rfl)
    · rw [hM_eq]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [hM_eq]; exact Or.inr (Or.inr (Or.inr rfl))

/-- Symmetric perfect-matching extension for smoothing edge `t₃ t₄` of a 5-cycle
`(t₁, t₂, t₃, t₄, t₅)`: any perfect matching `M'` of `edgeReduce G t₃ t₄ t₂ t'₃ t₅ t'₄`
containing `s(t'₁, α')` matches `t₁` either to `t₂` or to `t₅`, and extends to a perfect
matching `M` of `G` containing `s(t'₁, α')` on the corresponding side. -/
theorem fiveCycleSmooth_extend_pm_either {G : SimpleGraph V}
    {t₁ t₂ t₃ t₄ t₅ t'₁ t'₂ t'₃ t'₄ t'₅ α' : V}
    (h12 : G.Adj t₁ t₂) (h23 : G.Adj t₂ t₃) (h34 : G.Adj t₃ t₄)
    (h45 : G.Adj t₄ t₅) (h51 : G.Adj t₅ t₁)
    (hNt1 : G.neighborSet t₁ = {t₂, t₅, t'₁})
    (hNt2 : G.neighborSet t₂ = {t₁, t₃, t'₂})
    (hNt3 : G.neighborSet t₃ = {t₄, t₂, t'₃})
    (hNt4 : G.neighborSet t₄ = {t₃, t₅, t'₄})
    (hNt5 : G.neighborSet t₅ = {t₄, t₁, t'₅})
    (hinj : Function.Injective ![t₁, t₂, t₃, t₄, t₅, t'₁, t'₂, t'₃, t'₄, t'₅])
    (hα'_ne_t1 : α' ≠ t₁)
    {M' : Set (Sym2 {x : V // x ≠ t₃ ∧ x ≠ t₄})}
    (hM' : IsPerfectMatchingSet (edgeReduce G t₃ t₄ t₂ t'₃ t₅ t'₄) M')
    (ht₁ : t₁ ≠ t₃ ∧ t₁ ≠ t₄) (ht₂ : t₂ ≠ t₃ ∧ t₂ ≠ t₄)
    (ht₅ : t₅ ≠ t₃ ∧ t₅ ≠ t₄) (ht'₁ : t'₁ ≠ t₃ ∧ t'₁ ≠ t₄)
    (ht'₂ : t'₂ ≠ t₃ ∧ t'₂ ≠ t₄) (ht'₃ : t'₃ ≠ t₃ ∧ t'₃ ≠ t₄)
    (ht'₄ : t'₄ ≠ t₃ ∧ t'₄ ≠ t₄) (ht'₅ : t'₅ ≠ t₃ ∧ t'₅ ≠ t₄)
    (hα' : α' ≠ t₃ ∧ α' ≠ t₄)
    (he'M' : s(⟨t'₁, ht'₁⟩, ⟨α', hα'⟩) ∈ M') :
    (s(⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩) ∈ M' ∧ ∃ M : Set (Sym2 V),
      IsPerfectMatchingSet G M ∧ s(t'₁, α') ∈ M ∧
      (∀ g ∈ M', Sym2.map Subtype.val g ≠ s(t₁, t₂) →
        Sym2.map Subtype.val g ≠ s(t₅, t'₄) → Sym2.map Subtype.val g ∈ M) ∧
      ((s(t₃, t₄) ∈ M ∧ s(t₅, t'₅) ∈ M) ∨
        (s(t₁, t₅) ∈ M ∧ s(t₂, t₃) ∈ M ∧ s(t₄, t'₄) ∈ M))) ∨
    (s(⟨t₁, ht₁⟩, ⟨t₅, ht₅⟩) ∈ M' ∧ ∃ M : Set (Sym2 V),
      IsPerfectMatchingSet G M ∧ s(t'₁, α') ∈ M ∧
      (∀ g ∈ M', Sym2.map Subtype.val g ≠ s(t₁, t₅) →
        Sym2.map Subtype.val g ≠ s(t₂, t'₃) → Sym2.map Subtype.val g ∈ M) ∧
      ((s(t₃, t₄) ∈ M ∧ s(t₂, t'₂) ∈ M) ∨
        (s(t₁, t₂) ∈ M ∧ s(t₅, t₄) ∈ M ∧ s(t₃, t'₃) ∈ M))) := by
  have ht₁_match : s(⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩) ∈ M' ∨ s(⟨t₁, ht₁⟩, ⟨t₅, ht₅⟩) ∈ M' := by
    obtain ⟨w, hwM, _⟩ := hM'.2 ⟨t₁, ht₁⟩
    rcases hM'.1 hwM with hG1w | ⟨_, hcases⟩
    · have hmem : w.1 ∈ ({t₂, t₅, t'₁} : Set V) := by rw [← hNt1]; exact hG1w
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with hw2 | hw5 | hw1'
      · exact Or.inl ((Subtype.ext hw2 : w = ⟨t₂, ht₂⟩) ▸ hwM)
      · exact Or.inr ((Subtype.ext hw5 : w = ⟨t₅, ht₅⟩) ▸ hwM)
      · exfalso
        have h1 : s(⟨t'₁, ht'₁⟩, ⟨t₁, ht₁⟩) ∈ M' :=
          (Subtype.ext hw1' : w = ⟨t'₁, ht'₁⟩) ▸ (Sym2.eq_swap ▸ hwM)
        exact hα'_ne_t1 (congrArg Subtype.val (hM'.eq_of_mem_left he'M' h1))
    · exfalso
      rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hinj.ne (by decide : (0 : Fin 10) ≠ 1) h1
      · exact hinj.ne (by decide : (0 : Fin 10) ≠ 7) h1
      · exact hinj.ne (by decide : (0 : Fin 10) ≠ 4) h1
      · exact hinj.ne (by decide : (0 : Fin 10) ≠ 8) h1
  rcases ht₁_match with h12M' | h15M'
  · left
    obtain ⟨hPM, heM, hkeep, hnew⟩ := fiveCycleSmooth_extend_pm h23 h34 h51 hNt4 hNt5 hinj
      hM' ht₁ ht₂ ht₅ ht'₁ ht'₃ ht'₄ ht'₅ hα' h12M' he'M'
    refine ⟨h12M', _, hPM, heM, fun g hg hne12 hne54 ↦ hkeep g hg
      (fun h ↦ hne12 (by rw [h]; rfl)) (fun h ↦ hne54 (by rw [h]; rfl)), hnew⟩
  · right
    let eIso := edgeReduceIsoSwap G t₃ t₄ t₂ t'₃ t₅ t'₄
    let M'' : Set (Sym2 {x : V // x ≠ t₄ ∧ x ≠ t₃}) := Sym2.map eIso '' M'
    have hM'' : IsPerfectMatchingSet (edgeReduce G t₄ t₃ t₅ t'₄ t₂ t'₃) M'' := by
      refine ⟨?_, fun y ↦ ?_⟩
      · rintro _ ⟨f, hf, rfl⟩
        induction f using Sym2.inductionOn with
        | _ a b => exact eIso.map_adj_iff.mpr (hM'.1 hf)
      · obtain ⟨w, hwM, hw_uniq⟩ := hM'.2 (eIso.symm y)
        refine ⟨eIso w, ⟨s(eIso.symm y, w), hwM, by simp⟩, fun z hz ↦ ?_⟩
        obtain ⟨f, hfM, hfz⟩ := hz
        induction f using Sym2.inductionOn with
        | _ a b =>
          have h1 : s(eIso a, eIso b) = s(y, z) := hfz
          rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have ha' : a = eIso.symm y := by rw [← ha, eIso.symm_apply_apply]
            exact hb ▸ congrArg eIso (hw_uniq b (ha' ▸ hfM))
          · have hb' : b = eIso.symm y := by rw [← hb, eIso.symm_apply_apply]
            have hfM' : s(b, a) ∈ M' := Sym2.eq_swap ▸ hfM
            exact ha ▸ congrArg eIso (hw_uniq a (hb' ▸ hfM'))
    have hinj' : Function.Injective ![t₁, t₅, t₄, t₃, t₂, t'₁, t'₅, t'₄, t'₃, t'₂] := by
      let σ : Fin 10 → Fin 10 := ![0, 4, 3, 2, 1, 5, 9, 8, 7, 6]
      have hσ : Function.Injective σ := by decide
      have heq : ![t₁, t₅, t₄, t₃, t₂, t'₁, t'₅, t'₄, t'₃, t'₂] =
          ![t₁, t₂, t₃, t₄, t₅, t'₁, t'₂, t'₃, t'₄, t'₅] ∘ σ := by ext i; fin_cases i <;> rfl
      rw [heq]; exact hinj.comp hσ
    have hNt2' : G.neighborSet t₂ = {t₃, t₁, t'₂} := by rw [hNt2]; ext x; simp; tauto
    have h15M'' : s(⟨t₁, ht₁.symm⟩, ⟨t₅, ht₅.symm⟩) ∈ M'' :=
      ⟨s(⟨t₁, ht₁⟩, ⟨t₅, ht₅⟩), h15M', by
        exact congrArg₂ (s(·, ·)) (Subtype.ext (edgeReduceIsoSwap_val ..))
          (Subtype.ext (edgeReduceIsoSwap_val ..))⟩
    have he'M'' : s(⟨t'₁, ht'₁.symm⟩, ⟨α', hα'.symm⟩) ∈ M'' :=
      ⟨s(⟨t'₁, ht'₁⟩, ⟨α', hα'⟩), he'M', by
        exact congrArg₂ (s(·, ·)) (Subtype.ext (edgeReduceIsoSwap_val ..))
          (Subtype.ext (edgeReduceIsoSwap_val ..))⟩
    obtain ⟨hPM, heM, hkeep, hnew⟩ := fiveCycleSmooth_extend_pm h45.symm h34.symm h12.symm
      hNt3 hNt2' hinj' hM'' ht₁.symm ht₅.symm ht₂.symm ht'₁.symm ht'₄.symm ht'₃.symm ht'₂.symm
      hα'.symm h15M'' he'M''
    refine ⟨h15M', _, hPM, heM, fun g hg hne15 hne23' ↦ ?_, ?_⟩
    · have hg'' : Sym2.map eIso g ∈ M'' := ⟨g, hg, rfl⟩
      have hval_eq : Sym2.map Subtype.val (Sym2.map eIso g) = Sym2.map Subtype.val g := by
        induction g using Sym2.inductionOn with
        | _ a b => simp [eIso]
      have hres := hkeep (Sym2.map eIso g) hg''
        (fun h ↦ hne15 (hval_eq.symm.trans (by rw [h]; rfl)))
        (fun h ↦ hne23' (hval_eq.symm.trans (by rw [h]; rfl)))
      exact hval_eq ▸ hres
    · rcases hnew with ⟨h43, h22'⟩ | ⟨h12M, h54M, h33'M⟩
      · exact Or.inl ⟨Sym2.eq_swap ▸ h43, h22'⟩
      · exact Or.inr ⟨h12M, h54M, h33'M⟩

end FiveCycleSmoothPM

/-! ### 4. Cycle Surgery Lemmas for Vertex Smoothing and Path Replacement -/

section SmoothCycleSurgery

variable {V : Type*}

private lemma cycle_other_neighbor_unique {G : SimpleGraph V} {C : SimpleCycle G}
    {u a b c : V} (hab : a ≠ b) (hca : c ≠ a)
    (hua : s(u, a) ∈ C.edges) (hub : s(u, b) ∈ C.edges) (huc : s(u, c) ∈ C.edges) : c = b := by
  classical
  have hu_mem : u ∈ cycleVerts C := ⟨s(u, a), hua, Sym2.mem_mk_left u a⟩
  have hinc := C.card_edges_incident_of_mem hu_mem
  have hua_ne : u ≠ a := (C.edges_subset_edgeSet hua).ne
  have hub_ne : u ≠ b := (C.edges_subset_edgeSet hub).ne
  have hne_pair : s(u, a) ≠ s(u, b) := fun h ↦
    (Sym2.eq_iff.mp h).elim (fun h1 ↦ hab h1.2) (fun h1 ↦ hub_ne h1.1)
  have hpair : ({s(u, a), s(u, b)} : Finset (Sym2 V)) = C.edges.filter (fun e ↦ u ∈ e) := by
    refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) (by rw [hinc, Finset.card_pair hne_pair])
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hua, Sym2.mem_mk_left u a⟩
    · exact Finset.mem_filter.mpr ⟨hub, Sym2.mem_mk_left u b⟩
  have hmem : s(u, c) ∈ ({s(u, a), s(u, b)} : Finset (Sym2 V)) := by
    rw [hpair, Finset.mem_filter]; exact ⟨huc, Sym2.mem_mk_left u c⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | h2
  · exact (Sym2.eq_iff.mp h1).elim (fun h ↦ (hca h.2).elim) (fun h ↦ (hua_ne h.1).elim)
  · exact (Sym2.eq_iff.mp h2).elim (fun h ↦ h.2) (fun h ↦ (hub_ne h.1).elim)

/-- Smooth a single vertex `u` (with cycle neighbors `a` and `b`) out of a simple cycle `C` of
length at least 4, replacing the 2-edge path `a - u - b` by the edge `ab` in a graph `H` on
`{x // P x}`. -/
theorem cycle_smooth_vertex {G : SimpleGraph V} {C : SimpleCycle G} (hC4 : 4 ≤ C.length)
    {u a b : V} (hab : a ≠ b) (hua : s(u, a) ∈ C.edges) (hub : s(u, b) ∈ C.edges)
    {P : V → Prop} {H : SimpleGraph {x : V // P x}}
    (hPu : ¬ P u) (hPa : P a) (hPb : P b) (havoid : ∀ x ∈ cycleVerts C, x ≠ u → P x)
    (hsub : ∀ x y : {x : V // P x}, G.Adj x.1 y.1 → H.Adj x y)
    (hHab : H.Adj ⟨a, hPa⟩ ⟨b, hPb⟩) :
    ∃ C' : SimpleCycle H,
      (∀ x : {x : V // P x}, x ∈ cycleVerts C' ↔ x.1 ∈ cycleVerts C) ∧
      (∀ g ∈ C'.edges, Sym2.map Subtype.val g ∈ C.edges ∨ Sym2.map Subtype.val g = s(a, b)) ∧
      (∀ e ∈ C.edges, u ∉ e → ∃ g ∈ C'.edges, Sym2.map Subtype.val g = e) ∧
      C'.length + 1 = C.length := by
  classical
  obtain ⟨c, hc, hub_adj, rest, hc_eq, hCc⟩ := walk_cycle_orient_first_edge hub
  have hclen : c.length = C.length := by
    have := SimpleCycle.length_ofWalk c hc; rw [hCc] at this; exact this.symm
  have hrest_len : 3 ≤ rest.length := by
    have : c.length = rest.length + 1 := by rw [hc_eq]; simp
    omega
  cases hrev : rest.reverse with
  | nil =>
    have := congrArg Walk.length hrev
    rw [Walk.length_reverse, Walk.length_nil] at this; omega
  | @cons _ a₁ _ hua₁ qrev =>
    have hrest_eq : rest = qrev.reverse.concat hua₁.symm := by
      have := congrArg Walk.reverse hrev
      rw [Walk.reverse_reverse, Walk.reverse_cons] at this; exact this
    have ha₁_eq : a₁ = a := by
      have hua₁C : s(u, a₁) ∈ C.edges := by
        rw [← hCc, SimpleCycle.mem_edges_ofWalk_iff, hc_eq, hrest_eq]
        simp [Walk.edges_concat, Sym2.eq_swap]
      have ha₁_ne_b : a₁ ≠ b := fun heq ↦ by
        have hnd := hc.support_nodup
        rw [hc_eq, hrest_eq] at hnd
        simp only [Walk.support_cons, Walk.support_concat, List.tail_cons] at hnd
        have h1 : (qrev.reverse.support ++ [u]).Nodup := hnd
        have hqlen : 2 ≤ qrev.reverse.length := by
          have := congrArg Walk.length hrest_eq; rw [Walk.length_concat] at this; omega
        cases hq : qrev.reverse with
        | nil => simp [hq] at hqlen
        | @cons _ m _ hbm q₂ =>
          rw [hq, Walk.support_cons, List.cons_append, List.nodup_cons] at h1
          exact h1.1 (List.mem_append_left _ (heq ▸ q₂.end_mem_support))
      exact cycle_other_neighbor_unique hab.symm ha₁_ne_b hub hua hua₁C
    subst a₁
    let p : G.Walk b a := qrev.reverse
    have hp_len : 2 ≤ p.length := by
      have := congrArg Walk.length hrest_eq
      rw [Walk.length_concat] at this; change 2 ≤ qrev.reverse.length; omega
    have htail_eq : c.support.tail = p.support ++ [u] := by
      rw [hc_eq, hrest_eq]; simp [p, Walk.support_concat]
    have hnd_tail : (p.support ++ [u]).Nodup := htail_eq ▸ hc.support_nodup
    rw [List.nodup_append] at hnd_tail
    have hc_edges : c.edges = s(u, b) :: (p.edges ++ [s(a, u)]) := by
      rw [hc_eq, hrest_eq]; simp [p, Walk.edges_concat]
    have hp_in_C : ∀ z ∈ p.support, z ∈ cycleVerts C := fun z hz ↦ by
      rw [← hCc]
      rcases walk_mem_support_eq_start_or_incident p hz with hzb | ⟨e, he, hze⟩
      · exact ⟨s(u, b), by rw [SimpleCycle.mem_edges_ofWalk_iff, hc_edges]; simp,
          hzb ▸ Sym2.mem_mk_right _ _⟩
      · exact ⟨e, by rw [SimpleCycle.mem_edges_ofWalk_iff, hc_edges]; simp [he], hze⟩
    have hp_P : ∀ z ∈ p.support, P z := fun z hz ↦
      havoid z (hp_in_C z hz) fun hzu ↦ hnd_tail.2.2 z hz u (List.mem_singleton.mpr rfl) hzu
    let p' := liftWalkSubtype (H := H) hsub p hPb hPa hp_P
    let w' : H.Walk ⟨a, hPa⟩ ⟨a, hPa⟩ := Walk.cons hHab p'
    have hw'_supp_map : w'.support.tail.map Subtype.val = p.support := by
      simpa [w', p'] using support_liftWalkSubtype (H := H) hsub p hPb hPa hp_P
    have hw'_nd : w'.support.tail.Nodup :=
      List.Nodup.of_map Subtype.val (hw'_supp_map ▸ hnd_tail.1)
    have hp'_edges : p'.edges.map (Sym2.map Subtype.val) = p.edges :=
      edges_liftWalkSubtype (H := H) hsub p hPb hPa hp_P
    have hp'_len : p'.length = p.length := by
      have := congrArg List.length hp'_edges; simpa [Walk.length_edges] using this
    have hw'_cyc : w'.IsCycle :=
      isCycle_of_tail_nodup_three_le hw'_nd (by simp [w', hp'_len]; omega)
    let C' : SimpleCycle H := SimpleCycle.ofWalk w' hw'_cyc
    refine ⟨C', fun x ↦ ?_, fun g hg ↦ ?_, fun e he hue ↦ ?_, ?_⟩
    · have hx_C : x.1 ∈ cycleVerts C ↔ x.1 ∈ p.support := by
        refine ⟨fun h ↦ ?_, hp_in_C x.1⟩
        rw [← hCc] at h; obtain ⟨e, he, hxe⟩ := h
        rw [SimpleCycle.mem_edges_ofWalk_iff, hc_edges] at he
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
        rcases he with rfl | hep | rfl
        · exact (Sym2.mem_iff.mp hxe).elim (fun h1 ↦ (hPu (h1 ▸ x.2)).elim)
            (fun h1 ↦ h1 ▸ p.start_mem_support)
        · induction e using Sym2.inductionOn with
          | _ y₁ y₂ =>
            exact (Sym2.mem_iff.mp hxe).elim
              (fun h1 ↦ h1 ▸ p.fst_mem_support_of_mem_edges hep)
              (fun h1 ↦ h1 ▸ p.snd_mem_support_of_mem_edges hep)
        · exact (Sym2.mem_iff.mp hxe).elim (fun h1 ↦ h1 ▸ p.end_mem_support)
            (fun h1 ↦ (hPu (h1 ▸ x.2)).elim)
      have hx_C' : x ∈ cycleVerts C' ↔ x.1 ∈ p.support := by
        constructor
        · rintro ⟨g, hg, hxg⟩
          rw [SimpleCycle.mem_edges_ofWalk_iff] at hg
          simp only [w', Walk.edges_cons, List.mem_cons] at hg
          rcases hg with rfl | hgp'
          · exact (Sym2.mem_iff.mp hxg).elim (fun h1 ↦ h1 ▸ p.end_mem_support)
              (fun h1 ↦ h1 ▸ p.start_mem_support)
          · have hmap : Sym2.map Subtype.val g ∈ p.edges :=
              hp'_edges ▸ List.mem_map_of_mem hgp'
            induction g using Sym2.inductionOn with
            | _ y₁ y₂ =>
              exact (Sym2.mem_iff.mp hxg).elim
                (fun h1 ↦ h1 ▸ p.fst_mem_support_of_mem_edges hmap)
                (fun h1 ↦ h1 ▸ p.snd_mem_support_of_mem_edges hmap)
        · intro hxp
          obtain ⟨y, hy, hyx⟩ := List.mem_map.mp (hw'_supp_map.symm ▸ hxp : x.1 ∈ p'.support.map _)
          rcases walk_mem_support_eq_start_or_incident p' (Subtype.ext hyx ▸ hy) with
            hxb | ⟨g, hg, hxg⟩
          · exact ⟨s(⟨a, hPa⟩, ⟨b, hPb⟩), by simp [C', w'], hxb ▸ Sym2.mem_mk_right _ _⟩
          · exact ⟨g, by simp [C', w', hg], hxg⟩
      exact hx_C'.trans hx_C.symm
    · rw [SimpleCycle.mem_edges_ofWalk_iff] at hg
      simp only [w', Walk.edges_cons, List.mem_cons] at hg
      rcases hg with rfl | hgp'
      · exact Or.inr rfl
      · left; rw [← hCc, SimpleCycle.mem_edges_ofWalk_iff, hc_edges]
        have hmem : Sym2.map Subtype.val g ∈ p.edges := hp'_edges ▸ List.mem_map_of_mem hgp'
        simp [hmem]
    · rw [← hCc, SimpleCycle.mem_edges_ofWalk_iff, hc_edges] at he
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
      rcases he with rfl | hep | rfl
      · exact (hue (Sym2.mem_mk_left u b)).elim
      · obtain ⟨g, hgp', hge⟩ := List.mem_map.mp (hp'_edges.symm ▸ hep)
        exact ⟨g, by simp [C', w', hgp'], hge⟩
      · exact (hue (Sym2.mem_mk_right a u)).elim
    · have hlenC' : C'.length = w'.length := SimpleCycle.length_ofWalk w' hw'_cyc
      have hlen_p : p.length + 2 = C.length := by
        have h1 : c.length = rest.length + 1 := by rw [hc_eq]; simp
        have h2 : rest.length = p.length + 1 := by
          have := congrArg Walk.length hrest_eq; rw [Walk.length_concat] at this; exact this
        omega
      have hlen_w' : w'.length = p.length + 1 := by simp [w', hp'_len]
      omega

/-- Replace the 3-edge subpath `t₂ - t₃ - t₄ - t₅` of a simple cycle `C` (avoiding `t₁`) by the
2-edge path `t₂ - t₁ - t₅` in a graph `H` on `{x // P x}` excluding `t₃, t₄`. -/
theorem cycle_replace_three_path_by_two {G : SimpleGraph V} {C : SimpleCycle G}
    {t₁ t₂ t₃ t₄ t₅ : V} (ht24 : t₂ ≠ t₄) (ht35 : t₃ ≠ t₅) (ht25 : t₂ ≠ t₅)
    (ht₁_not : t₁ ∉ cycleVerts C)
    (h23C : s(t₂, t₃) ∈ C.edges) (h34C : s(t₃, t₄) ∈ C.edges) (h45C : s(t₄, t₅) ∈ C.edges)
    {P : V → Prop} {H : SimpleGraph {x : V // P x}}
    (hPt₃ : ¬ P t₃) (hPt₄ : ¬ P t₄) (hPt₁ : P t₁) (hPt₂ : P t₂) (hPt₅ : P t₅)
    (havoid : ∀ x ∈ cycleVerts C, x ≠ t₃ → x ≠ t₄ → P x)
    (hsub : ∀ x y : {x : V // P x}, G.Adj x.1 y.1 → H.Adj x y)
    (hH21 : H.Adj ⟨t₂, hPt₂⟩ ⟨t₁, hPt₁⟩) (hH15 : H.Adj ⟨t₁, hPt₁⟩ ⟨t₅, hPt₅⟩) :
    ∃ C' : SimpleCycle H,
      (∀ x : {x : V // P x}, x ∈ cycleVerts C' ↔ x.1 = t₁ ∨ x.1 ∈ cycleVerts C) ∧
      (∀ g ∈ C'.edges, Sym2.map Subtype.val g ∈ C.edges ∨
        Sym2.map Subtype.val g = s(t₁, t₂) ∨ Sym2.map Subtype.val g = s(t₁, t₅)) := by
  classical
  obtain ⟨c, hc, h34_adj, rest, hc_eq, hCc⟩ := walk_cycle_orient_first_edge h34C
  cases rest with
  | nil => exact (h34_adj.ne rfl).elim
  | @cons _ b₁ _ h4b rest₁ =>
    have hc_nd := hc.support_nodup; rw [hc_eq] at hc_nd
    have hb₁_eq : b₁ = t₅ := by
      have h4bC : s(t₄, b₁) ∈ C.edges := by
        rw [← hCc, SimpleCycle.mem_edges_ofWalk_iff, hc_eq]; simp
      have h4b_ne3 : b₁ ≠ t₃ := fun heq ↦ by
        have htr := hc.isTrail; rw [hc_eq, Walk.isTrail_cons] at htr
        exact htr.2 (by simp [heq, Sym2.eq_swap])
      exact cycle_other_neighbor_unique ht35 h4b_ne3 (Sym2.eq_swap ▸ h34C) h45C h4bC
    subst b₁
    cases hrev : rest₁.reverse with
    | nil =>
      have := congrArg Walk.length hrev
      have hlen1 : rest₁.length = 0 := by rw [Walk.length_reverse] at this; exact this
      exact (ht35 (Walk.eq_of_length_eq_zero hlen1).symm).elim
    | @cons _ a₁ _ h3a qrev =>
      have hrest₁_eq : rest₁ = qrev.reverse.concat h3a.symm := by
        have := congrArg Walk.reverse hrev
        rw [Walk.reverse_reverse, Walk.reverse_cons] at this; exact this
      have ha₁_eq : a₁ = t₂ := by
        have h3aC : s(t₃, a₁) ∈ C.edges := by
          rw [← hCc, SimpleCycle.mem_edges_ofWalk_iff, hc_eq, hrest₁_eq]
          simp [Walk.edges_concat, Sym2.eq_swap]
        have ha₁_ne4 : a₁ ≠ t₄ := fun heq ↦ by
          have hnd4 : t₄ ∉ rest₁.support := by
            simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hc_nd
            exact hc_nd.1
          rw [hrest₁_eq, Walk.support_concat] at hnd4
          exact hnd4 (List.mem_append_left _ (heq ▸ qrev.reverse.end_mem_support))
        exact cycle_other_neighbor_unique ht24.symm ha₁_ne4 h34C (Sym2.eq_swap ▸ h23C) h3aC
      subst a₁
      let p : G.Walk t₅ t₂ := qrev.reverse
      have hp_len : 1 ≤ p.length := by
        by_contra h0
        exact ht25 (Walk.eq_of_length_eq_zero (by omega : p.length = 0)).symm
      have htail_eq : c.support.tail = t₄ :: (p.support ++ [t₃]) := by
        rw [hc_eq, hrest₁_eq]; simp [p, Walk.support_concat]
      have hnd_tail : (t₄ :: (p.support ++ [t₃])).Nodup := htail_eq ▸ hc.support_nodup
      rw [List.nodup_cons, List.nodup_append] at hnd_tail
      have hc_edges : c.edges = s(t₃, t₄) :: s(t₄, t₅) :: (p.edges ++ [s(t₂, t₃)]) := by
        rw [hc_eq, hrest₁_eq]; simp [p, Walk.edges_concat]
      have hp_in_C : ∀ z ∈ p.support, z ∈ cycleVerts C := fun z hz ↦ by
        rw [← hCc]
        rcases walk_mem_support_eq_start_or_incident p hz with hz5 | ⟨e, he, hze⟩
        · exact ⟨s(t₄, t₅), by rw [SimpleCycle.mem_edges_ofWalk_iff, hc_edges]; simp,
            hz5 ▸ Sym2.mem_mk_right _ _⟩
        · exact ⟨e, by rw [SimpleCycle.mem_edges_ofWalk_iff, hc_edges]; simp [he], hze⟩
      have hp_P : ∀ z ∈ p.support, P z := fun z hz ↦
        havoid z (hp_in_C z hz)
          (fun hz3 ↦ hnd_tail.2.2.2 z hz t₃ (List.mem_singleton.mpr rfl) hz3)
          (fun hz4 ↦ hnd_tail.1 (List.mem_append_left _ (hz4 ▸ hz)))
      let p' := liftWalkSubtype (H := H) hsub p hPt₅ hPt₂ hp_P
      let w' : H.Walk ⟨t₂, hPt₂⟩ ⟨t₂, hPt₂⟩ := Walk.cons hH21 (Walk.cons hH15 p')
      have hw'_supp_map : w'.support.tail.map Subtype.val = t₁ :: p.support := by
        simpa [w', p'] using congrArg (List.cons t₁)
          (support_liftWalkSubtype (H := H) hsub p hPt₅ hPt₂ hp_P)
      have hw'_nd : w'.support.tail.Nodup := List.Nodup.of_map Subtype.val
        (hw'_supp_map ▸ List.nodup_cons.mpr ⟨fun h ↦ ht₁_not (hp_in_C t₁ h), hnd_tail.2.1⟩)
      have hp'_edges : p'.edges.map (Sym2.map Subtype.val) = p.edges :=
        edges_liftWalkSubtype (H := H) hsub p hPt₅ hPt₂ hp_P
      have hp'_len : p'.length = p.length := by
        have := congrArg List.length hp'_edges; simpa [Walk.length_edges] using this
      have hw'_cyc : w'.IsCycle :=
        isCycle_of_tail_nodup_three_le hw'_nd (by simp [w', hp'_len]; omega)
      let C' : SimpleCycle H := SimpleCycle.ofWalk w' hw'_cyc
      refine ⟨C', fun x ↦ ?_, fun g hg ↦ ?_⟩
      · have hx_C : x.1 ∈ cycleVerts C ↔ x.1 ∈ p.support := by
          refine ⟨fun h ↦ ?_, hp_in_C x.1⟩
          rw [← hCc] at h; obtain ⟨e, he, hxe⟩ := h
          rw [SimpleCycle.mem_edges_ofWalk_iff, hc_edges] at he
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | hep | rfl
          · exact (Sym2.mem_iff.mp hxe).elim (fun h1 ↦ (hPt₃ (h1 ▸ x.2)).elim)
              (fun h1 ↦ (hPt₄ (h1 ▸ x.2)).elim)
          · exact (Sym2.mem_iff.mp hxe).elim (fun h1 ↦ (hPt₄ (h1 ▸ x.2)).elim)
              (fun h1 ↦ h1 ▸ p.start_mem_support)
          · induction e using Sym2.inductionOn with
            | _ y₁ y₂ =>
              exact (Sym2.mem_iff.mp hxe).elim
                (fun h1 ↦ h1 ▸ p.fst_mem_support_of_mem_edges hep)
                (fun h1 ↦ h1 ▸ p.snd_mem_support_of_mem_edges hep)
          · exact (Sym2.mem_iff.mp hxe).elim (fun h1 ↦ h1 ▸ p.end_mem_support)
              (fun h1 ↦ (hPt₃ (h1 ▸ x.2)).elim)
        have hx_C' : x ∈ cycleVerts C' ↔ x.1 = t₁ ∨ x.1 ∈ p.support := by
          constructor
          · rintro ⟨g, hg, hxg⟩
            rw [SimpleCycle.mem_edges_ofWalk_iff] at hg
            simp only [w', Walk.edges_cons, List.mem_cons] at hg
            rcases hg with rfl | rfl | hgp'
            · exact (Sym2.mem_iff.mp hxg).elim (fun h1 ↦ Or.inr (h1 ▸ p.end_mem_support))
                (fun h1 ↦ Or.inl (congrArg Subtype.val h1))
            · exact (Sym2.mem_iff.mp hxg).elim (fun h1 ↦ Or.inl (congrArg Subtype.val h1))
                (fun h1 ↦ Or.inr (h1 ▸ p.start_mem_support))
            · right
              have hmap : Sym2.map Subtype.val g ∈ p.edges :=
                hp'_edges ▸ List.mem_map_of_mem hgp'
              induction g using Sym2.inductionOn with
              | _ y₁ y₂ =>
                exact (Sym2.mem_iff.mp hxg).elim
                  (fun h1 ↦ h1 ▸ p.fst_mem_support_of_mem_edges hmap)
                  (fun h1 ↦ h1 ▸ p.snd_mem_support_of_mem_edges hmap)
          · rintro (hxt1 | hxp)
            · exact ⟨s(⟨t₂, hPt₂⟩, ⟨t₁, hPt₁⟩), by simp [C', w'],
                (Subtype.ext hxt1 : x = ⟨t₁, hPt₁⟩) ▸ Sym2.mem_mk_right _ _⟩
            · have hmap : x.1 ∈ p'.support.map Subtype.val :=
                (support_liftWalkSubtype (H := H) hsub p hPt₅ hPt₂ hp_P).symm ▸ hxp
              obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmap
              rcases walk_mem_support_eq_start_or_incident p' (Subtype.ext hyx ▸ hy) with
                hx5 | ⟨g, hg, hxg⟩
              · exact ⟨s(⟨t₁, hPt₁⟩, ⟨t₅, hPt₅⟩), by simp [C', w'],
                  hx5 ▸ Sym2.mem_mk_right _ _⟩
              · exact ⟨g, by simp [C', w', hg], hxg⟩
        rw [hx_C', hx_C]
      · rw [SimpleCycle.mem_edges_ofWalk_iff] at hg
        simp only [w', Walk.edges_cons, List.mem_cons] at hg
        rcases hg with rfl | rfl | hgp'
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr rfl)
        · left; rw [← hCc, SimpleCycle.mem_edges_ofWalk_iff, hc_edges]
          have hmem : Sym2.map Subtype.val g ∈ p.edges := hp'_edges ▸ List.mem_map_of_mem hgp'
          simp [hmem]

end SmoothCycleSurgery

/-! ### 5. Exclusion of Five-Cycles at Distance Two from the Prescribed Edge -/

section Claim7

universe u

private lemma smooth_two_vertices_cycle {V : Type*} {G : SimpleGraph V} {C_X : SimpleCycle G}
    {t₂ t₃ t₄ t₅ t'₃ t'₄ : V} (hlen6 : 6 ≤ C_X.length)
    (ht23 : t₂ ≠ t₃) (ht34 : t₃ ≠ t₄) (ht35 : t₃ ≠ t₅)
    (ht2_3' : t₂ ≠ t'₃) (ht3_3' : t₃ ≠ t'₃) (ht3_4' : t₃ ≠ t'₄)
    (ht45 : t₄ ≠ t₅) (ht4_4' : t₄ ≠ t'₄) (ht5_4' : t₅ ≠ t'₄)
    (h23 : s(t₂, t₃) ∈ C_X.edges) (h33' : s(t₃, t'₃) ∈ C_X.edges)
    (h54 : s(t₅, t₄) ∈ C_X.edges) (h44' : s(t₄, t'₄) ∈ C_X.edges) :
    ∃ C'_X : SimpleCycle (edgeReduce G t₃ t₄ t₂ t'₃ t₅ t'₄),
      ∀ x : {x : V // x ≠ t₃ ∧ x ≠ t₄}, x ∈ cycleVerts C'_X ↔ x.1 ∈ cycleVerts C_X := by
  let H₁ : SimpleGraph {x : V // x ≠ t₃} :=
    { Adj := fun x y ↦ G.Adj x.1 y.1 ∨ x.1 ≠ y.1 ∧
        ((x.1 = t₂ ∧ y.1 = t'₃) ∨ (x.1 = t'₃ ∧ y.1 = t₂))
      symm := ⟨fun _ _ h ↦ h.elim (fun a ↦ Or.inl a.symm)
        fun ⟨hn, _⟩ ↦ Or.inr ⟨hn.symm, by tauto⟩⟩
      loopless := ⟨fun x h ↦ h.elim (G.loopless.irrefl x.1) fun ⟨hn, _⟩ ↦ hn rfl⟩ }
  obtain ⟨C₁, hC₁v, _, hC₁keep, hC₁len⟩ := cycle_smooth_vertex (H := H₁) (by omega)
    ht2_3' (Sym2.eq_swap ▸ h23) h33' (fun h ↦ h rfl) ht23 ht3_3'.symm
    (fun _ _ h ↦ h) (fun _ _ h ↦ Or.inl h) (Or.inr ⟨ht2_3', Or.inl ⟨rfl, rfl⟩⟩)
  have hlift_e1 : ∀ {a b : V} (ha : a ≠ t₃) (hb : b ≠ t₃), s(a, b) ∈ C_X.edges →
      s(⟨a, ha⟩, ⟨b, hb⟩) ∈ C₁.edges := fun {a b} ha hb hab ↦ by
    obtain ⟨g, hgC₁, hge⟩ := hC₁keep s(a, b) hab (fun h ↦ (Sym2.mem_iff.mp h).elim ha.symm hb.symm)
    have hgeq : g = s(⟨a, ha⟩, ⟨b, hb⟩) := by
      induction g using Sym2.inductionOn with
      | _ x y =>
        rcases Sym2.eq_iff.mp (by simpa using hge : s(x.1, y.1) = s(a, b)) with
          ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact congrArg₂ (s(·, ·)) (Subtype.ext hx) (Subtype.ext hy)
        · exact Sym2.eq_swap.trans (congrArg₂ (s(·, ·)) (Subtype.ext hy) (Subtype.ext hx))
    exact hgeq ▸ hgC₁
  let eNest : {y : {x : V // x ≠ t₃} // y.1 ≠ t₄} ≃ {x : V // x ≠ t₃ ∧ x ≠ t₄} :=
    { toFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩, invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let H₂ : SimpleGraph {y : {x : V // x ≠ t₃} // y.1 ≠ t₄} :=
    (edgeReduce G t₃ t₄ t₂ t'₃ t₅ t'₄).comap eNest
  let hIso2 : H₂ ≃g edgeReduce G t₃ t₄ t₂ t'₃ t₅ t'₄ := ⟨eNest, Iff.rfl⟩
  have hH₂_sub : ∀ x y : {y : {x : V // x ≠ t₃} // y.1 ≠ t₄}, H₁.Adj x.1 y.1 → H₂.Adj x y :=
    fun _ _ h ↦ h.elim Or.inl fun ⟨hn, hc⟩ ↦ Or.inr ⟨hn, hc.elim Or.inl (Or.inr ∘ Or.inl)⟩
  obtain ⟨C₂, hC₂v, _, _, _⟩ := cycle_smooth_vertex (H := H₂) (by omega)
    (fun h ↦ ht5_4' (congrArg Subtype.val h))
    (hlift_e1 ht34.symm ht35.symm (Sym2.eq_swap ▸ h54))
    (hlift_e1 ht34.symm ht3_4'.symm h44')
    (fun h ↦ h rfl) ht45.symm ht4_4'.symm
    (fun _ _ hne4 h ↦ hne4 (Subtype.ext h)) hH₂_sub
    (Or.inr ⟨ht5_4', Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
  refine ⟨cycleMap hIso2 C₂, fun x ↦ ?_⟩
  rw [cycleVerts_cycleMap]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hC₁v y.1).mp ((hC₂v y).mp hy)
  · intro hx
    refine ⟨eNest.symm x, (hC₂v (eNest.symm x)).mpr ((hC₁v ⟨x.1, x.2.1⟩).mpr hx), ?_⟩
    exact eNest.apply_symm_apply x

/-- In a finite cubic cyclically 5-edge-connected graph `G`, if no edge at line-graph distance
at most 2 from `e = s(α, α')` lies in a disjoint circuit collection `𝒞`, every vertex at distance
2 from an endvertex of `e` is traversed by `𝒞`, every strictly smaller finite cubic cyclically
3-edge-connected non-Klee graph satisfies `HasCircuitHitting`, and a 5-cycle `C₅` vertex-disjoint
from `e` contains an edge `f` at line-graph distance 2 from `e`, then `G` admits a perfect
matching containing `e` that hits every circuit in `𝒞`. -/
theorem claim7_no_fiveCycle_at_dist_two {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5)
    {α α' : V} (he : G.Adj α α')
    {𝒞 : Set (SimpleCycle G)} (h𝒞 : IsDisjointCircuitCollection G 𝒞)
    (hnoLe2 : ∀ f (hf : f ∈ G.edgeSet),
      G.lineGraph.edist ⟨s(α, α'), he⟩ ⟨f, hf⟩ ≤ 2 → ∀ C ∈ 𝒞, f ∉ C.edges)
    (htrav : ∀ a u v : V, a ∈ s(α, α') → G.Adj a u → G.Adj u v →
      u ∉ s(α, α') → v ∉ s(α, α') → ∃ C ∈ 𝒞, v ∈ cycleVerts C)
    (hIH : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → IsCubic H → IsCyclicallyEdgeConnected H 3 →
      ¬ IsKleeGraph H → HasCircuitHitting H)
    {f : Sym2 V} (hf : f ∈ G.edgeSet)
    (hdist : G.lineGraph.edist ⟨s(α, α'), he⟩ ⟨f, hf⟩ = 2)
    (C₅ : SimpleCycle G) (hC₅ : C₅.length = 5) (hfC₅ : f ∈ C₅.edges)
    (hdisj : α ∉ cycleVerts C₅ ∧ α' ∉ cycleVerts C₅) :
    ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ s(α, α') ∈ M ∧
      ∀ C ∈ 𝒞, ∃ g ∈ M, g ∈ C.edges := by
  classical
  obtain ⟨β, β', u, v, he_eq, hf_eq, hβu, huβ, huβ', hvβ, hvβ'⟩ :=
    edge_dist_two_decomp he hf hdist
  have hββ' : G.Adj β β' := by have : s(β, β') ∈ G.edgeSet := he_eq ▸ he; exact this
  have hβ_notC₅ : β ∉ cycleVerts C₅ := fun h ↦ by
    have hmem : β ∈ s(α, α') := by rw [he_eq]; exact Sym2.mem_mk_left β β'
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact hdisj.1 h
    · exact hdisj.2 h
  have hβ'_notC₅ : β' ∉ cycleVerts C₅ := fun h ↦ by
    have hmem : β' ∈ s(α, α') := by rw [he_eq]; exact Sym2.mem_mk_right β β'
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact hdisj.1 h
    · exact hdisj.2 h
  obtain ⟨c₅, hc₅, huv_adj, rest₅, hc₅_eq, hC₅c⟩ := walk_cycle_orient_first_edge (hf_eq ▸ hfC₅)
  have hlen₅ : c₅.length = 5 := by
    have := SimpleCycle.length_ofWalk c₅ hc₅; rw [hC₅c, hC₅] at this; exact this.symm
  match rest₅ with
  | .cons (v := t₃) h23 (.cons (v := t₄) h34 (.cons (v := t₅) h45 (.cons h51 .nil))) =>
    let t₁ := u
    let t₂ := v
    have h12 : G.Adj t₁ t₂ := huv_adj
    have hnd₅ : [t₁, t₂, t₃, t₄, t₅].Nodup := by
      have hnd := hc₅.support_nodup; rw [hc₅_eq] at hnd
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons] at hnd
      have hnd' : [t₂, t₃, t₄, t₅, t₁].Nodup := hnd
      simpa [List.nodup_cons, List.mem_cons, not_or, and_assoc, and_left_comm, and_comm,
        ne_comm] using hnd'
    have hmemC₅ : t₁ ∈ cycleVerts C₅ ∧ t₂ ∈ cycleVerts C₅ ∧ t₃ ∈ cycleVerts C₅ ∧
        t₄ ∈ cycleVerts C₅ ∧ t₅ ∈ cycleVerts C₅ := by
      have hed : ∀ e ∈ c₅.edges, e ∈ C₅.edges := fun e he' ↦
        hC₅c ▸ (SimpleCycle.mem_edges_ofWalk_iff c₅ hc₅ e).mpr he'
      refine ⟨⟨s(t₁, t₂), hed _ (by rw [hc₅_eq]; simp [t₁, t₂]), Sym2.mem_mk_left _ _⟩,
        ⟨s(t₁, t₂), hed _ (by rw [hc₅_eq]; simp [t₁, t₂]), Sym2.mem_mk_right _ _⟩,
        ⟨s(t₂, t₃), hed _ (by rw [hc₅_eq]; simp [t₂]), Sym2.mem_mk_right _ _⟩,
        ⟨s(t₃, t₄), hed _ (by rw [hc₅_eq]; simp), Sym2.mem_mk_right _ _⟩,
        ⟨s(t₄, t₅), hed _ (by rw [hc₅_eq]; simp), Sym2.mem_mk_right _ _⟩⟩
    obtain ⟨t'₂, t'₃, t'₄, t'₅, hNt1, hNt2, hNt3, hNt4, hNt5, hinj⟩ :=
      five_cycle_external_neighbors hG h5 h12 h23 h34 h45 h51 hβu
        (fun h ↦ hβ_notC₅ (h ▸ hmemC₅.2.1)) (fun h ↦ hβ_notC₅ (h ▸ hmemC₅.2.2.2.2)) hnd₅
    have hne : ∀ i j : Fin 10, i ≠ j →
        (![t₁, t₂, t₃, t₄, t₅, β, t'₂, t'₃, t'₄, t'₅] : Fin 10 → V) i ≠
        (![t₁, t₂, t₃, t₄, t₅, β, t'₂, t'₃, t'₄, t'₅] : Fin 10 → V) j := fun i j hij ↦ hinj.ne hij
    have ht₁ : t₁ ≠ t₃ ∧ t₁ ≠ t₄ := ⟨hne 0 2 (by decide), hne 0 3 (by decide)⟩
    have ht₂ : t₂ ≠ t₃ ∧ t₂ ≠ t₄ := ⟨hne 1 2 (by decide), hne 1 3 (by decide)⟩
    have ht₅ : t₅ ≠ t₃ ∧ t₅ ≠ t₄ := ⟨hne 4 2 (by decide), hne 4 3 (by decide)⟩
    have hβ_sub : β ≠ t₃ ∧ β ≠ t₄ := ⟨hne 5 2 (by decide), hne 5 3 (by decide)⟩
    have ht'₂ : t'₂ ≠ t₃ ∧ t'₂ ≠ t₄ := ⟨hne 6 2 (by decide), hne 6 3 (by decide)⟩
    have ht'₃ : t'₃ ≠ t₃ ∧ t'₃ ≠ t₄ := ⟨hne 7 2 (by decide), hne 7 3 (by decide)⟩
    have ht'₄ : t'₄ ≠ t₃ ∧ t'₄ ≠ t₄ := ⟨hne 8 2 (by decide), hne 8 3 (by decide)⟩
    have ht'₅ : t'₅ ≠ t₃ ∧ t'₅ ≠ t₄ := ⟨hne 9 2 (by decide), hne 9 3 (by decide)⟩
    have hβ'_sub : β' ≠ t₃ ∧ β' ≠ t₄ :=
      ⟨fun h ↦ hβ'_notC₅ (h ▸ hmemC₅.2.2.1), fun h ↦ hβ'_notC₅ (h ▸ hmemC₅.2.2.2.1)⟩
    let G' := edgeReduce G t₃ t₄ t₂ t'₃ t₅ t'₄
    have hHit : HasCircuitHitting G' := hIH _ G'
      (by have := edgeReduce_card h34.ne; omega)
      (smoothEdge_isCubic hG h5 h34 hNt3 hNt4)
      (smoothEdge_isCyclicallyEdgeConnected_three hG h5 h34 hNt3 hNt4)
      (smoothEdge_not_isKleeGraph hG h5 h34 hNt3 hNt4)
    have ht₁_not : ∀ C ∈ 𝒞, t₁ ∉ cycleVerts C := fun C hC ⟨g, hgC, ht1g⟩ ↦ by
      have hgE := C.edges_subset_edgeSet hgC
      have hle : G.lineGraph.edist ⟨s(α, α'), he⟩ ⟨g, hgE⟩ ≤ 2 :=
        lineGraph_edist_le_two_of_adj_shared he hgE hβu β t₁
          (he_eq ▸ Sym2.mem_mk_left β β') (Sym2.mem_mk_left β t₁)
          (Sym2.mem_mk_right β t₁) ht1g
      exact hnoLe2 g hgE hle C hC hgC
    have hnot_e : ∀ x ∈ cycleVerts C₅, x ∉ s(α, α') := fun x hx hxe ↦ by
      rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact hdisj.1 hx
      · exact hdisj.2 hx
    obtain ⟨C_X, hC_X, ht₂_X⟩ := htrav β t₁ t₂ (he_eq ▸ Sym2.mem_mk_left _ _) hβu h12
      (hnot_e t₁ hmemC₅.1) (hnot_e t₂ hmemC₅.2.1)
    obtain ⟨C_Y, hC_Y, ht₅_Y⟩ := htrav β t₁ t₅ (he_eq ▸ Sym2.mem_mk_left _ _) hβu h51.symm
      (hnot_e t₁ hmemC₅.1) (hnot_e t₅ hmemC₅.2.2.2.2)
    have hX_edges : s(t₂, t₃) ∈ C_X.edges ∧ s(t₂, t'₂) ∈ C_X.edges := by
      have h12_not : s(t₂, t₁) ∉ C_X.edges := fun h ↦
        ht₁_not C_X hC_X ⟨s(t₂, t₁), h, Sym2.mem_mk_right _ _⟩
      rcases incident_cycle_edges_two_of_cubic hG hNt2 ht₂_X with
        ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h1, h2, _⟩
      · exact (h12_not h).elim
      · exact (h12_not h).elim
      · exact ⟨h1, h2⟩
    have hY_edges : s(t₅, t₄) ∈ C_Y.edges ∧ s(t₅, t'₅) ∈ C_Y.edges := by
      have h51_not : s(t₅, t₁) ∉ C_Y.edges := fun h ↦
        ht₁_not C_Y hC_Y ⟨s(t₅, t₁), h, Sym2.mem_mk_right _ _⟩
      rcases incident_cycle_edges_two_of_cubic hG hNt5 ht₅_Y with
        ⟨_, h, _⟩ | ⟨h1, h2, _⟩ | ⟨h, _, _⟩
      · exact (h51_not h).elim
      · exact ⟨h1, h2⟩
      · exact (h51_not h).elim
    have ht₃_X : t₃ ∈ cycleVerts C_X := ⟨s(t₂, t₃), hX_edges.1, Sym2.mem_mk_right _ _⟩
    have ht₄_Y : t₄ ∈ cycleVerts C_Y := ⟨s(t₅, t₄), hY_edges.1, Sym2.mem_mk_right _ _⟩
    let e' : Sym2 {x : V // x ≠ t₃ ∧ x ≠ t₄} := s(⟨β, hβ_sub⟩, ⟨β', hβ'_sub⟩)
    have he'_G' : e' ∈ G'.edgeSet := Or.inl hββ'
    have hhit_rest : ∀ {M' : Set (Sym2 {x : V // x ≠ t₃ ∧ x ≠ t₄})} {M : Set (Sym2 V)}
        {a₁ b₁ a₂ b₂ : V} (hkeep : ∀ g ∈ M', Sym2.map Subtype.val g ≠ s(a₁, b₁) →
          Sym2.map Subtype.val g ≠ s(a₂, b₂) → Sym2.map Subtype.val g ∈ M)
        {C : SimpleCycle G} {C' : SimpleCycle G'}
        (hlift : ∀ g, g ∈ C'.edges ↔ ∃ k ∈ C.edges, Sym2.map Subtype.val g = k)
        (hhit : ∃ g ∈ M', g ∈ C'.edges)
        (ha₁ : a₁ ∉ cycleVerts C) (ha₂ : a₂ ∉ cycleVerts C),
        ∃ k ∈ M, k ∈ C.edges := by
      intro M' M a₁ b₁ a₂ b₂ hkeep C C' hlift ⟨g, hgM', hgC'⟩ ha₁ ha₂
      obtain ⟨k, hkC, hgk⟩ := (hlift g).mp hgC'
      have h1 : k ≠ s(a₁, b₁) := fun h ↦ ha₁ ⟨k, hkC, h ▸ Sym2.mem_mk_left _ _⟩
      have h2 : k ≠ s(a₂, b₂) := fun h ↦ ha₂ ⟨k, hkC, h ▸ Sym2.mem_mk_left _ _⟩
      exact ⟨k, hgk ▸ hkeep g hgM' (hgk.symm ▸ h1) (hgk.symm ▸ h2), hkC⟩
    by_cases h34X : s(t₃, t₄) ∈ C_X.edges
    · have ht₄_X : t₄ ∈ cycleVerts C_X := ⟨s(t₃, t₄), h34X, Sym2.mem_mk_right _ _⟩
      have hXY : C_Y = C_X := by
        by_contra hne_XY; exact Set.disjoint_left.mp (h𝒞 hC_Y hC_X hne_XY) ht₄_Y ht₄_X
      have h45X : s(t₄, t₅) ∈ C_X.edges := hXY ▸ (Sym2.eq_swap ▸ hY_edges.1)
      obtain ⟨C'_X, hC'_Xv, _⟩ := cycle_replace_three_path_by_two
        (H := G') (hne 1 3 (by decide)) (hne 2 4 (by decide)) (hne 1 4 (by decide))
        (ht₁_not C_X hC_X) hX_edges.1 h34X h45X
        (fun h ↦ h.1 rfl) (fun h ↦ h.2 rfl) ht₁ ht₂ ht₅
        (fun _ _ h3 h4 ↦ ⟨h3, h4⟩) (fun _ _ h ↦ Or.inl h) (Or.inl h12.symm) (Or.inl h51.symm)
      have h𝒞_diff : IsDisjointCircuitCollection G (𝒞 \ {C_X}) :=
        fun _ h₁ _ h₂ hne' ↦ h𝒞 h₁.1 h₂.1 hne'
      have havoid_diff : ∀ C ∈ 𝒞 \ {C_X}, ∀ x ∈ cycleVerts C, x ≠ t₃ ∧ x ≠ t₄ :=
        fun C ⟨hC, hneC⟩ x hx ↦
          ⟨fun h ↦ Set.disjoint_left.mp (h𝒞 hC hC_X hneC) (h ▸ hx) ht₃_X,
           fun h ↦ Set.disjoint_left.mp (h𝒞 hC hC_X hneC) (h ▸ hx) ht₄_X⟩
      obtain ⟨liftC, h𝒟', hlift_e, hlift_v⟩ :=
        disjointCircuitCollection_lift_subtype (H := G') (fun _ _ h ↦ Or.inl h) h𝒞_diff havoid_diff
      let 𝒞' : Set (SimpleCycle G') :=
        insert C'_X {C' | ∃ (C : SimpleCycle G) (hC : C ∈ 𝒞 \ {C_X}), C' = liftC C hC}
      have h𝒞' : IsDisjointCircuitCollection G' 𝒞' := by
        rintro C₁ hC₁ C₂ hC₂ hne'
        rcases hC₁ with rfl | hD₁ <;> rcases hC₂ with rfl | hD₂
        · exact (hne' rfl).elim
        · obtain ⟨D₂, hD₂, rfl⟩ := hD₂
          rw [Set.disjoint_left]; intro x hx₁ hx₂
          have hxD₂ := (hlift_v D₂ hD₂ x).mp hx₂
          exact ((hC'_Xv x).mp hx₁).elim (fun h ↦ ht₁_not D₂ hD₂.1 (h ▸ hxD₂))
            (fun h ↦ Set.disjoint_left.mp (h𝒞 hC_X hD₂.1 (Ne.symm hD₂.2)) h hxD₂)
        · obtain ⟨D₁, hD₁, rfl⟩ := hD₁
          rw [Set.disjoint_left]; intro x hx₁ hx₂
          have hxD₁ := (hlift_v D₁ hD₁ x).mp hx₁
          exact ((hC'_Xv x).mp hx₂).elim (fun h ↦ ht₁_not D₁ hD₁.1 (h ▸ hxD₁))
            (fun h ↦ Set.disjoint_left.mp (h𝒞 hD₁.1 hC_X hD₁.2) hxD₁ h)
        · exact h𝒟' hD₁ hD₂ hne'
      obtain ⟨M', hM', he'M', hhit'⟩ := hHit e' he'_G' 𝒞' h𝒞'
      rcases fiveCycleSmooth_extend_pm_either h12 h23 h34 h45 h51 hNt1 hNt2 hNt3 hNt4 hNt5
          hinj huβ'.symm hM' ht₁ ht₂ ht₅ hβ_sub ht'₂ ht'₃ ht'₄ ht'₅ hβ'_sub he'M' with
        ⟨_, M, hPM, heM, hkeep, hnew⟩ | ⟨_, M, hPM, heM, hkeep, hnew⟩
      · refine ⟨M, hPM, he_eq.symm ▸ heM, fun C hC ↦ ?_⟩
        by_cases hCX : C = C_X
        · subst C
          exact hnew.elim (fun h ↦ ⟨s(t₃, t₄), h.1, h34X⟩) (fun h ↦ ⟨s(t₂, t₃), h.2.1, hX_edges.1⟩)
        · exact hhit_rest hkeep (hlift_e C ⟨hC, hCX⟩)
            (hhit' (liftC C ⟨hC, hCX⟩) (Or.inr ⟨C, ⟨hC, hCX⟩, rfl⟩)) (ht₁_not C hC)
            (fun h ↦ Set.disjoint_left.mp (h𝒞 hC hC_X hCX) h (hXY ▸ ht₅_Y))
      · refine ⟨M, hPM, he_eq.symm ▸ heM, fun C hC ↦ ?_⟩
        by_cases hCX : C = C_X
        · subst C
          exact hnew.elim (fun h ↦ ⟨s(t₃, t₄), h.1, h34X⟩)
            (fun h ↦ ⟨s(t₅, t₄), h.2.1, Sym2.eq_swap ▸ h45X⟩)
        · exact hhit_rest hkeep (hlift_e C ⟨hC, hCX⟩)
            (hhit' (liftC C ⟨hC, hCX⟩) (Or.inr ⟨C, ⟨hC, hCX⟩, rfl⟩)) (ht₁_not C hC)
            (fun h ↦ Set.disjoint_left.mp (h𝒞 hC hC_X hCX) h ht₂_X)
    · have hX_33' : s(t₃, t'₃) ∈ C_X.edges := by
        rcases incident_cycle_edges_two_of_cubic hG hNt3 ht₃_X with
          ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩
        · exact (h34X h).elim
        · exact (h34X h).elim
        · exact h
      have h34Y : s(t₄, t₃) ∉ C_Y.edges := fun h ↦ by
        have ht₃_Y : t₃ ∈ cycleVerts C_Y := ⟨s(t₄, t₃), h, Sym2.mem_mk_right _ _⟩
        have hEq : C_Y = C_X := by
          by_contra hne_XY; exact Set.disjoint_left.mp (h𝒞 hC_Y hC_X hne_XY) ht₃_Y ht₃_X
        exact h34X (hEq ▸ (Sym2.eq_swap ▸ h))
      have hY_44' : s(t₄, t'₄) ∈ C_Y.edges := by
        rcases incident_cycle_edges_two_of_cubic hG hNt4 ht₄_Y with
          ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩
        · exact (h34Y h).elim
        · exact (h34Y h).elim
        · exact h
      by_cases hXY : C_X = C_Y
      · subst C_Y
        have hlenX6 : 6 ≤ C_X.length := by
          let v10 : Fin 10 → V := ![t₁, t₂, t₃, t₄, t₅, β, t'₂, t'₃, t'₄, t'₅]
          let e6 : Fin 6 → Sym2 (Fin 10) := ![s(1, 6), s(1, 2), s(2, 7), s(4, 9), s(4, 3), s(3, 8)]
          have he6_inj : Function.Injective e6 := by decide
          let S6 : Finset (Sym2 V) := Finset.univ.image (Sym2.map v10 ∘ e6)
          have hsub6 : S6 ⊆ C_X.edges := fun e heS ↦ by
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp heS
            fin_cases k
            · exact hX_edges.2
            · exact hX_edges.1
            · exact hX_33'
            · exact hY_edges.2
            · exact hY_edges.1
            · exact hY_44'
          have hcard6 : S6.card = 6 := by
            rw [Finset.card_image_of_injective _ ((Sym2.map.injective hinj).comp he6_inj)]
            simp
          have hle := Finset.card_le_card hsub6; rw [SimpleCycle.length_def]; omega
        obtain ⟨C'_X, hC'_Xv⟩ := smooth_two_vertices_cycle hlenX6
          (hne 1 2 (by decide)) (hne 2 3 (by decide)) (hne 2 4 (by decide))
          (hne 1 7 (by decide)) (hne 2 7 (by decide)) (hne 2 8 (by decide))
          (hne 3 4 (by decide)) (hne 3 8 (by decide)) (hne 4 8 (by decide))
          hX_edges.1 hX_33' hY_edges.1 hY_44'
        have h𝒞_diff : IsDisjointCircuitCollection G (𝒞 \ {C_X}) :=
          fun _ h₁ _ h₂ hne' ↦ h𝒞 h₁.1 h₂.1 hne'
        have havoid_diff : ∀ C ∈ 𝒞 \ {C_X}, ∀ x ∈ cycleVerts C, x ≠ t₃ ∧ x ≠ t₄ :=
          fun C ⟨hC, hneC⟩ x hx ↦
            ⟨fun h ↦ Set.disjoint_left.mp (h𝒞 hC hC_X hneC) (h ▸ hx) ht₃_X,
             fun h ↦ Set.disjoint_left.mp (h𝒞 hC hC_X hneC) (h ▸ hx) ht₄_Y⟩
        obtain ⟨liftC, h𝒟', hlift_e, hlift_v⟩ :=
          disjointCircuitCollection_lift_subtype (H := G') (fun _ _ h ↦ Or.inl h)
            h𝒞_diff havoid_diff
        let 𝒞' : Set (SimpleCycle G') :=
          insert C'_X {C' | ∃ (C : SimpleCycle G) (hC : C ∈ 𝒞 \ {C_X}), C' = liftC C hC}
        have h𝒞' : IsDisjointCircuitCollection G' 𝒞' := by
          rintro C₁ hC₁ C₂ hC₂ hne'
          rcases hC₁ with rfl | hD₁ <;> rcases hC₂ with rfl | hD₂
          · exact (hne' rfl).elim
          · obtain ⟨D₂, hD₂, rfl⟩ := hD₂
            rw [Set.disjoint_left]; intro x hx₁ hx₂
            exact Set.disjoint_left.mp (h𝒞 hC_X hD₂.1 (Ne.symm hD₂.2))
              ((hC'_Xv x).mp hx₁) ((hlift_v D₂ hD₂ x).mp hx₂)
          · obtain ⟨D₁, hD₁, rfl⟩ := hD₁
            rw [Set.disjoint_left]; intro x hx₁ hx₂
            exact Set.disjoint_left.mp (h𝒞 hD₁.1 hC_X hD₁.2)
              ((hlift_v D₁ hD₁ x).mp hx₁) ((hC'_Xv x).mp hx₂)
          · exact h𝒟' hD₁ hD₂ hne'
        obtain ⟨M', hM', he'M', hhit'⟩ := hHit e' he'_G' 𝒞' h𝒞'
        rcases fiveCycleSmooth_extend_pm_either h12 h23 h34 h45 h51 hNt1 hNt2 hNt3 hNt4 hNt5
            hinj huβ'.symm hM' ht₁ ht₂ ht₅ hβ_sub ht'₂ ht'₃ ht'₄ ht'₅ hβ'_sub he'M' with
          ⟨_, M, hPM, heM, hkeep, hnew⟩ | ⟨_, M, hPM, heM, hkeep, hnew⟩
        · refine ⟨M, hPM, he_eq.symm ▸ heM, fun C hC ↦ ?_⟩
          by_cases hCX : C = C_X
          · subst C
            exact hnew.elim (fun h ↦ ⟨s(t₅, t'₅), h.2, hY_edges.2⟩)
              (fun h ↦ ⟨s(t₄, t'₄), h.2.2, hY_44'⟩)
          · exact hhit_rest hkeep (hlift_e C ⟨hC, hCX⟩)
              (hhit' (liftC C ⟨hC, hCX⟩) (Or.inr ⟨C, ⟨hC, hCX⟩, rfl⟩)) (ht₁_not C hC)
              (fun h ↦ Set.disjoint_left.mp (h𝒞 hC hC_X hCX) h ht₅_Y)
        · refine ⟨M, hPM, he_eq.symm ▸ heM, fun C hC ↦ ?_⟩
          by_cases hCX : C = C_X
          · subst C
            exact hnew.elim (fun h ↦ ⟨s(t₂, t'₂), h.2, hX_edges.2⟩)
              (fun h ↦ ⟨s(t₃, t'₃), h.2.2, hX_33'⟩)
          · exact hhit_rest hkeep (hlift_e C ⟨hC, hCX⟩)
              (hhit' (liftC C ⟨hC, hCX⟩) (Or.inr ⟨C, ⟨hC, hCX⟩, rfl⟩)) (ht₁_not C hC)
              (fun h ↦ Set.disjoint_left.mp (h𝒞 hC hC_X hCX) h ht₂_X)
      · have hlen4 : ∀ C : SimpleCycle G, 4 ≤ C.length := fun C ↦ by
          have := C.three_le_length; have := (hG.no_three_or_four_cycle_of_cyc5 h5 C).1; omega
        obtain ⟨C'_X, hC'_Xv, hC'_Xe, _, _⟩ := cycle_smooth_vertex (H := G') (hlen4 C_X)
          (hne 1 7 (by decide)) (Sym2.eq_swap ▸ hX_edges.1) hX_33'
          (fun h ↦ h.1 rfl) ht₂ ht'₃
          (fun x hx hx3 ↦ ⟨hx3, fun hx4 ↦
            Set.disjoint_left.mp (h𝒞 hC_X hC_Y hXY) (hx4 ▸ hx) ht₄_Y⟩)
          (fun _ _ h ↦ Or.inl h) (Or.inr ⟨hne 1 7 (by decide), Or.inl ⟨rfl, rfl⟩⟩)
        obtain ⟨C'_Y, hC'_Yv, hC'_Ye, _, _⟩ := cycle_smooth_vertex (H := G') (hlen4 C_Y)
          (hne 4 8 (by decide)) (Sym2.eq_swap ▸ hY_edges.1) hY_44'
          (fun h ↦ h.2 rfl) ht₅ ht'₄
          (fun x hx hx4 ↦ ⟨fun hx3 ↦
            Set.disjoint_left.mp (h𝒞 hC_Y hC_X (Ne.symm hXY)) (hx3 ▸ hx) ht₃_X, hx4⟩)
          (fun _ _ h ↦ Or.inl h) (Or.inr ⟨hne 4 8 (by decide), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
        have h𝒞_diff : IsDisjointCircuitCollection G (𝒞 \ {C_X, C_Y}) :=
          fun _ h₁ _ h₂ hne' ↦ h𝒞 h₁.1 h₂.1 hne'
        have havoid_diff : ∀ C ∈ 𝒞 \ {C_X, C_Y}, ∀ x ∈ cycleVerts C, x ≠ t₃ ∧ x ≠ t₄ :=
          fun C ⟨hC, hnot⟩ x hx ↦ by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
            exact ⟨fun h ↦ Set.disjoint_left.mp (h𝒞 hC hC_X hnot.1) (h ▸ hx) ht₃_X,
              fun h ↦ Set.disjoint_left.mp (h𝒞 hC hC_Y hnot.2) (h ▸ hx) ht₄_Y⟩
        obtain ⟨liftC, h𝒟', hlift_e, hlift_v⟩ :=
          disjointCircuitCollection_lift_subtype (H := G') (fun _ _ h ↦ Or.inl h)
            h𝒞_diff havoid_diff
        let 𝒞' : Set (SimpleCycle G') :=
          insert C'_X (insert C'_Y
            {C' | ∃ (C : SimpleCycle G) (hC : C ∈ 𝒞 \ {C_X, C_Y}), C' = liftC C hC})
        have h𝒞' : IsDisjointCircuitCollection G' 𝒞' := by
          rintro C₁ hC₁ C₂ hC₂ hne'
          rcases hC₁ with rfl | rfl | hD₁ <;> rcases hC₂ with rfl | rfl | hD₂
          · exact (hne' rfl).elim
          · rw [Set.disjoint_left]; intro x hx₁ hx₂
            exact Set.disjoint_left.mp (h𝒞 hC_X hC_Y hXY)
              ((hC'_Xv x).mp hx₁) ((hC'_Yv x).mp hx₂)
          · obtain ⟨D₂, hD₂, rfl⟩ := hD₂
            rw [Set.disjoint_left]; intro x hx₁ hx₂
            exact Set.disjoint_left.mp (h𝒞 hC_X hD₂.1 fun h ↦ hD₂.2 (Or.inl h.symm))
              ((hC'_Xv x).mp hx₁) ((hlift_v D₂ hD₂ x).mp hx₂)
          · rw [Set.disjoint_left]; intro x hx₁ hx₂
            exact Set.disjoint_left.mp (h𝒞 hC_Y hC_X (Ne.symm hXY))
              ((hC'_Yv x).mp hx₁) ((hC'_Xv x).mp hx₂)
          · exact (hne' rfl).elim
          · obtain ⟨D₂, hD₂, rfl⟩ := hD₂
            rw [Set.disjoint_left]; intro x hx₁ hx₂
            exact Set.disjoint_left.mp (h𝒞 hC_Y hD₂.1 fun h ↦ hD₂.2 (Or.inr h.symm))
              ((hC'_Yv x).mp hx₁) ((hlift_v D₂ hD₂ x).mp hx₂)
          · obtain ⟨D₁, hD₁, rfl⟩ := hD₁
            rw [Set.disjoint_left]; intro x hx₁ hx₂
            exact Set.disjoint_left.mp (h𝒞 hD₁.1 hC_X fun h ↦ hD₁.2 (Or.inl h))
              ((hlift_v D₁ hD₁ x).mp hx₁) ((hC'_Xv x).mp hx₂)
          · obtain ⟨D₁, hD₁, rfl⟩ := hD₁
            rw [Set.disjoint_left]; intro x hx₁ hx₂
            exact Set.disjoint_left.mp (h𝒞 hD₁.1 hC_Y fun h ↦ hD₁.2 (Or.inr h))
              ((hlift_v D₁ hD₁ x).mp hx₁) ((hC'_Yv x).mp hx₂)
          · exact h𝒟' hD₁ hD₂ hne'
        obtain ⟨M', hM', he'M', hhit'⟩ := hHit e' he'_G' 𝒞' h𝒞'
        have hhit_smooth : ∀ {M : Set (Sym2 V)} {p q r s : {x : V // x ≠ t₃ ∧ x ≠ t₄}}
            {C : SimpleCycle G} {C' : SimpleCycle G'},
            s(⟨t₁, ht₁⟩, p) ∈ M' → p.1 ≠ q.1 → t₁ ≠ q.1 →
            (∀ g ∈ M', Sym2.map Subtype.val g ≠ s(t₁, p.1) →
              Sym2.map Subtype.val g ≠ s(r.1, s.1) → Sym2.map Subtype.val g ∈ M) →
            (∀ g ∈ C'.edges, Sym2.map Subtype.val g ∈ C.edges ∨
              Sym2.map Subtype.val g = s(p.1, q.1)) →
            (∃ g ∈ M', g ∈ C'.edges) → t₁ ∉ cycleVerts C → r.1 ∉ cycleVerts C →
            ∃ k ∈ M, k ∈ C.edges := by
          intro M p q r s C C' h1pM' _ h1q hkeep hC'e ⟨g, hgM', hgC'⟩ ht1C hrC
          have hne_pq : Sym2.map Subtype.val g ≠ s(p.1, q.1) := fun h ↦ by
            induction g using Sym2.inductionOn with
            | _ a b =>
              rcases Sym2.eq_iff.mp (by simpa using h : s(a.1, b.1) = s(p.1, q.1)) with
                ⟨ha, hb⟩ | ⟨ha, hb⟩
              · have h1 : s(p, q) ∈ M' := (Subtype.ext ha : a = p) ▸ (Subtype.ext hb : b = q) ▸ hgM'
                exact h1q (congrArg Subtype.val (hM'.eq_of_mem_left (Sym2.eq_swap ▸ h1pM') h1))
              · have h1 : s(p, q) ∈ M' :=
                  (Subtype.ext hb : b = p) ▸ (Subtype.ext ha : a = q) ▸ (Sym2.eq_swap ▸ hgM')
                exact h1q (congrArg Subtype.val (hM'.eq_of_mem_left (Sym2.eq_swap ▸ h1pM') h1))
          have hgC : Sym2.map Subtype.val g ∈ C.edges := (hC'e g hgC').resolve_right hne_pq
          exact ⟨Sym2.map Subtype.val g, hkeep g hgM'
            (fun h ↦ ht1C ⟨Sym2.map Subtype.val g, hgC, h ▸ Sym2.mem_mk_left _ _⟩)
            (fun h ↦ hrC ⟨Sym2.map Subtype.val g, hgC, h ▸ Sym2.mem_mk_left _ _⟩), hgC⟩
        rcases fiveCycleSmooth_extend_pm_either h12 h23 h34 h45 h51 hNt1 hNt2 hNt3 hNt4 hNt5
            hinj huβ'.symm hM' ht₁ ht₂ ht₅ hβ_sub ht'₂ ht'₃ ht'₄ ht'₅ hβ'_sub he'M' with
          ⟨h12M', M, hPM, heM, hkeep, hnew⟩ | ⟨h15M', M, hPM, heM, hkeep, hnew⟩
        · refine ⟨M, hPM, he_eq.symm ▸ heM, fun C hC ↦ ?_⟩
          by_cases hCY : C = C_Y
          · subst C
            exact hnew.elim (fun h ↦ ⟨s(t₅, t'₅), h.2, hY_edges.2⟩)
              (fun h ↦ ⟨s(t₄, t'₄), h.2.2, hY_44'⟩)
          · by_cases hCX : C = C_X
            · subst C
              exact hhit_smooth (p := ⟨t₂, ht₂⟩) (q := ⟨t'₃, ht'₃⟩) (r := ⟨t₅, ht₅⟩)
                (s := ⟨t'₄, ht'₄⟩) h12M' (hne 1 7 (by decide)) (hne 0 7 (by decide)) hkeep
                hC'_Xe (hhit' C'_X (Or.inl rfl)) (ht₁_not C_X hC_X)
                (fun h ↦ Set.disjoint_left.mp (h𝒞 hC_X hC_Y hXY) h ht₅_Y)
            · have hCd : C ∈ 𝒞 \ {C_X, C_Y} := ⟨hC, by simp [hCX, hCY]⟩
              exact hhit_rest hkeep (hlift_e C hCd)
                (hhit' (liftC C hCd) (Or.inr (Or.inr ⟨C, hCd, rfl⟩))) (ht₁_not C hC)
                (fun h ↦ Set.disjoint_left.mp (h𝒞 hC hC_Y hCY) h ht₅_Y)
        · refine ⟨M, hPM, he_eq.symm ▸ heM, fun C hC ↦ ?_⟩
          by_cases hCX : C = C_X
          · subst C
            exact hnew.elim (fun h ↦ ⟨s(t₂, t'₂), h.2, hX_edges.2⟩)
              (fun h ↦ ⟨s(t₃, t'₃), h.2.2, hX_33'⟩)
          · by_cases hCY : C = C_Y
            · subst C
              exact hhit_smooth (p := ⟨t₅, ht₅⟩) (q := ⟨t'₄, ht'₄⟩) (r := ⟨t₂, ht₂⟩)
                (s := ⟨t'₃, ht'₃⟩) h15M' (hne 4 8 (by decide)) (hne 0 8 (by decide)) hkeep
                hC'_Ye (hhit' C'_Y (Or.inr (Or.inl rfl))) (ht₁_not C_Y hC_Y)
                (fun h ↦ Set.disjoint_left.mp (h𝒞 hC_Y hC_X (Ne.symm hXY)) h ht₂_X)
            · have hCd : C ∈ 𝒞 \ {C_X, C_Y} := ⟨hC, by simp [hCX, hCY]⟩
              exact hhit_rest hkeep (hlift_e C hCd)
                (hhit' (liftC C hCd) (Or.inr (Or.inr ⟨C, hCd, rfl⟩))) (ht₁_not C hC)
                (fun h ↦ Set.disjoint_left.mp (h𝒞 hC hC_X hCX) h ht₂_X)
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil))
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => simp [hc₅_eq] at hlen₅

/-- Corollary of `claim7_no_fiveCycle_at_dist_two`: if a 5-cycle `C₅` contains two distinct edges
`uv` and `uγ` incident to a neighbor `u` of `α` (where `e = s(α, α')` and `u, v, γ ∉ e`), then
`e` is automatically vertex-disjoint from `C₅` and `G` admits a perfect matching containing `e`
hitting every circuit in `𝒞`. -/
theorem claim7_no_fiveCycle_through_two_dist_two_edges {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5)
    {α α' : V} (he : G.Adj α α')
    {𝒞 : Set (SimpleCycle G)} (h𝒞 : IsDisjointCircuitCollection G 𝒞)
    (hnoLe2 : ∀ f (hf : f ∈ G.edgeSet),
      G.lineGraph.edist ⟨s(α, α'), he⟩ ⟨f, hf⟩ ≤ 2 → ∀ C ∈ 𝒞, f ∉ C.edges)
    (htrav : ∀ a u v : V, a ∈ s(α, α') → G.Adj a u → G.Adj u v →
      u ∉ s(α, α') → v ∉ s(α, α') → ∃ C ∈ 𝒞, v ∈ cycleVerts C)
    (hIH : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → IsCubic H → IsCyclicallyEdgeConnected H 3 →
      ¬ IsKleeGraph H → HasCircuitHitting H)
    {u v γ : V} (hαu : G.Adj α u) (hvγ : v ≠ γ)
    (huα' : u ≠ α') (hvα : v ≠ α) (hvα' : v ≠ α') (hγα : γ ≠ α) (hγα' : γ ≠ α')
    (C₅ : SimpleCycle G) (hC₅ : C₅.length = 5)
    (huvC₅ : s(u, v) ∈ C₅.edges) (huγC₅ : s(u, γ) ∈ C₅.edges) :
    ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ s(α, α') ∈ M ∧
      ∀ C ∈ 𝒞, ∃ g ∈ M, g ∈ C.edges := by
  obtain ⟨c₅, hc₅, huv_adj, rest₅, hc₅_eq, hC₅c⟩ := walk_cycle_orient_first_edge huvC₅
  have hlen₅ : c₅.length = 5 := by
    have := SimpleCycle.length_ofWalk c₅ hc₅; rw [hC₅c, hC₅] at this; exact this.symm
  match rest₅ with
  | .cons (v := t₃) h23 (.cons (v := t₄) h34 (.cons (v := t₅) h45 (.cons h51 .nil))) =>
    have hnd := hc₅.support_nodup; rw [hc₅_eq] at hnd
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
    have ht₅_eq : t₅ = γ := by
      have h51C : s(u, t₅) ∈ C₅.edges := by
        rw [← hC₅c, SimpleCycle.mem_edges_ofWalk_iff, hc₅_eq]; simp [Sym2.eq_swap]
      exact cycle_other_neighbor_unique hvγ (Ne.symm hnd.1.2.2.1) huvC₅ huγC₅ h51C
    subst t₅
    have hverts : ∀ x ∈ cycleVerts C₅, x = u ∨ x = v ∨ x = t₃ ∨ x = t₄ ∨ x = γ := by
      rintro x ⟨g, hg, hxg⟩
      rw [← hC₅c, SimpleCycle.mem_edges_ofWalk_iff, hc₅_eq] at hg
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;>
        rcases Sym2.mem_iff.mp hxg with rfl | rfl <;> simp
    have hα_not : α ∉ cycleVerts C₅ := fun h ↦ by
      rcases hverts α h with h1 | h1 | h1 | h1 | h1
      · exact hαu.ne h1
      · exact hvα h1.symm
      · exact hG.not_adj_of_adj_of_cyc5 h5 huv_adj h23 (h1 ▸ hαu.symm)
      · exact hG.not_adj_of_adj_of_cyc5 h5 h51.symm h45.symm (h1 ▸ hαu.symm)
      · exact hγα h1.symm
    have hα'_not : α' ∉ cycleVerts C₅ := fun h ↦ by
      rcases hverts α' h with h1 | h1 | h1 | h1 | h1
      · exact huα' h1.symm
      · exact hvα' h1.symm
      · rcases hG.eq_or_eq_of_four_cycle_of_cyc5 h5 hαu huv_adj h23 (h1 ▸ he.symm) with h2 | h2
        · exact hvα h2.symm
        · exact hnd.2.1.2.2 h2.symm
      · rcases hG.eq_or_eq_of_four_cycle_of_cyc5 h5 hαu h51.symm h45.symm (h1 ▸ he.symm) with
          h2 | h2
        · exact hγα h2.symm
        · exact hnd.2.2.1.2 h2.symm
      · exact hγα' h1.symm
    have hdist : G.lineGraph.edist ⟨s(α, α'), he⟩ ⟨s(u, v), huv_adj⟩ = 2 := by
      rw [lineGraph_edist_eq_two_iff]
      refine ⟨fun h ↦ hαu.ne.symm ((Sym2.eq_iff.mp (congrArg Subtype.val h)).elim
          (fun h1 ↦ h1.1.symm) (fun h1 ↦ (huα' h1.2.symm).elim)), ?_,
        ⟨⟨s(α, u), hαu⟩, ⟨α, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩,
          ⟨u, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩⟩⟩
      rintro ⟨w, hw1, hw2⟩
      rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with h1 | h1
      · exact hαu.ne h1
      · exact hvα h1.symm
      · exact huα' h1.symm
      · exact hvα' h1.symm
    exact claim7_no_fiveCycle_at_dist_two hG h5 he h𝒞 hnoLe2 htrav hIH huv_adj hdist C₅ hC₅
      huvC₅ ⟨hα_not, hα'_not⟩
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil))
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => simp [hc₅_eq] at hlen₅

end Claim7

end Papers.arxiv_2309_06944
