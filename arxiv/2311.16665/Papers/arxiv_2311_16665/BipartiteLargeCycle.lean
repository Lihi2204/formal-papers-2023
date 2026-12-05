module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriëlle Zwaneveld, "Recognizing Trees
   From Incomplete Decks", arXiv:2311.16665, https://arxiv.org/abs/2311.16665, DOI:
   https://doi.org/10.1002/jgt.23274. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16665.BipartiteStructure

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simple Vertices, Cut Vertices, and Large Cycle in `G` (`arXiv:2311.16665`, Section 6, Part 2)

This module formalizes simple vertices in `H`, the maximum even-cycle
bound, degree-2 cut vertices on common cards, and the existence of a large cycle in `G`
(`main.tex:630-635`) from
Section 6 of Gabriëlle Zwaneveld, *"Recognizing Trees From Incomplete Decks"*, `arXiv:2311.16665`,
under standard Lean axioms.

## Source correspondence (`main.tex`)

* Lines 596–618:
  `IsSimpleInH`, `isSimpleInH_of_mem_deg_two`, `three_mul_even_isCycle_length_add_twelve_le`,
  `three_mul_small_isCycle_length_add_twelve_le`.
* Lines 622–635 (`\label{cutvertices}`, large cycle in `G`):
  `two_mul_add_three_le_three_mul_cutVertices_deg_two`,
  `exists_large_isCycle_of_bipartite_commonCards`.
-/

public section

namespace Papers.arxiv_2311_16665

open SimpleGraph

/-! ### 4. Simple Vertices in `H`, Even Cycles, and Cut Vertices (`main.tex:596-627`) -/

private lemma exists_two_neighbors_of_degree_two {U : Type*} [Fintype U]
    {X : SimpleGraph U} [DecidableRel X.Adj] {w : U} (hdeg : X.degree w = 2) :
    ∃ a b : U, a ≠ b ∧ X.Adj w a ∧ X.Adj w b ∧ ∀ z, X.Adj w z ↔ z = a ∨ z = b := by
  classical
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_two] at hdeg
  obtain ⟨a, b, hab, heq⟩ := hdeg
  have hmem : ∀ z, X.Adj w z ↔ z = a ∨ z = b := fun z ↦ by
    rw [← mem_neighborFinset, heq, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨a, b, hab, (hmem a).mpr (Or.inl rfl), (hmem b).mpr (Or.inr rfl), hmem⟩

private lemma exists_path_between_neighbors_of_isCycle_deg_two {U : Type*}
    {X : SimpleGraph U} {w a b : U}
    (hab : a ≠ b) (hmem_nbr : ∀ z, X.Adj w z ↔ z = a ∨ z = b)
    {u₀ : U} {c : X.Walk u₀ u₀} (hc : c.IsCycle) (hw : w ∈ c.support) :
    ∃ P : X.Walk a b, P.IsPath ∧ P.length + 2 = c.length ∧ w ∉ P.support ∧
      ∀ z, z ∈ P.support → z ∈ c.support := by
  classical
  let c' : X.Walk w w := c.rotate w hw
  have hc' : c'.IsCycle := hc.rotate hw
  have hlen' : c'.length = c.length := Walk.length_rotate c w hw
  have h3 := hc.three_le_length
  have hsupp_rot : ∀ z, z ∈ c'.support → z ∈ c.support := fun z hz ↦ by
    rw [walk_support_eq_cons c'] at hz
    exact (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hw) fun hzt ↦
      List.mem_of_mem_tail (((Walk.support_rotate c w hw).mem_iff).mp hzt)
  cases h_cons : c' with
  | nil => have : c'.length = 0 := by simp [h_cons]
           omega
  | @cons _ x₁ _ hadj₁ p =>
    have hc'_copy := hc'; rw [h_cons, Walk.cons_isCycle_iff] at hc'_copy
    obtain ⟨hp_path, hnot_edge⟩ := hc'_copy
    cases hrev : p.reverse with
    | nil =>
      have hp0 : p.length = 0 := by have := congrArg Walk.length hrev; simpa using this
      have : c'.length = 1 := by simp [h_cons, hp0]
      omega
    | @cons _ x₂ _ hadj₂ r =>
      let q : X.Walk x₁ x₂ := r.reverse
      have hq_path : q.IsPath := by
        have hrp := hp_path.reverse; rw [hrev] at hrp; exact hrp.of_cons.reverse
      have hq_len : q.length + 2 = c.length := by
        have := congrArg Walk.length hrev
        simp only [Walk.length_reverse, Walk.length_cons] at this
        have hc_len : c'.length = p.length + 1 := by simp [h_cons]
        rw [Walk.length_reverse]; omega
      have hw_not_q : w ∉ q.support := by
        have hrp := hp_path.reverse; rw [hrev] at hrp; have hnd := hrp.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd; exact fun hm ↦ hnd.1 (by simpa [q] using hm)
      have hq_sub : ∀ z, z ∈ q.support → z ∈ c.support := fun z hz ↦ by
        apply hsupp_rot; rw [h_cons, Walk.support_cons]; apply List.mem_cons_of_mem
        rw [← List.mem_reverse, ← Walk.support_reverse, hrev, Walk.support_cons]
        exact List.mem_cons_of_mem _ (by simpa [q, Walk.support_reverse] using hz)
      have hx₁_ne_x₂ : x₁ ≠ x₂ := fun heq ↦ by
        subst heq; apply hnot_edge; rw [← List.mem_reverse, ← Walk.edges_reverse, hrev]; simp
      rcases (hmem_nbr x₁).mp hadj₁ with rfl | rfl <;>
        rcases (hmem_nbr x₂).mp hadj₂ with rfl | rfl
      · exact absurd rfl hx₁_ne_x₂
      · exact ⟨q, hq_path, hq_len, hw_not_q, hq_sub⟩
      · exact ⟨q.reverse, hq_path.reverse, by simp [hq_len],
          by simpa [Walk.support_reverse] using hw_not_q,
          fun z hz ↦ hq_sub z (by simpa [Walk.support_reverse] using hz)⟩
      · exact absurd rfl hx₁_ne_x₂

/-- A vertex `w` of `H` is *simple* (in the sense of Section 6 for `H`) if `H.degree w = 2` and `w`
does not lie in any even cycle of `H`. -/
def IsSimpleInH {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (w : W) : Prop :=
  H.degree w = 2 ∧ ∀ (u : W) (c : H.Walk u u), c.IsCycle → Even c.length → w ∉ c.support

theorem isSimpleInH_def {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (w : W) :
    IsSimpleInH H w =
      (H.degree w = 2 ∧ ∀ (u : W) (c : H.Walk u u), c.IsCycle → Even c.length → w ∉ c.support) := by
  unfold IsSimpleInH; rfl

@[simp, grind =]
theorem isSimpleInH_iff {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] {w : W} :
    IsSimpleInH H w ↔
      H.degree w = 2 ∧ ∀ (u : W) (c : H.Walk u u), c.IsCycle → Even c.length → w ∉ c.support := by
  unfold IsSimpleInH; rfl

/-- Every vertex `w` of degree `2` in non-bipartite `H` corresponding to a common card with a
bipartite graph `G` is simple in `H`. -/
theorem isSimpleInH_of_mem_deg_two {V W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    (hG : G.IsBipartite) (hH : ¬ H.IsBipartite)
    {v : V} {w : W} (hiso : Nonempty (G.deleteVertex v ≃g H.deleteVertex w))
    (hdeg : H.degree w = 2) :
    IsSimpleInH H w := by
  rw [isSimpleInH_iff]; refine ⟨hdeg, fun u C hC hC_even hwC ↦ ?_⟩
  obtain ⟨w₀, L_cyc, hL_cyc, hL_odd, -⟩ := H.exists_oddGirth_eq_length hH
  have hwL : w ∈ L_cyc.support := mem_support_odd_isCycle_of_commonCard hG hiso hL_cyc hL_odd
  obtain ⟨a, b, hab, hwa, hwb, hnbr⟩ := exists_two_neighbors_of_degree_two hdeg
  obtain ⟨P_L, -, hPL_len, hw_not_PL, -⟩ :=
    exists_path_between_neighbors_of_isCycle_deg_two hab hnbr hL_cyc hwL
  obtain ⟨P_C, -, hPC_len, hw_not_PC, -⟩ :=
    exists_path_between_neighbors_of_isCycle_deg_two hab hnbr hC hwC
  have ha : a ≠ w := fun h ↦ H.loopless.irrefl w (h ▸ hwa)
  have hb : b ≠ w := fun h ↦ H.loopless.irrefl w (h ▸ hwb)
  obtain ⟨e⟩ := hiso
  let emb : H.deleteVertex w ↪g G := e.symm.toEmbedding.trans (deleteVertexEmbedding G v)
  let closedW : G.Walk (emb ⟨a, ha⟩) (emb ⟨a, ha⟩) :=
    ((liftWalkDeleteVertex P_L ha hb hw_not_PL).append
      (liftWalkDeleteVertex P_C ha hb hw_not_PC).reverse).map emb.toHom
  have heven_W : Even closedW.length := (isBipartite_iff_forall_walk_even.mp hG) _ closedW
  simp only [closedW, Walk.length_map, Walk.length_append, Walk.length_reverse,
    liftWalkDeleteVertex_length] at heven_W
  obtain ⟨k₁, hk₁⟩ := hL_odd; obtain ⟨k₂, hk₂⟩ := hC_even; obtain ⟨k₃, hk₃⟩ := heven_W; omega

/-- Every even cycle `C` in `H` has length at most `n / 3 - 4` (`3 * C.length + 12 ≤ n`). -/
theorem three_mul_even_isCycle_length_add_twelve_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {n k : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hG : G.IsBipartite) (hH : ¬ H.IsBipartite) (hk : 5 * n + 12 ≤ 6 * k)
    (hGH : G.HasCommonCards H k)
    {u : W} {C : H.Walk u u} (hC : C.IsCycle) (hC_even : Even C.length) :
    3 * C.length + 12 ≤ n := by
  classical
  obtain ⟨S, T, φ, hScard, hiso⟩ := (G.hasCommonCards_iff H k).mp hGH
  let T₂ := T.filter fun w ↦ H.degree w = 2
  have hT₂ : 2 * n + 12 ≤ 3 * T₂.card :=
    two_mul_add_twelve_le_three_mul_deg_two_cards hV hW hG hH hk φ hScard hiso
  have hdisj : Disjoint C.support.toFinset T₂ := Finset.disjoint_left.mpr fun w hwC hwT₂ ↦ by
    obtain ⟨hwT, hdeg⟩ := Finset.mem_filter.mp hwT₂
    exact (isSimpleInH_of_mem_deg_two hG hH (commonCard_iso_symm φ hiso w hwT) hdeg).2 u C hC
      hC_even (List.mem_toFinset.mp hwC)
  have hle : (C.support.toFinset ∪ T₂).card ≤ n := hW ▸ Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, support_toFinset_card_of_isCycle hC] at hle; omega

/-- Every small cycle `C` in `G` (`C.length < k`) satisfies `3 * C.length + 12 ≤ n`. -/
theorem three_mul_small_isCycle_length_add_twelve_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {n k : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hG : G.IsBipartite) (hH : ¬ H.IsBipartite) (hk : 5 * n + 12 ≤ 6 * k)
    (hGH : G.HasCommonCards H k)
    {u : V} {C : G.Walk u u} (hC : C.IsCycle) (hC_lt : C.length < k) :
    3 * C.length + 12 ≤ n := by
  have hC_even : Even C.length := (isBipartite_iff_forall_walk_even.mp hG) u C
  obtain ⟨w, C_H, hCH, hlen⟩ :=
    (exists_isCycle_length_iff_of_lt_commonCards hGH hC_lt).mp ⟨u, C, hC, rfl⟩
  exact hlen ▸ three_mul_even_isCycle_length_add_twelve_le hV hW hG hH hk hGH hCH (hlen ▸ hC_even)

private lemma isCutVertex_of_degree_two_no_cycle {U : Type*} [Fintype U]
    {Y : SimpleGraph U} [DecidableRel Y.Adj] {u : U}
    (hdeg : Y.degree u = 2) (hnocyc : ∀ (z : U) (c : Y.Walk z z), c.IsCycle → u ∉ c.support) :
    Y.IsCutVertex u := by
  have := Classical.typeDecidableEq U
  obtain ⟨a, b, hab, hua, hub, -⟩ := exists_two_neighbors_of_degree_two hdeg
  have hau : a ≠ u := fun h ↦ Y.loopless.irrefl u (h ▸ hua)
  have hbu : b ≠ u := fun h ↦ Y.loopless.irrefl u (h ▸ hub)
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨a, b, hau, hbu, ⟨Walk.cons hua.symm (Walk.cons hub .nil)⟩, fun p ↦ ?_⟩
  by_contra hnot
  have hc := isCycle_cons_concat p.bypass_isPath hab
    (fun h ↦ hnot (p.support_bypass_subset_support h)) hua hub
  exact hnocyc u _ hc (Walk.start_mem_support _)

private lemma card_no_cycle_deg_two_commonCard {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] {n k : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hG : G.IsBipartite) (hH : ¬ H.IsBipartite) (hk : 5 * n + 12 ≤ 6 * k)
    {S : Finset V} {T : Finset W} (φ : S ≃ T) (hScard : S.card = k)
    (hiso : ∀ x : S, Nonempty (G.deleteVertex x.1 ≃g H.deleteVertex (φ x).1)) (v : S) :
    ∃ U₀ : Finset {x : V // x ≠ v.1}, 2 * n + 3 ≤ 3 * U₀.card ∧
      ∀ u ∈ U₀, (G.deleteVertex v.1).degree u = 2 ∧
        ∀ (z : {x : V // x ≠ v.1}) (c : (G.deleteVertex v.1).Walk z z),
          c.IsCycle → u ∉ c.support := by
  classical
  let T₂ := T.filter fun w ↦ H.degree w = 2
  have hT₂ : 2 * n + 12 ≤ 3 * T₂.card :=
    two_mul_add_twelve_le_three_mul_deg_two_cards hV hW hG hH hk φ hScard hiso
  obtain ⟨w₀, L_cyc, hL_cyc, hL_odd, hL_min⟩ := H.exists_oddGirth_eq_length hH
  let g : Fin L_cyc.length ↪ W := ⟨cycVert L_cyc, cycVert_injective hL_cyc⟩
  let V_L : Finset W := Finset.univ.map g
  have hT_sub : T ⊆ V_L := fun w hw ↦ by
    obtain ⟨i, rfl⟩ := exists_cycVert_of_mem_support hL_cyc
      (mem_support_odd_isCycle_of_commonCard hG (commonCard_iso_symm φ hiso w hw) hL_cyc hL_odd)
    exact Finset.mem_map_of_mem g (Finset.mem_univ i)
  let wv : W := (φ v).1
  obtain ⟨iw, -, hwv_eq⟩ := Finset.mem_map.mp (hT_sub (φ v).2)
  have hdeg_VL : (H.neighborFinset wv ∩ V_L).card = 2 := by
    change (H.neighborFinset (φ v).1 ∩ V_L).card = 2; rw [← hwv_eq]
    exact card_neighborFinset_inter_cycle_eq_two hL_cyc
      (adj_cycVert_oddGirth_iff hL_cyc hL_odd hL_min) iw
  have h1_T₂' := Finset.card_sdiff_add_card_inter (T₂.erase wv) (H.neighborFinset wv ∩ V_L)
  set T₂' := (T₂.erase wv) \ (H.neighborFinset wv ∩ V_L)
  have hT₂'_card : 2 * n + 3 ≤ 3 * T₂'.card := by
    have h2 : ((T₂.erase wv) ∩ (H.neighborFinset wv ∩ V_L)).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hdeg_VL)
    have h3 : T₂.card ≤ (T₂.erase wv).card + 1 := by
      by_cases hm : wv ∈ T₂
      · rw [Finset.card_erase_of_mem hm]; have := Finset.card_pos.mpr ⟨wv, hm⟩; omega
      · rw [Finset.erase_eq_of_notMem hm]; omega
    omega
  obtain ⟨ev⟩ := hiso v
  let emb : {w // w ∈ T₂'} ↪ {x : V // x ≠ v.1} :=
    ⟨fun w ↦ ev.symm ⟨w.1, (Finset.mem_erase.mp (Finset.mem_sdiff.mp w.2).1).1⟩,
      fun a b h ↦ Subtype.ext (by simpa using ev.symm.injective h)⟩
  refine ⟨T₂'.attach.map emb, by simp; omega, fun u hu ↦ ?_⟩
  obtain ⟨⟨w, hw⟩, -, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨hwer, hwnn⟩ := Finset.mem_sdiff.mp hw
  obtain ⟨hw_ne, hwT₂⟩ := Finset.mem_erase.mp hwer
  obtain ⟨hwT, hdeg_w⟩ := Finset.mem_filter.mp hwT₂
  have hnot_adj : ¬ H.Adj wv w := fun hadj ↦ hwnn (Finset.mem_inter.mpr
    ⟨(H.mem_neighborFinset _ _).mpr hadj, hT_sub hwT⟩)
  refine ⟨?_, ?_⟩
  · change (G.deleteVertex v.1).degree (ev.symm ⟨w, hw_ne⟩) = 2
    rw [ev.symm.degree_eq, degree_deleteVertex_eq,
      ite_eq_right_iff.mpr fun h ↦ (hnot_adj h).elim, hdeg_w]
  · intro z c hc hmem
    have heven_c : Even c.length := by
      let valG : G.deleteVertex v.1 →g G := ⟨Subtype.val, id⟩
      have := (isBipartite_iff_forall_walk_even.mp hG) z.1 (c.map valG)
      rwa [Walk.length_map] at this
    let valH : H.deleteVertex wv →g H := ⟨Subtype.val, id⟩
    let fH : G.deleteVertex v.1 →g H := valH.comp ev.toHom
    have hcH := (isCycle_map_iff_of_injective fH (Subtype.val_injective.comp ev.injective)).mpr hc
    have hw_mem : w ∈ (c.map fH).support := by
      rw [Walk.support_map]
      have hf_eq : fH (emb ⟨w, hw⟩) = w := by change (ev (ev.symm ⟨w, hw_ne⟩)).1 = w; simp
      exact hf_eq ▸ List.mem_map_of_mem hmem
    exact (isSimpleInH_of_mem_deg_two hG hH (commonCard_iso_symm φ hiso w hwT) hdeg_w).2 _
      (c.map fH) hcH (by rwa [Walk.length_map]) hw_mem

/-- Every common card `G.deleteVertex v` (`v ∈ S`) in a `k`-card common subdeck
(`5 * n + 12 ≤ 6 * k`) contains at least `(2n + 3) / 3` cut vertices of degree `2`. -/
theorem two_mul_add_three_le_three_mul_cutVertices_deg_two {V W : Type*} [Fintype V]
    [DecidableEq V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    {n k : ℕ} (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hG : G.IsBipartite) (hH : ¬ H.IsBipartite) (hk : 5 * n + 12 ≤ 6 * k)
    {S : Finset V} {T : Finset W} (φ : S ≃ T) (hScard : S.card = k)
    (hiso : ∀ x : S, Nonempty (G.deleteVertex x.1 ≃g H.deleteVertex (φ x).1)) (v : S)
    [DecidablePred (G.deleteVertex v.1).IsCutVertex] :
    2 * n + 3 ≤ 3 * (Finset.univ.filter fun u : {x : V // x ≠ v.1} ↦
      (G.deleteVertex v.1).degree u = 2 ∧ (G.deleteVertex v.1).IsCutVertex u).card := by
  obtain ⟨U₀, hU₀_card, hU₀_prop⟩ :=
    card_no_cycle_deg_two_commonCard hV hW hG hH hk φ hScard hiso v
  have hsub : U₀ ⊆ Finset.univ.filter fun u : {x : V // x ≠ v.1} ↦
      (G.deleteVertex v.1).degree u = 2 ∧ (G.deleteVertex v.1).IsCutVertex u := fun u hu ↦ by
    obtain ⟨hdeg, hnocyc⟩ := hU₀_prop u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg,
      isCutVertex_of_degree_two_no_cycle hdeg hnocyc⟩
  have hle := Finset.card_le_card hsub; omega

/-! ### 5. Existence of a Large Cycle in `G` (`main.tex:630-635`) -/

private lemma card_connectedComponent_deleteVertex_of_deg_two_no_cycle {U : Type*} [Fintype U]
    {X : SimpleGraph U} [DecidableRel X.Adj] {v : U}
    (hdeg : X.degree v = 2) (hnocyc : ∀ (z : U) (c : X.Walk z z), c.IsCycle → v ∉ c.support) :
    Nat.card (X.deleteVertex v).ConnectedComponent = Nat.card X.ConnectedComponent + 1 := by
  classical
  obtain ⟨a, b, hab, hva, hvb, hnbr⟩ := exists_two_neighbors_of_degree_two hdeg
  have ha : a ≠ v := fun h ↦ X.loopless.irrefl v (h ▸ hva)
  have hb : b ≠ v := fun h ↦ X.loopless.irrefl v (h ▸ hvb)
  let valX : X.deleteVertex v →g X := ⟨Subtype.val, id⟩
  let π : (X.deleteVertex v).ConnectedComponent → X.ConnectedComponent :=
    ConnectedComponent.lift (fun u ↦ X.connectedComponentMk u.1)
      (fun u₁ u₂ p _ ↦ ConnectedComponent.eq.mpr ⟨p.map valX⟩)
  let c_a := (X.deleteVertex v).connectedComponentMk ⟨a, ha⟩
  let c_b := (X.deleteVertex v).connectedComponentMk ⟨b, hb⟩
  let c_v := X.connectedComponentMk v
  have hca_ne_cb : c_a ≠ c_b := fun heq ↦ by
    obtain ⟨p, hp, -⟩ := (ConnectedComponent.exact heq).exists_path_of_dist
    have hq : (p.map valX).IsPath := hp.map Subtype.val_injective
    have hv_not : v ∉ (p.map valX).support := fun hm ↦ by
      rw [Walk.support_map] at hm
      obtain ⟨⟨y, hy⟩, -, hy_eq⟩ := List.mem_map.mp hm; exact hy hy_eq
    exact hnocyc v _ (isCycle_cons_concat hq hab hv_not hva hvb) (Walk.start_mem_support _)
  have h_walk : ∀ (y : U) (P : X.Walk v y), P.IsPath → (hy : y ≠ v) →
      (X.deleteVertex v).connectedComponentMk ⟨y, hy⟩ = c_a ∨
      (X.deleteVertex v).connectedComponentMk ⟨y, hy⟩ = c_b := by
    intro y P hP hy; cases P with
    | nil => exact absurd rfl hy
    | @cons _ z _ hadj_vz Q =>
      have hv_not_Q : v ∉ Q.support := (List.nodup_cons.mp hP.support_nodup).1
      have hz : z ≠ v := fun h ↦ X.loopless.irrefl v (h ▸ hadj_vz)
      have hmk : (X.deleteVertex v).connectedComponentMk ⟨y, hy⟩ =
          (X.deleteVertex v).connectedComponentMk ⟨z, hz⟩ :=
        ConnectedComponent.eq.mpr ⟨(liftWalkDeleteVertex Q hz hy hv_not_Q).reverse⟩
      exact ((hnbr z).mp hadj_vz).imp (fun h ↦ by subst h; exact hmk)
        (fun h ↦ by subst h; exact hmk)
  have h_to_ab : ∀ u : {x : U // x ≠ v}, X.connectedComponentMk u.1 = c_v →
      (X.deleteVertex v).connectedComponentMk u = c_a ∨
      (X.deleteVertex v).connectedComponentMk u = c_b := fun u hu ↦ by
    obtain ⟨P, hP, -⟩ := (ConnectedComponent.exact hu.symm).exists_path_of_dist
    exact h_walk u.1 P hP u.2
  let Ψ : (X.deleteVertex v).ConnectedComponent → Option X.ConnectedComponent :=
    fun c ↦ if c = c_b then none else some (π c)
  have hbij : Function.Bijective Ψ := by
    refine ⟨fun c₁ c₂ hΨ ↦ ?_, fun y ↦ ?_⟩
    · dsimp [Ψ] at hΨ
      by_cases h1 : c₁ = c_b <;> by_cases h2 : c₂ = c_b <;>
        simp only [h1, h2, ↓reduceIte, Option.some.injEq, reduceCtorEq] at hΨ
      · exact h1.trans h2.symm
      · induction c₁ using ConnectedComponent.ind with | h u₁ =>
        induction c₂ using ConnectedComponent.ind with | h u₂ =>
        change X.connectedComponentMk u₁.1 = X.connectedComponentMk u₂.1 at hΨ
        obtain ⟨P, -, -⟩ := (ConnectedComponent.exact hΨ).exists_path_of_dist
        by_cases hvP : v ∈ P.support
        · have hu₁v : X.connectedComponentMk u₁.1 = c_v := by
            obtain ⟨r, hr, -⟩ := Walk.mem_support_iff_exists_getVert.mp hvP
            exact ConnectedComponent.eq.mpr ⟨(P.take r).copy rfl hr⟩
          rcases h_to_ab u₁ hu₁v with ha1 | hb1 <;>
            rcases h_to_ab u₂ (hΨ.symm.trans hu₁v) with ha2 | hb2
          · exact ha1.trans ha2.symm
          · exact absurd hb2 h2
          · exact absurd hb1 h1
          · exact absurd hb1 h1
        · exact ConnectedComponent.eq.mpr ⟨liftWalkDeleteVertex P u₁.2 u₂.2 hvP⟩
    · cases y with
      | none => exact ⟨c_b, by simp [Ψ]⟩
      | some d =>
        by_cases hdv : d = c_v
        · refine ⟨c_a, ?_⟩
          simp only [Ψ, ite_eq_right_iff.mpr fun h ↦ (hca_ne_cb h).elim, Option.some.injEq]
          exact (ConnectedComponent.eq.mpr ⟨Walk.cons hva.symm .nil⟩).trans hdv.symm
        · induction d using ConnectedComponent.ind with | h x =>
          have hxv : x ≠ v := fun h ↦ hdv (h ▸ rfl)
          refine ⟨(X.deleteVertex v).connectedComponentMk ⟨x, hxv⟩, ?_⟩
          have hneb : (X.deleteVertex v).connectedComponentMk ⟨x, hxv⟩ ≠ c_b := fun h ↦
            hdv ((congrArg π h).trans (ConnectedComponent.eq.mpr ⟨Walk.cons hvb.symm .nil⟩))
          simp [Ψ, hneb, π]
  rw [Nat.card_congr (Equiv.ofBijective Ψ hbij), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_option]

private lemma card_connectedComponent_deleteVertex_eq_of_deg_two_cycle {U : Type*} [Fintype U]
    {X : SimpleGraph U} [DecidableRel X.Adj] {w u₀ : U} {c : X.Walk u₀ u₀}
    (hdeg : X.degree w = 2) (hc : c.IsCycle) (hw : w ∈ c.support) :
    Nat.card (X.deleteVertex w).ConnectedComponent = Nat.card X.ConnectedComponent := by
  obtain ⟨a, b, hab, hwa, hwb, hnbr⟩ := exists_two_neighbors_of_degree_two hdeg
  obtain ⟨P, -, -, hw_not_P, -⟩ :=
    exists_path_between_neighbors_of_isCycle_deg_two hab hnbr hc hw
  refine card_connectedComponent_deleteVertex_eq_of_adj_reachable X ⟨a, hwa⟩ fun x y hwx hwy ↦ ?_
  rcases (hnbr x.1).mp hwx with hx | hx <;> rcases (hnbr y.1).mp hwy with hy | hy
  · rw [Subtype.ext (hx.trans hy.symm)]
  · exact ⟨(liftWalkDeleteVertex P (hx ▸ x.2) (hy ▸ y.2) hw_not_P).copy
      (Subtype.ext hx.symm) (Subtype.ext hy.symm)⟩
  · exact ⟨(liftWalkDeleteVertex P (hy ▸ y.2) (hx ▸ x.2) hw_not_P).reverse.copy
      (Subtype.ext hx.symm) (Subtype.ext hy.symm)⟩
  · rw [Subtype.ext (hx.trans hy.symm)]

/-- If `n`-vertex graphs `G` (bipartite) and `H` (non-bipartite) share `k` common cards with
`5 * n + 12 ≤ 6 * k`, then `G` contains a cycle of length at least `k`. -/
theorem exists_large_isCycle_of_bipartite_commonCards {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {n k : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hG : G.IsBipartite) (hH : ¬ H.IsBipartite) (hk : 5 * n + 12 ≤ 6 * k)
    (hGH : G.HasCommonCards H k) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ k ≤ c.length := by
  classical
  by_contra hno_large
  have hsmall_all : ∀ (u : V) (c : G.Walk u u), c.IsCycle → 3 * c.length + 12 ≤ n :=
    fun u c hc ↦ three_mul_small_isCycle_length_add_twelve_le hV hW hG hH hk hGH hc
      (by by_contra hge; exact hno_large ⟨u, c, hc, by omega⟩)
  have hedge := card_edgeFinset_eq_of_bipartite_commonCards hV hW hG hH hk hGH
  obtain ⟨S, T, φ, hScard, hiso⟩ := (G.hasCommonCards_iff H k).mp hGH
  have hk_le_n : k ≤ n := hV ▸ hScard ▸ Finset.card_le_univ S
  let T₂ := T.filter fun w ↦ H.degree w = 2
  have hT₂ : 2 * n + 12 ≤ 3 * T₂.card :=
    two_mul_add_twelve_le_three_mul_deg_two_cards hV hW hG hH hk φ hScard hiso
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < T₂.card)
  obtain ⟨hw₀T, hdeg_w₀⟩ := Finset.mem_filter.mp hw₀
  let v₀S : S := φ.symm ⟨w₀, hw₀T⟩
  have hdeg_v₀ : G.degree v₀S.1 = 2 := by
    rw [degree_eq_of_deleteVertex_iso hedge (commonCard_iso_symm φ hiso w₀ hw₀T), hdeg_w₀]
  obtain ⟨U₀, hU₀_card, hU₀_prop⟩ :=
    card_no_cycle_deg_two_commonCard hV hW hG hH hk φ hScard hiso v₀S
  let U₀_V : Finset V := U₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hU₀V_card : U₀_V.card = U₀.card := by simp [U₀_V]
  obtain ⟨a, b, hab, hv₀a, hv₀b, hnbr_v₀⟩ := exists_two_neighbors_of_degree_two hdeg_v₀
  have ha_ne : a ≠ v₀S.1 := fun h ↦ G.loopless.irrefl _ (h ▸ hv₀a)
  have hb_ne : b ≠ v₀S.1 := fun h ↦ G.loopless.irrefl _ (h ▸ hv₀b)
  let CutG := Finset.univ.filter fun v : V ↦
    G.degree v = 2 ∧ ∀ (u : V) (c : G.Walk u u), c.IsCycle → v ∉ c.support
  have hCutG_card : n + 9 ≤ 3 * CutG.card := by
    by_cases hreach : (G.deleteVertex v₀S.1).Reachable ⟨a, ha_ne⟩ ⟨b, hb_ne⟩
    · obtain ⟨P₀, hP₀_path, -⟩ := hreach.exists_path_of_dist
      let valG : G.deleteVertex v₀S.1 →g G := ⟨Subtype.val, id⟩
      let P₀' : G.Walk a b := P₀.map valG
      have hP₀'_path : P₀'.IsPath := hP₀_path.map Subtype.val_injective
      have hv₀_not_P₀' : v₀S.1 ∉ P₀'.support := fun hm ↦ by
        rw [Walk.support_map] at hm; obtain ⟨⟨y, hy⟩, -, rfl⟩ := List.mem_map.mp hm; exact hy rfl
      have hlen₀ := hsmall_all v₀S.1 _ (isCycle_cons_concat hP₀'_path hab hv₀_not_P₀' hv₀a hv₀b)
      simp only [Walk.length_cons, Walk.length_concat] at hlen₀
      have hP₀'_card : P₀'.support.toFinset.card = P₀'.length + 1 := by
        rw [List.toFinset_card_of_nodup hP₀'_path.support_nodup, Walk.length_support]
      have hsub : U₀_V \ P₀'.support.toFinset ⊆ CutG := fun x hx ↦ by
        obtain ⟨hxU, hxnotP⟩ := Finset.mem_sdiff.mp hx
        rw [List.mem_toFinset] at hxnotP
        obtain ⟨z, hz_mem, rfl⟩ := Finset.mem_map.mp hxU
        obtain ⟨hdeg_z, hnocyc_z⟩ := hU₀_prop z hz_mem
        have hnot_adj : ¬ G.Adj v₀S.1 z.1 := fun hadj ↦ by
          rcases (hnbr_v₀ z.1).mp hadj with h | h
          · exact hxnotP (h ▸ P₀'.start_mem_support)
          · exact hxnotP (h ▸ P₀'.end_mem_support)
        have hdeg_Gz : G.degree z.1 = 2 := by
          rwa [degree_deleteVertex_eq, ite_eq_right_iff.mpr fun h ↦ (hnot_adj h).elim] at hdeg_z
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg_Gz, fun u C hC hzC ↦ ?_⟩
        by_cases hv₀C : v₀S.1 ∈ C.support
        · obtain ⟨Q', hQ'_path, hQ'_len, hv₀_not_Q', hQ'_sub⟩ :=
            exists_path_between_neighbors_of_isCycle_deg_two hab hnbr_v₀ hC hv₀C
          have hC_eq : insert v₀S.1 Q'.support.toFinset = C.support.toFinset :=
            Finset.eq_of_subset_of_card_le
              (fun y hy ↦ by
                rcases Finset.mem_insert.mp hy with rfl | hyQ
                · exact List.mem_toFinset.mpr hv₀C
                · exact List.mem_toFinset.mpr (hQ'_sub y (List.mem_toFinset.mp hyQ)))
              (by rw [support_toFinset_card_of_isCycle hC,
                Finset.card_insert_of_notMem (List.mem_toFinset.not.mpr hv₀_not_Q'),
                List.toFinset_card_of_nodup hQ'_path.support_nodup, Walk.length_support]; omega)
          have hz_in_Q' : z.1 ∈ Q'.support := by
            have := Finset.mem_insert.mp (hC_eq.symm ▸ List.mem_toFinset.mpr hzC)
            exact this.elim (fun h ↦ absurd h z.2) List.mem_toFinset.mp
          let Q := liftWalkDeleteVertex Q' ha_ne hb_ne hv₀_not_Q'
          have hQ_path : Q.IsPath := liftWalkDeleteVertex_isPath hQ'_path ha_ne hb_ne hv₀_not_Q'
          have hz_in_Q : z ∈ Q.support := by
            rw [← List.mem_map_of_injective Subtype.val_injective, liftWalkDeleteVertex_support_map]
            exact hz_in_Q'
          have hz_not_P₀ : z ∉ P₀.support := fun hm ↦
            hxnotP (by rw [Walk.support_map]; exact List.mem_map_of_mem hm)
          obtain ⟨idx, hidx_eq, hidx_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz_in_Q
          have hidx_pos : 0 < idx := by
            by_contra h0; replace h0 : idx = 0 := by omega
            rw [h0, Walk.getVert_zero] at hidx_eq; exact hz_not_P₀ (hidx_eq ▸ P₀.start_mem_support)
          have hidx_lt : idx < Q.length := by
            by_contra hge; replace hge : idx = Q.length := by omega
            rw [hge, Walk.getVert_length] at hidx_eq; exact hz_not_P₀ (hidx_eq ▸ P₀.end_mem_support)
          set u₁ := Q.getVert (idx - 1); set u₂ := Q.getVert (idx + 1)
          have hzu₁ : (G.deleteVertex v₀S.1).Adj z u₁ := by
            have h := Q.adj_getVert_succ (i := idx - 1) (by omega)
            rw [show idx - 1 + 1 = idx by omega, hidx_eq] at h; exact h.symm
          have hzu₂ : (G.deleteVertex v₀S.1).Adj z u₂ :=
            hidx_eq ▸ Q.adj_getVert_succ (i := idx) hidx_lt
          have hu₁_ne_u₂ : u₁ ≠ u₂ := fun heq ↦ by
            have := hQ_path.getVert_injOn (show idx - 1 ∈ {t | t ≤ Q.length} by simp; omega)
              (show idx + 1 ∈ {t | t ≤ Q.length} by simp; omega) heq; omega
          let W₁ : (G.deleteVertex v₀S.1).Walk u₁ ⟨a, ha_ne⟩ :=
            (Q.take (idx - 1)).reverse.copy rfl rfl
          let W₂ : (G.deleteVertex v₀S.1).Walk ⟨b, hb_ne⟩ u₂ :=
            (Q.drop (idx + 1)).reverse.copy rfl rfl
          let W_av := W₁.append (P₀.append W₂)
          have hz_not_W : z ∉ W_av.support := by
            intro hm
            rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hm
            rcases hm with hm₁ | hmP | hm₂
            · rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hm₁
              obtain ⟨r, hr_eq, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp hm₁
              rw [Walk.take_length, Nat.min_eq_left (by omega)] at hr_le
              rw [Walk.take_getVert, Nat.min_eq_right (by omega)] at hr_eq
              have := hQ_path.getVert_injOn (show r ∈ {t | t ≤ Q.length} by simp; omega)
                (show idx ∈ {t | t ≤ Q.length} by simp; omega) (hr_eq.trans hidx_eq.symm); omega
            · exact hz_not_P₀ hmP
            · rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hm₂
              obtain ⟨r, hr_eq, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp hm₂
              rw [Walk.drop_length] at hr_le; rw [Walk.drop_getVert] at hr_eq
              have := hQ_path.getVert_injOn (show idx + 1 + r ∈ {t | t ≤ Q.length} by simp; omega)
                (show idx ∈ {t | t ≤ Q.length} by simp; omega) (hr_eq.trans hidx_eq.symm); omega
          exact hnocyc_z z _ (isCycle_cons_concat W_av.bypass_isPath hu₁_ne_u₂
            (fun h ↦ hz_not_W (W_av.support_bypass_subset_support h)) hzu₁ hzu₂)
            (Walk.start_mem_support _)
        · have hu_ne : u ≠ v₀S.1 := fun h ↦ hv₀C (h ▸ C.start_mem_support)
          have hx_lift : z ∈ (liftWalkDeleteVertex C hu_ne hu_ne hv₀C).support := by
            rw [← List.mem_map_of_injective Subtype.val_injective, liftWalkDeleteVertex_support_map]
            exact hzC
          exact hnocyc_z _ _ (liftWalkDeleteVertex_isCycle hC hu_ne hv₀C) hx_lift
      have hle := Finset.card_le_card hsub
      have hsd := Finset.card_sdiff_add_card_inter U₀_V P₀'.support.toFinset
      have hinter : (U₀_V ∩ P₀'.support.toFinset).card ≤ P₀'.support.toFinset.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    · have hno_v₀_cyc : ∀ (u : V) (C : G.Walk u u), C.IsCycle → v₀S.1 ∉ C.support :=
        fun u C hC hv₀C ↦ by
          obtain ⟨Q', -, -, hv₀_not_Q', -⟩ :=
            exists_path_between_neighbors_of_isCycle_deg_two hab hnbr_v₀ hC hv₀C
          exact hreach ⟨liftWalkDeleteVertex Q' ha_ne hb_ne hv₀_not_Q'⟩
      have hsub : U₀_V \ ({a, b} : Finset V) ⊆ CutG := fun x hx ↦ by
        obtain ⟨hxU, hxab⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨z, hz_mem, rfl⟩ := Finset.mem_map.mp hxU
        obtain ⟨hdeg_z, hnocyc_z⟩ := hU₀_prop z hz_mem
        have hnot_adj : ¬ G.Adj v₀S.1 z.1 := fun hadj ↦ hxab (by
          rcases (hnbr_v₀ z.1).mp hadj with h | h <;> simp [h])
        have hdeg_Gz : G.degree z.1 = 2 := by
          rwa [degree_deleteVertex_eq, ite_eq_right_iff.mpr fun h ↦ (hnot_adj h).elim] at hdeg_z
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg_Gz, fun u C hC hzC ↦ ?_⟩
        have hv₀C := hno_v₀_cyc u C hC
        have hu_ne : u ≠ v₀S.1 := fun h ↦ hv₀C (h ▸ C.start_mem_support)
        have hx_lift : z ∈ (liftWalkDeleteVertex C hu_ne hu_ne hv₀C).support := by
          rw [← List.mem_map_of_injective Subtype.val_injective, liftWalkDeleteVertex_support_map]
          exact hzC
        exact hnocyc_z _ _ (liftWalkDeleteVertex_isCycle hC hu_ne hv₀C) hx_lift
      have hle := Finset.card_le_card hsub
      have hsd := Finset.card_sdiff_add_card_inter U₀_V ({a, b} : Finset V)
      have hinter : (U₀_V ∩ ({a, b} : Finset V)).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
      omega
  obtain ⟨uL, L_cyc, hL_cyc, hL_odd, hL_min⟩ := H.exists_oddGirth_eq_length hH
  let S₂ := S.filter fun v ↦ G.degree v = 2
  have hS₂_iff : ∀ v : S, v.1 ∈ S₂ ↔ (φ v).1 ∈ T₂ := fun v ↦ by
    simp only [S₂, T₂, Finset.mem_filter, v.2, (φ v).2, true_and]
    rw [degree_eq_of_deleteVertex_iso hedge (hiso v)]
  have hS₂_card : S₂.card = T₂.card := Finset.card_bij
    (fun v hv ↦ (φ ⟨v, (Finset.mem_filter.mp hv).1⟩).1)
    (fun v hv ↦ (hS₂_iff ⟨v, (Finset.mem_filter.mp hv).1⟩).mp hv)
    (fun v₁ _ v₂ _ h ↦ congrArg Subtype.val (φ.injective (Subtype.ext h)))
    (fun w hw ↦ ⟨(φ.symm ⟨w, (Finset.mem_filter.mp hw).1⟩).1,
      (hS₂_iff (φ.symm ⟨w, (Finset.mem_filter.mp hw).1⟩)).mpr (by simpa using hw), by simp⟩)
  have hcard_H_eq : ∀ v : S, v.1 ∈ S₂ →
      Nat.card (G.deleteVertex v.1).ConnectedComponent = Nat.card H.ConnectedComponent := by
    intro v hv; obtain ⟨ev⟩ := hiso v
    rw [Nat.card_congr ev.connectedComponentEquiv,
      card_connectedComponent_deleteVertex_eq_of_deg_two_cycle
        (Finset.mem_filter.mp ((hS₂_iff v).mp hv)).2 hL_cyc
        (mem_support_odd_isCycle_of_commonCard hG (hiso v) hL_cyc hL_odd)]
  obtain ⟨v₁, hv₁_inter⟩ := (Finset.card_pos (s := S₂ ∩ CutG)).mp (by
    have := Finset.card_union_add_card_inter S₂ CutG
    have : (S₂ ∪ CutG).card ≤ n := hV ▸ Finset.card_le_univ _; omega)
  obtain ⟨hv₁S₂, hv₁Cut⟩ := Finset.mem_inter.mp hv₁_inter
  obtain ⟨hdeg_v₁, hnocyc_v₁⟩ := (Finset.mem_filter.mp hv₁Cut).2
  have hcomp_diff : Nat.card H.ConnectedComponent = Nat.card G.ConnectedComponent + 1 :=
    (hcard_H_eq ⟨v₁, (Finset.mem_filter.mp hv₁S₂).1⟩ hv₁S₂).symm.trans
      (card_connectedComponent_deleteVertex_of_deg_two_no_cycle hdeg_v₁ hnocyc_v₁)
  have hS₂_sub_CutG : S₂ ⊆ CutG := fun v hvS₂ ↦ by
    obtain ⟨hvS, hdeg_v⟩ := Finset.mem_filter.mp hvS₂
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg_v, fun u C hC hvC ↦ ?_⟩
    have h1 := card_connectedComponent_deleteVertex_eq_of_deg_two_cycle hdeg_v hC hvC
    have h2 : Nat.card (G.deleteVertex v).ConnectedComponent = Nat.card H.ConnectedComponent :=
      hcard_H_eq ⟨v, hvS⟩ hvS₂
    omega
  let c_L := H.connectedComponentMk uL
  let VL_comp := c_L.supp.toFinset
  set M_L := VL_comp.card
  have hL_le_ML : L_cyc.length ≤ M_L := by
    rw [← support_toFinset_card_of_isCycle hL_cyc]
    refine Finset.card_le_card fun w hw ↦ ?_
    rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff]
    obtain ⟨r, rfl, -⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hw)
    exact ConnectedComponent.eq.mpr ⟨(L_cyc.take r).reverse⟩
  have hk_le_L : k ≤ L_cyc.length := hL_min ▸ commonCards_le_oddGirth hG hH hGH
  have hML_le_n : M_L ≤ n := hW ▸ Finset.card_le_univ VL_comp
  have hG_giant : ∀ v : S₂, ∃ cv : (G.deleteVertex v.1).ConnectedComponent,
      cv.supp.toFinset.card = M_L - 1 := fun v ↦ by
    have hvS : v.1 ∈ S := (Finset.mem_filter.mp v.2).1
    let w := (φ ⟨v.1, hvS⟩).1
    have hwT₂ : w ∈ T₂ := (hS₂_iff ⟨v.1, hvS⟩).mp v.2
    obtain ⟨hwT, hdeg_w⟩ := Finset.mem_filter.mp hwT₂
    have hwL := mem_support_odd_isCycle_of_commonCard hG (hiso ⟨v.1, hvS⟩) hL_cyc hL_odd
    have hwcL : w ∈ c_L.supp := by
      rw [ConnectedComponent.mem_supp_iff]
      obtain ⟨r, hr, -⟩ := Walk.mem_support_iff_exists_getVert.mp hwL
      exact ConnectedComponent.eq.mpr ⟨((L_cyc.take r).copy rfl hr).reverse⟩
    obtain ⟨a', b', hab', hwa', hwb', hnbr_w⟩ := exists_two_neighbors_of_degree_two hdeg_w
    obtain ⟨P_ab, -, -, hw_not_Pab, -⟩ :=
      exists_path_between_neighbors_of_isCycle_deg_two hab' hnbr_w hL_cyc hwL
    have ha'_ne : a' ≠ w := fun h ↦ H.loopless.irrefl w (h ▸ hwa')
    have hb'_ne : b' ≠ w := fun h ↦ H.loopless.irrefl w (h ▸ hwb')
    have hab_reach : (H.deleteVertex w).Reachable ⟨a', ha'_ne⟩ ⟨b', hb'_ne⟩ :=
      ⟨liftWalkDeleteVertex P_ab ha'_ne hb'_ne hw_not_Pab⟩
    let cw := (H.deleteVertex w).connectedComponentMk ⟨a', ha'_ne⟩
    have hsupp_eq : cw.supp.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩ =
        VL_comp.erase w := by
      ext x; simp only [VL_comp, Finset.mem_map, Set.mem_toFinset, Finset.mem_erase,
        ConnectedComponent.mem_supp_iff, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨⟨y, hy⟩, hy_cw, hyx⟩ ↦ ⟨hyx ▸ hy, ?_⟩, fun ⟨hxw, hxcL⟩ ↦ ⟨⟨x, hxw⟩, ?_, rfl⟩⟩
      · subst hyx; obtain ⟨p⟩ := ConnectedComponent.exact hy_cw
        exact (ConnectedComponent.eq.mpr ⟨p.map ⟨Subtype.val, id⟩⟩).trans
          ((ConnectedComponent.eq.mpr ⟨Walk.cons hwa'.symm .nil⟩).trans
            ((ConnectedComponent.mem_supp_iff c_L w).mp hwcL))
      · obtain ⟨P, hP, -⟩ := (ConnectedComponent.exact
          (((ConnectedComponent.mem_supp_iff c_L w).mp hwcL).trans hxcL.symm)).exists_path_of_dist
        cases P with
        | nil => exact absurd rfl hxw.symm
        | @cons _ z _ hadj_wz Q =>
          have hw_not_Q : w ∉ Q.support := (List.nodup_cons.mp hP.support_nodup).1
          have hz_ne : z ≠ w := fun h ↦ H.loopless.irrefl w (h ▸ hadj_wz)
          have hxz : (H.deleteVertex w).Reachable ⟨x, hxw⟩ ⟨z, hz_ne⟩ :=
            ⟨(liftWalkDeleteVertex Q hz_ne hxw hw_not_Q).reverse⟩
          rcases (hnbr_w z).mp hadj_wz with rfl | rfl
          · exact ConnectedComponent.eq.mpr hxz
          · exact ConnectedComponent.eq.mpr (hxz.trans hab_reach.symm)
    obtain ⟨ev⟩ := hiso ⟨v.1, hvS⟩
    let cv := ev.symm.connectedComponentEquiv cw
    refine ⟨cv, ?_⟩
    have hbij_card : cv.supp.toFinset.card = cw.supp.toFinset.card := by
      have hcard := Nat.card_congr (cv.isoEquivSupp ev)
      have hcv_eq : ev.connectedComponentEquiv cv = cw := by simp [cv]
      rw [hcv_eq] at hcard
      simpa [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card'] using hcard
    rw [hbij_card, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hsupp_eq,
      Finset.card_erase_of_mem (Set.mem_toFinset.mpr hwcL)]
  choose cv_map hcv_card using hG_giant
  let A : S₂ → Finset V := fun v ↦
    (cv_map v).supp.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
  have hA_card : ∀ v : S₂, (A v).card = M_L - 1 := fun v ↦ by simp [A, hcv_card v]
  have hv_not_A : ∀ v : S₂, v.1 ∉ A v := fun v hm ↦ by
    obtain ⟨u, -, heq⟩ := Finset.mem_map.mp hm; exact u.2 heq
  have hmem_A_iff : ∀ (v : S₂) (x : {y : V // y ≠ v.1}),
      x.1 ∈ A v ↔ x ∈ (cv_map v).supp := fun v x ↦ by
    simp only [A, Finset.mem_map, Set.mem_toFinset, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ Subtype.ext heq ▸ hu, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hA_reach : ∀ (v : S₂) {x y : {z : V // z ≠ v.1}},
      x.1 ∈ A v → ((G.deleteVertex v.1).Reachable x y ↔ y.1 ∈ A v) := fun v {x y} hx ↦ by
    rw [hmem_A_iff, ConnectedComponent.mem_supp_iff] at hx
    rw [hmem_A_iff, ConnectedComponent.mem_supp_iff, ← hx]
    exact ⟨fun h ↦ ConnectedComponent.eq.mpr h.symm, fun h ↦ ConnectedComponent.exact h.symm⟩
  have hex_adj_A : ∀ v : S₂, ∃ x ∈ A v, G.Adj v.1 x := fun v ↦ by
    by_contra hno; push Not at hno
    have hA_closed : ∀ {x y : V}, G.Walk x y → x ∈ A v → y ∈ A v := by
      intro x y p; induction p with
      | nil => exact id
      | @cons u w _ hadj q ih =>
        intro hu; apply ih
        have huv : u ≠ v.1 := fun h ↦ hv_not_A v (h ▸ hu)
        have hwv : w ≠ v.1 := fun h ↦ hno u hu (h ▸ hadj.symm)
        exact (hA_reach v (x := ⟨u, huv⟩) (y := ⟨w, hwv⟩) hu).mp
          ⟨Walk.cons (show (G.deleteVertex v.1).Adj ⟨u, huv⟩ ⟨w, hwv⟩ from hadj) .nil⟩
    obtain ⟨u₀, hu₀_inter⟩ := (Finset.card_pos (s := S₂ ∩ A v)).mp (by
      have := Finset.card_union_add_card_inter S₂ (A v)
      have : (S₂ ∪ A v).card ≤ n := hV ▸ Finset.card_le_univ _
      have := hA_card v; omega)
    obtain ⟨hu₀S₂, hu₀Av⟩ := Finset.mem_inter.mp hu₀_inter
    let uS : S₂ := ⟨u₀, hu₀S₂⟩
    obtain ⟨z₀, hz₀_inter⟩ := (Finset.card_pos (s := A v ∩ A uS)).mp (by
      have := Finset.card_union_add_card_inter (A v) (A uS)
      have : (A v ∪ A uS).card ≤ n := hV ▸ Finset.card_le_univ _
      have := hA_card v; have := hA_card uS; omega)
    obtain ⟨hz₀Av, hz₀Au⟩ := Finset.mem_inter.mp hz₀_inter
    have hsub : A uS ⊆ (A v).erase u₀ := fun y hy ↦ by
      have hyu : y ≠ u₀ := fun h ↦ hv_not_A uS (by subst h; exact hy)
      have hzu : z₀ ≠ u₀ := fun h ↦ hv_not_A uS (by subst h; exact hz₀Au)
      obtain ⟨p⟩ := (hA_reach uS (x := ⟨z₀, hzu⟩) (y := ⟨y, hyu⟩) hz₀Au).mpr hy
      exact Finset.mem_erase.mpr ⟨hyu, hA_closed (p.map ⟨Subtype.val, id⟩) hz₀Av⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu₀Av, hA_card uS, hA_card v] at hle; omega
  have hex_b : ∀ v : S₂, ∃ b : {y : V // y ≠ v.1}, G.Adj v.1 b.1 ∧ b.1 ∉ A v := fun v ↦ by
    obtain ⟨hdeg_v, hnocyc_v⟩ := (Finset.mem_filter.mp (hS₂_sub_CutG v.2)).2
    obtain ⟨a', b', hab', hva', hvb', -⟩ := exists_two_neighbors_of_degree_two hdeg_v
    have ha'_ne : a' ≠ v.1 := fun h ↦ G.loopless.irrefl _ (h ▸ hva')
    have hb'_ne : b' ≠ v.1 := fun h ↦ G.loopless.irrefl _ (h ▸ hvb')
    by_cases ha'A : a' ∈ A v
    · refine ⟨⟨b', hb'_ne⟩, hvb', fun hb'A ↦ ?_⟩
      obtain ⟨p, hp, -⟩ := ((hA_reach v (x := ⟨a', ha'_ne⟩) (y := ⟨b', hb'_ne⟩) ha'A).mpr
        hb'A).exists_path_of_dist
      have hq : (p.map ⟨Subtype.val, id⟩).IsPath := hp.map Subtype.val_injective
      have hv_not : v.1 ∉ (p.map ⟨Subtype.val, id⟩).support := fun hm ↦ by
        rw [Walk.support_map] at hm; obtain ⟨u, -, heq⟩ := List.mem_map.mp hm; exact u.2 heq
      exact hnocyc_v v.1 _ (isCycle_cons_concat hq hab' hv_not hva' hvb') (Walk.start_mem_support _)
    · exact ⟨⟨a', ha'_ne⟩, hva', ha'A⟩
  choose b_of hb_adj hb_notA using hex_b
  let B : S₂ → Finset V := fun v ↦
    (Finset.univ.filter fun y : {z : V // z ≠ v.1} ↦
      (G.deleteVertex v.1).Reachable (b_of v) y).map ⟨Subtype.val, Subtype.val_injective⟩
  let D : S₂ → Finset V := fun v ↦ insert v.1 (B v)
  have hB_mem : ∀ (v : S₂) (y : {z : V // z ≠ v.1}),
      y.1 ∈ B v ↔ (G.deleteVertex v.1).Reachable (b_of v) y := fun v y ↦ by
    simp only [B, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ Subtype.ext heq ▸ hu, fun hy ↦ ⟨y, hy, rfl⟩⟩
  have hA_disj_B : ∀ v : S₂, Disjoint (A v) (B v) := fun v ↦ Finset.disjoint_left.mpr
    fun x hxA hxB ↦ by
      have hxv : x ≠ v.1 := fun h ↦ hv_not_A v (h ▸ hxA)
      exact hb_notA v ((hA_reach v (x := ⟨x, hxv⟩) (y := b_of v) hxA).mp
        (((hB_mem v ⟨x, hxv⟩).mp hxB).symm))
  have hD_card : ∀ v : S₂, 2 ≤ (D v).card := fun v ↦ by
    have hb_in_B : (b_of v).1 ∈ B v := (hB_mem v (b_of v)).mpr Reachable.rfl
    have hv_not_B : v.1 ∉ B v := fun hm ↦ by
      obtain ⟨u, -, heq⟩ := Finset.mem_map.mp hm; exact u.2 heq
    rw [Finset.card_insert_of_notMem hv_not_B]
    have := Finset.card_pos.mpr ⟨(b_of v).1, hb_in_B⟩; omega
  have hv_in_Au : ∀ {u v : S₂}, u ≠ v → v.1 ∈ A u := fun {u v} huv ↦ by
    have huv_val : u.1 ≠ v.1 := Subtype.val_injective.ne huv
    by_contra hv_not_Au
    obtain ⟨z₀, hz₀_inter⟩ := (Finset.card_pos (s := A u ∩ A v)).mp (by
      have := Finset.card_union_add_card_inter (A u) (A v)
      have : (A u ∪ A v).card ≤ n := hV ▸ Finset.card_le_univ _
      have := hA_card u; have := hA_card v; omega)
    obtain ⟨hz₀Au, hz₀Av⟩ := Finset.mem_inter.mp hz₀_inter
    have hzu : z₀ ≠ u.1 := fun h ↦ hv_not_A u (h ▸ hz₀Au)
    have hzv : z₀ ≠ v.1 := fun h ↦ hv_not_A v (h ▸ hz₀Av)
    have hAu_sub_Av : A u ⊆ A v := fun x hxAu ↦ by
      have hxu : x ≠ u.1 := fun h ↦ hv_not_A u (h ▸ hxAu)
      obtain ⟨P⟩ := (hA_reach u (x := ⟨z₀, hzu⟩) (y := ⟨x, hxu⟩) hz₀Au).mpr hxAu
      have hv_not_P : v.1 ∉ (P.map ⟨Subtype.val, id⟩).support := fun hm ↦ by
        rw [Walk.support_map] at hm; obtain ⟨w, hwP, hw_eq⟩ := List.mem_map.mp hm
        obtain ⟨r, hr_eq, -⟩ := Walk.mem_support_iff_exists_getVert.mp hwP
        have hwAu : w.1 ∈ A u :=
          (hA_reach u (x := ⟨z₀, hzu⟩) (y := w) hz₀Au).mp ⟨(P.take r).copy rfl hr_eq⟩
        exact hv_not_Au (hw_eq ▸ hwAu)
      have hxv : x ≠ v.1 := fun h ↦ hv_not_Au (h ▸ hxAu)
      exact (hA_reach v (x := ⟨z₀, hzv⟩) (y := ⟨x, hxv⟩) hz₀Av).mp
        ⟨liftWalkDeleteVertex (P.map ⟨Subtype.val, id⟩) hzv hxv hv_not_P⟩
    obtain ⟨x₁, hx₁Au, hadj_ux₁⟩ := hex_adj_A u
    have hx₁Av : x₁ ∈ A v := hAu_sub_Av hx₁Au
    have hx₁v : x₁ ≠ v.1 := fun h ↦ hv_not_A v (h ▸ hx₁Av)
    have huAv : u.1 ∈ A v :=
      (hA_reach v (x := ⟨x₁, hx₁v⟩) (y := ⟨u.1, huv_val⟩) hx₁Av).mp
        ⟨Walk.cons (show (G.deleteVertex v.1).Adj ⟨x₁, hx₁v⟩ ⟨u.1, huv_val⟩ from hadj_ux₁.symm)
          .nil⟩
    have hle := Finset.card_le_card (Finset.insert_subset huAv hAu_sub_Av)
    rw [Finset.card_insert_of_notMem (hv_not_A u), hA_card u, hA_card v] at hle; omega
  have hDu_sub_Av : ∀ {u v : S₂}, u ≠ v → D u ⊆ A v := fun {u v} huv x hxDu ↦ by
    have huv_val : u.1 ≠ v.1 := Subtype.val_injective.ne huv
    have huAv : u.1 ∈ A v := hv_in_Au huv.symm
    have hvAu : v.1 ∈ A u := hv_in_Au huv
    rcases Finset.mem_insert.mp hxDu with rfl | hxBu
    · exact huAv
    · have hxu : x ≠ u.1 := fun h ↦ by
        obtain ⟨w, -, heq⟩ := Finset.mem_map.mp hxBu; exact w.2 (heq.trans h)
      obtain ⟨P⟩ := (hB_mem u ⟨x, hxu⟩).mp hxBu
      have hv_not_P : v.1 ∉ (P.map ⟨Subtype.val, id⟩).support := fun hm ↦ by
        rw [Walk.support_map] at hm; obtain ⟨w, hwP, hw_eq⟩ := List.mem_map.mp hm
        obtain ⟨r, hr_eq, -⟩ := Walk.mem_support_iff_exists_getVert.mp hwP
        have hwBu : w.1 ∈ B u := (hB_mem u w).mpr ⟨(P.take r).copy rfl hr_eq⟩
        exact Finset.disjoint_left.mp (hA_disj_B u) hvAu (hw_eq ▸ hwBu)
      have hbv : (b_of u).1 ≠ v.1 := fun h ↦
        Finset.disjoint_left.mp (hA_disj_B u) hvAu (h ▸ (hB_mem u (b_of u)).mpr Reachable.rfl)
      have hxv : x ≠ v.1 := fun h ↦
        Finset.disjoint_left.mp (hA_disj_B u) hvAu (h ▸ hxBu)
      have hbuAv : (b_of u).1 ∈ A v :=
        (hA_reach v (x := ⟨u.1, huv_val⟩) (y := ⟨(b_of u).1, hbv⟩) huAv).mp
          ⟨Walk.cons (show (G.deleteVertex v.1).Adj ⟨u.1, huv_val⟩ ⟨(b_of u).1, hbv⟩ from hb_adj u)
            .nil⟩
      exact (hA_reach v (x := ⟨(b_of u).1, hbv⟩) (y := ⟨x, hxv⟩) hbuAv).mp
        ⟨liftWalkDeleteVertex (P.map ⟨Subtype.val, id⟩) hbv hxv hv_not_P⟩
  have hpdisj : (S₂.attach : Set S₂).PairwiseDisjoint D := fun u _ v _ huv ↦
    Finset.disjoint_left.mpr fun x hxDu hxDv ↦ by
      have hxAv := hDu_sub_Av huv hxDu
      rcases Finset.mem_insert.mp hxDv with rfl | hxBv
      · exact hv_not_A v hxAv
      · exact Finset.disjoint_left.mp (hA_disj_B v) hxAv hxBv
  have htot : (S₂.attach.biUnion D).card ≤ n := hV ▸ Finset.card_le_univ _
  rw [Finset.card_biUnion hpdisj] at htot
  have hsum_ge : 2 * S₂.card ≤ ∑ u ∈ S₂.attach, (D u).card := by
    calc 2 * S₂.card = ∑ _u ∈ S₂.attach, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ u ∈ S₂.attach, (D u).card := Finset.sum_le_sum fun u _ ↦ hD_card u
  omega

end Papers.arxiv_2311_16665
