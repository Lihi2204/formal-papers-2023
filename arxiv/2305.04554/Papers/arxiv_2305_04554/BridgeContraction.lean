module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batmend Horoldagva, Chunlei Xu, "On Sombor
   Index of Graphs", arXiv:2305.04554, https://arxiv.org/abs/2305.04554. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04554.Defs

/-!
# Cut-Edge Contraction and Proposition 3.2 for arXiv:2305.04554

This module formalizes Lemma 3.1 (`lemma22`, `main.tex:237-247`) and Proposition 3.2 (`prop1`,
`main.tex:248-253`) of Batmend Horoldagva and Chunlei Xu, *"On Sombor Index of Graphs"*
(`arXiv:2305.04554`), together with the structural invariance properties of `contractAttach`:

- `bridge_no_common_neighbor`, `contractAttach_degrees`, `contractAttach_card_edgeFinset`
- `somborIndex_lt_contractAttach` (**Lemma 3.1**)
- `contractAttach_connected`, `contractAttach_isUnicyclic`, `contractAttach_girth_eq`,
  `contractAttach_cutEdgeCount_eq`
- `all_cutEdges_pendant_of_max_somborIndex` (**Proposition 3.2**)
-/

public section

namespace Papers.arxiv_2305_04554

open SimpleGraph Finset
open scoped Papers.arxiv_2305_04554

section BridgeContraction

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- If `s(u, v)` is a bridge of `G`, then `u` and `v` have no common neighbor. -/
theorem bridge_no_common_neighbor (G : SimpleGraph V) {u v w : V}
    (hbr : G.IsBridge s(u, v)) (huw : G.Adj u w) (hvw : G.Adj v w) : False := by
  have hnr : ¬ (G.deleteEdges {s(u, v)}).Reachable u v := SimpleGraph.isBridge_iff.mp hbr
  have huw' : (G.deleteEdges {s(u, v)}).Adj u w := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨huw, fun h ↦ ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with ⟨_, hwv⟩ | ⟨_, hwu⟩
    · exact hvw.ne hwv.symm
    · exact huw.ne hwu.symm
  have hwv' : (G.deleteEdges {s(u, v)}).Adj w v := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hvw.symm, fun h ↦ ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with ⟨hwu, _⟩ | ⟨hwv, _⟩
    · exact huw.ne hwu.symm
    · exact hvw.ne hwv.symm
  exact hnr (huw'.reachable.trans hwv'.reachable)

/-- Degree formulas for `contractAttach G u v` when `s(u, v)` is a bridge of `G`. -/
theorem contractAttach_degrees (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) (hbr : G.IsBridge s(u, v)) :
    let G' := contractAttach G u v
    G'.degree v = 1 ∧
    G'.degree u = G.degree u + G.degree v - 1 ∧
    ∀ w : V, w ≠ u → w ≠ v → G'.degree w = G.degree w := by
  intro G'
  have hne : u ≠ v := huv.ne
  have hnb_v : G'.neighborFinset v = {u} := by
    ext w
    rw [mem_neighborFinset, Finset.mem_singleton]
    exact contractAttach_adj_v_iff G hne w
  have hdv : G'.degree v = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_v, Finset.card_singleton]
  have hdisj1 : Disjoint ((G.neighborFinset u).erase v) ((G.neighborFinset v).erase u) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [Finset.mem_erase, mem_neighborFinset] at h1 h2
    exact bridge_no_common_neighbor G hbr h1.2 h2.2
  have hnb_u : G'.neighborFinset u =
      insert v (((G.neighborFinset u).erase v) ∪ ((G.neighborFinset v).erase u)) := by
    ext w
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_union, Finset.mem_erase,
      Finset.mem_erase, mem_neighborFinset, mem_neighborFinset]
    by_cases hwu : w = u
    · subst hwu; simp [hne]
    · rw [contractAttach_adj_u_iff G hne hwu]
      by_cases hwv : w = v
      · subst hwv; simp
      · simp [hwv, hwu]
  have hv_nmem : v ∉ ((G.neighborFinset u).erase v) ∪ ((G.neighborFinset v).erase u) := by
    simp
  have hdu : G'.degree u = G.degree u + G.degree v - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_u, Finset.card_insert_of_notMem hv_nmem,
      Finset.card_union_of_disjoint hdisj1,
      Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
      Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm),
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
    have h1 : 1 ≤ G.degree u := Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
    have h2 : 1 ≤ G.degree v := Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
    omega
  refine ⟨hdv, hdu, fun w hwu hwv ↦ ?_⟩
  by_cases hvw : G.Adj v w
  · have huw_nadj : ¬ G.Adj u w := fun huw ↦ bridge_no_common_neighbor G hbr huw hvw
    have hnb_w : G'.neighborFinset w = insert u ((G.neighborFinset w).erase v) := by
      ext t
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, mem_neighborFinset]
      by_cases htu : t = u
      · subst htu
        simp only [true_or, iff_true]
        exact ((contractAttach_adj_u_iff G hne hwu).mpr (Or.inr (Or.inr hvw))).symm
      · by_cases htv : t = v
        · subst htv
          simp only [htu, false_or, ne_eq, not_true_eq_false, false_and, iff_false]
          intro h
          exact hwu ((contractAttach_adj_v_iff G hne w).mp h.symm)
        · simp only [htu, false_or, ne_eq, htv, not_false_eq_true, true_and]
          exact contractAttach_adj_other_iff G hwu hwv htu htv
    have hu_nmem : u ∉ (G.neighborFinset w).erase v := by
      rw [Finset.mem_erase, mem_neighborFinset]
      exact fun h ↦ huw_nadj h.2.symm
    have hv_mem : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr hvw.symm
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_w, Finset.card_insert_of_notMem hu_nmem,
      Finset.card_erase_of_mem hv_mem, SimpleGraph.card_neighborFinset_eq_degree]
    have hpos : 1 ≤ G.degree w := Finset.card_pos.mpr ⟨v, hv_mem⟩
    omega
  · have hnb_w : G'.neighborFinset w = G.neighborFinset w := by
      ext t
      rw [mem_neighborFinset, mem_neighborFinset]
      by_cases htu : t = u
      · subst htu
        constructor
        · intro h
          rcases (contractAttach_adj_u_iff G hne hwu).mp h.symm with rfl | huw | hvw'
          · exact (hwv rfl).elim
          · exact huw.symm
          · exact (hvw hvw').elim
        · intro hwu'
          exact ((contractAttach_adj_u_iff G hne hwu).mpr (Or.inr (Or.inl hwu'.symm))).symm
      · by_cases htv : t = v
        · subst htv
          constructor
          · intro h; exact (hwu ((contractAttach_adj_v_iff G hne w).mp h.symm)).elim
          · intro h; exact (hvw h.symm).elim
        · exact contractAttach_adj_other_iff G hwu hwv htu htv
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_w,
      SimpleGraph.card_neighborFinset_eq_degree]

/-- The edge map `φ : Sym2 V → Sym2 V` sending edges of `G` to edges of `contractAttach G u v`. -/
private def contractEdgeMap (u v : V) (e : Sym2 V) : Sym2 V :=
  if e = s(u, v) then s(u, v)
  else if v ∈ e then Sym2.map (Equiv.swap u v) e
  else e

private lemma contractEdgeMap_mem (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    contractEdgeMap u v e ∈ (contractAttach G u v).edgeFinset := by
  have hne : u ≠ v := huv.ne
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeFinset.mp he
    rw [mem_edgeFinset]
    dsimp only [contractEdgeMap]
    split_ifs with h1 h2
    · exact ((contractAttach_adj_v_iff G hne u).mpr rfl).symm
    · rcases Sym2.mem_iff.mp h2 with rfl | rfl
      · have hbu : b ≠ u := fun h ↦ h1 (by simp [h, Sym2.eq_swap])
        change (contractAttach G u v).Adj (Equiv.swap u v v) (Equiv.swap u v b)
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbu hab.ne.symm]
        exact (contractAttach_adj_u_iff G hne hbu).mpr (Or.inr (Or.inr hab))
      · have hau : a ≠ u := fun h ↦ h1 (by simp [h])
        change (contractAttach G u v).Adj (Equiv.swap u v a) (Equiv.swap u v v)
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hau hab.ne]
        exact ((contractAttach_adj_u_iff G hne hau).mpr (Or.inr (Or.inr hab.symm))).symm
    · have hav : a ≠ v := fun h ↦ h2 (by simp [h])
      have hbv : b ≠ v := fun h ↦ h2 (by simp [h])
      by_cases hau : a = u
      · subst hau
        exact (contractAttach_adj_u_iff G hne hab.ne.symm).mpr (Or.inr (Or.inl hab))
      · by_cases hbu : b = u
        · subst hbu
          exact ((contractAttach_adj_u_iff G hne hab.ne).mpr (Or.inr (Or.inl hab.symm))).symm
        · exact (contractAttach_adj_other_iff G hau hav hbu hbv).mpr hab

omit [Fintype V] in
private lemma contractEdgeMap_swap_ne_uv {u v a b : V} (hne : u ≠ v) (hab : a ≠ b)
    (h1 : s(a, b) ≠ s(u, v)) (h2 : v ∈ s(a, b)) :
    Sym2.map (Equiv.swap u v) s(a, b) ≠ s(u, v) := by
  intro heq
  rcases Sym2.mem_iff.mp h2 with rfl | rfl
  · have hbu : b ≠ u := fun h ↦ h1 (by simp [h, Sym2.eq_swap])
    change s(Equiv.swap u v v, Equiv.swap u v b) = s(u, v) at heq
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbu hab.symm, Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hab.symm h
    · exact hne h
  · have hau : a ≠ u := fun h ↦ h1 (by simp [h])
    change s(Equiv.swap u v a, Equiv.swap u v v) = s(u, v) at heq
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hau hab, Sym2.eq_iff] at heq
    rcases heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hau h
    · exact hab h

private lemma contractEdgeMap_injOn (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) (hbr : G.IsBridge s(u, v)) :
    Set.InjOn (contractEdgeMap u v) (G.edgeFinset : Set (Sym2 V)) := by
  have hne : u ≠ v := huv.ne
  intro e₁ he₁ e₂ he₂ heq
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with
    | _ a₂ b₂ =>
      have hab₁ : G.Adj a₁ b₁ := G.mem_edgeFinset.mp he₁
      have hab₂ : G.Adj a₂ b₂ := G.mem_edgeFinset.mp he₂
      dsimp only [contractEdgeMap] at heq
      by_cases h1 : s(a₁, b₁) = s(u, v) <;> by_cases h2 : s(a₂, b₂) = s(u, v)
      · exact h1.trans h2.symm
      · simp only [h1, h2, ↓reduceIte] at heq
        split_ifs at heq with hv2
        · exact (contractEdgeMap_swap_ne_uv hne hab₂.ne h2 hv2 heq.symm).elim
        · exact (hv2 (heq ▸ by simp)).elim
      · simp only [h1, h2, ↓reduceIte] at heq
        split_ifs at heq with hv1
        · exact (contractEdgeMap_swap_ne_uv hne hab₁.ne h1 hv1 heq).elim
        · exact (hv1 (heq.symm ▸ by simp)).elim
      · simp only [h1, h2, ↓reduceIte] at heq
        by_cases hv1 : v ∈ s(a₁, b₁) <;> by_cases hv2 : v ∈ s(a₂, b₂)
        · simp only [hv1, hv2, ↓reduceIte] at heq
          exact Sym2.map.injective (Equiv.swap u v).injective heq
        · simp only [hv1, hv2, ↓reduceIte] at heq
          exfalso
          rcases Sym2.mem_iff.mp hv1 with rfl | rfl
          · have hb₁u : b₁ ≠ u := fun h ↦ h1 (by simp [h, Sym2.eq_swap])
            change s(Equiv.swap u v v, Equiv.swap u v b₁) = s(a₂, b₂) at heq
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb₁u hab₁.ne.symm,
              Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact bridge_no_common_neighbor G hbr hab₂ hab₁
            · exact bridge_no_common_neighbor G hbr hab₂.symm hab₁
          · have ha₁u : a₁ ≠ u := fun h ↦ h1 (by simp [h])
            change s(Equiv.swap u v a₁, Equiv.swap u v v) = s(a₂, b₂) at heq
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha₁u hab₁.ne,
              Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact bridge_no_common_neighbor G hbr hab₂.symm hab₁.symm
            · exact bridge_no_common_neighbor G hbr hab₂ hab₁.symm
        · simp only [hv1, hv2, ↓reduceIte] at heq
          exfalso
          rcases Sym2.mem_iff.mp hv2 with rfl | rfl
          · have hb₂u : b₂ ≠ u := fun h ↦ h2 (by simp [h, Sym2.eq_swap])
            change s(a₁, b₁) = s(Equiv.swap u v v, Equiv.swap u v b₂) at heq
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb₂u hab₂.ne.symm,
              Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact bridge_no_common_neighbor G hbr hab₁ hab₂
            · exact bridge_no_common_neighbor G hbr hab₁.symm hab₂
          · have ha₂u : a₂ ≠ u := fun h ↦ h2 (by simp [h])
            change s(a₁, b₁) = s(Equiv.swap u v a₂, Equiv.swap u v v) at heq
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha₂u hab₂.ne,
              Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact bridge_no_common_neighbor G hbr hab₁.symm hab₂.symm
            · exact bridge_no_common_neighbor G hbr hab₁ hab₂.symm
        · simp only [hv1, hv2, ↓reduceIte] at heq
          exact heq

/-- Contracting a bridge preserves the edge count `|E(G)|`. -/
theorem contractAttach_card_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) (hbr : G.IsBridge s(u, v)) :
    (contractAttach G u v).edgeFinset.card = G.edgeFinset.card := by
  let G' := contractAttach G u v
  have hne : u ≠ v := huv.ne
  obtain ⟨hdv', hdu', hdother⟩ := contractAttach_degrees G huv hbr
  have hsum1 := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hsum2 := SimpleGraph.sum_degrees_eq_twice_card_edges G'
  have hsum_deg : ∑ w : V, G'.degree w = ∑ w : V, G.degree w := by
    have h1 : ∑ w : V, G'.degree w =
        G'.degree u + G'.degree v + ∑ w ∈ (Finset.univ.erase u).erase v, G'.degree w := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩)]
      ring
    have h2 : ∑ w : V, G.degree w =
        G.degree u + G.degree v + ∑ w ∈ (Finset.univ.erase u).erase v, G.degree w := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩)]
      ring
    rw [h1, h2, hdu', hdv']
    have hrest : ∑ w ∈ (Finset.univ.erase u).erase v, G'.degree w =
        ∑ w ∈ (Finset.univ.erase u).erase v, G.degree w := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rcases Finset.mem_erase.mp hw with ⟨hwv, hwu⟩
      exact hdother w (Finset.mem_erase.mp hwu).1 hwv
    rw [hrest]
    have hpos1 : 1 ≤ G.degree u := Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
    have hpos2 : 1 ≤ G.degree v := Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
    omega
  change G'.edgeFinset.card = G.edgeFinset.card
  omega

private lemma contractEdgeMap_image (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) (hbr : G.IsBridge s(u, v)) :
    G.edgeFinset.image (contractEdgeMap u v) = (contractAttach G u v).edgeFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    exact contractEdgeMap_mem G huv he'
  · rw [Finset.card_image_of_injOn (contractEdgeMap_injOn G huv hbr),
      contractAttach_card_edgeFinset G huv hbr]

/-- **Lemma 3.1 (`lemma22`, `main.tex:237-247`)**: Let `G` be a graph and `uv` be a non-pendent
cut edge of `G` (`2 ≤ G.degree u` and `2 ≤ G.degree v`). Then
`G.somborIndex < (contractAttach G u v).somborIndex`. -/
theorem somborIndex_lt_contractAttach (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) (hbr : G.IsBridge s(u, v))
    (hdu2 : 2 ≤ G.degree u) (hdv2 : 2 ≤ G.degree v) :
    G.somborIndex < (contractAttach G u v).somborIndex := by
  let G' := contractAttach G u v
  obtain ⟨hdv', hdu', hdother⟩ := contractAttach_degrees G huv hbr
  rw [somborIndex_eq_sum_edgeFinset G, somborIndex_eq_sum_edgeFinset G',
    ← contractEdgeMap_image G huv hbr, Finset.sum_image (contractEdgeMap_injOn G huv hbr)]
  apply Finset.sum_lt_sum
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := G.mem_edgeFinset.mp he
      dsimp only [contractEdgeMap]
      split_ifs with h1 h2
      · rw [h1]
        change somborTerm (G.degree u) (G.degree v) ≤ somborTerm (G'.degree u) (G'.degree v)
        rw [somborTerm_def, somborTerm_def]
        apply Real.sqrt_le_sqrt
        rw [hdu', hdv']
        have h1' : ((G.degree u + G.degree v - 1 : ℕ) : ℝ) =
            (G.degree u : ℝ) + (G.degree v : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [h1']
        have hu2' : (2 : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast hdu2
        have hv2' : (2 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hdv2
        nlinarith
      · rcases Sym2.mem_iff.mp h2 with rfl | rfl
        · have hbu : b ≠ u := fun h ↦ h1 (by simp [h, Sym2.eq_swap])
          change somborTerm (G.degree v) (G.degree b) ≤
            somborTerm (G'.degree (Equiv.swap u v v)) (G'.degree (Equiv.swap u v b))
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbu hab.ne.symm, hdu',
            hdother b hbu hab.ne.symm]
          exact somborTerm_mono (by omega) le_rfl
        · have hau : a ≠ u := fun h ↦ h1 (by simp [h])
          change somborTerm (G.degree a) (G.degree v) ≤
            somborTerm (G'.degree (Equiv.swap u v a)) (G'.degree (Equiv.swap u v v))
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hau hab.ne, hdu',
            hdother a hau hab.ne]
          exact somborTerm_mono le_rfl (by omega)
      · have hav : a ≠ v := fun h ↦ h2 (by simp [h])
        have hbv : b ≠ v := fun h ↦ h2 (by simp [h])
        have hda : G.degree a ≤ G'.degree a := by
          by_cases hau : a = u
          · subst hau; rw [hdu']; omega
          · rw [hdother a hau hav]
        have hdb : G.degree b ≤ G'.degree b := by
          by_cases hbu : b = u
          · subst hbu; rw [hdu']; omega
          · rw [hdother b hbu hbv]
        exact somborTerm_mono hda hdb
  · refine ⟨s(u, v), G.mem_edgeFinset.mpr huv, ?_⟩
    simp only [contractEdgeMap, ↓reduceIte]
    change somborTerm (G.degree u) (G.degree v) < somborTerm (G'.degree u) (G'.degree v)
    rw [somborTerm_def, somborTerm_def, hdu', hdv']
    apply Real.sqrt_lt_sqrt (by positivity)
    have h1' : ((G.degree u + G.degree v - 1 : ℕ) : ℝ) =
        (G.degree u : ℝ) + (G.degree v : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1']
    have hu2' : (2 : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast hdu2
    have hv2' : (2 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hdv2
    nlinarith

omit [Fintype V] [DecidableEq V] in
/-- Contracting a cut edge `uv` onto `u` and attaching `v` as a pendent vertex preserves
connectedness. -/
theorem contractAttach_connected (G : SimpleGraph V) {u v : V}
    (hconn : G.Connected) (huv : G.Adj u v) :
    (contractAttach G u v).Connected := by
  classical
  let G' := contractAttach G u v
  have hne : u ≠ v := huv.ne
  have huv' : G'.Adj u v := ((contractAttach_adj_v_iff G hne u).mpr rfl).symm
  have hmap : ∀ a b : V, G.Adj a b →
      G'.Reachable (if a = v then u else a) (if b = v then u else b) := by
    intro a b hab
    by_cases hav : a = v
    · subst hav
      by_cases hbu : b = u
      · subst hbu; simp [hne]
      · simp only [↓reduceIte, hab.ne.symm]
        exact ((contractAttach_adj_u_iff G hne hbu).mpr (Or.inr (Or.inr hab))).reachable
    · by_cases hbv : b = v
      · subst hbv
        by_cases hau : a = u
        · subst hau; simp [hne]
        · simp only [hav, ↓reduceIte]
          exact ((contractAttach_adj_u_iff G hne hau).mpr
            (Or.inr (Or.inr hab.symm))).symm.reachable
      · simp only [hav, hbv, ↓reduceIte]
        by_cases hau : a = u
        · subst hau
          exact ((contractAttach_adj_u_iff G hne hab.ne.symm).mpr (Or.inr (Or.inl hab))).reachable
        · by_cases hbu : b = u
          · subst hbu
            exact ((contractAttach_adj_u_iff G hne hab.ne).mpr
              (Or.inr (Or.inl hab.symm))).symm.reachable
          · exact ((contractAttach_adj_other_iff G hau hav hbu hbv).mpr hab).reachable
  have hwalk : ∀ a b : V, G.Reachable a b →
      G'.Reachable (if a = v then u else a) (if b = v then u else b) := by
    intro a b hr
    obtain ⟨p⟩ := hr
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hmap _ _ hadj).trans ih
  have : Nonempty V := hconn.nonempty
  refine SimpleGraph.Connected.mk fun a b ↦ ?_
  have h1 : G'.Reachable a (if a = v then u else a) := by
    split_ifs with h
    · subst h; exact huv'.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  have h2 : G'.Reachable (if b = v then u else b) b := by
    split_ifs with h
    · subst h; exact huv'.reachable
    · exact SimpleGraph.Reachable.refl _
  exact h1.trans ((hwalk a b (hconn a b)).trans h2)

/-- Contracting a bridge preserves unicyclicity. -/
theorem contractAttach_isUnicyclic (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huni : G.IsUnicyclic) (huv : G.Adj u v) (hbr : G.IsBridge s(u, v)) :
    (contractAttach G u v).IsUnicyclic :=
  ⟨contractAttach_connected G huni.1 huv,
    (contractAttach_card_edgeFinset G huv hbr).trans huni.2⟩

omit [DecidableEq V] in
private lemma not_mem_cycle_of_degree_one {H : SimpleGraph V} [DecidableRel H.Adj] {v a : V}
    (hdeg1 : H.degree v = 1) (p : H.Walk a a) (hp : p.IsCycle) : v ∉ p.support := fun hv ↦ by
  have h2 := SimpleGraph.two_le_degree_of_mem_cycle_support hp hv
  omega

private lemma cycle_correspondence_G_to_G' (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) (hbr : G.IsBridge s(u, v)) {a : V} (p : G.Walk a a) (hp : p.IsCycle) :
    ∃ (b : V) (q : (contractAttach G u v).Walk b b),
      q.IsCycle ∧ q.length = p.length ∧
      ∀ e ∈ G.edgeFinset, e ∈ p.edges → contractEdgeMap u v e ∈ q.edges := by
  let G' := contractAttach G u v
  have hne : u ≠ v := huv.ne
  let inVSide : V → Prop := fun w ↦ (G.deleteEdges {s(u, v)}).Reachable v w
  have hv_inV : inVSide v := SimpleGraph.Reachable.refl v
  have hu_notV : ¬ inVSide u := fun h ↦ SimpleGraph.isBridge_iff.mp hbr h.symm
  have hne_p : s(u, v) ∉ p.edges :=
    (SimpleGraph.isBridge_iff_forall_cycle_notMem (G.mem_edgeSet.mpr huv)).mp hbr p hp
  have hall_same : ∀ w ∈ p.support, (inVSide w ↔ inVSide a) := by
    intro w hw
    have hwalk_aw : (G.deleteEdges {s(u, v)}).Reachable a w := by
      let r := p.takeUntil w hw
      refine ⟨r.toDeleteEdges {s(u, v)} fun e' he' ↦ ?_⟩
      simp only [Set.mem_singleton_iff]
      rintro rfl
      exact hne_p (SimpleGraph.Walk.edges_takeUntil_subset_edges p hw he')
    exact ⟨fun hw' ↦ hw'.trans hwalk_aw.symm, fun ha' ↦ ha'.trans hwalk_aw⟩
  by_cases haV : inVSide a
  · have hu_nmem : u ∉ p.support := fun hu ↦ hu_notV ((hall_same u hu).mpr haV)
    have hadj_swap : ∀ {x y : V}, x ∈ p.support → y ∈ p.support → G.Adj x y →
        G'.Adj (Equiv.swap u v x) (Equiv.swap u v y) := by
      intro x y hx hy hxy
      have hxu : x ≠ u := fun h ↦ hu_nmem (h ▸ hx)
      have hyu : y ≠ u := fun h ↦ hu_nmem (h ▸ hy)
      by_cases hxv : x = v
      · subst hxv
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyu hxy.ne.symm]
        exact (contractAttach_adj_u_iff G hne hyu).mpr (Or.inr (Or.inr hxy))
      · by_cases hyv : y = v
        · subst hyv
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxu hxv]
          exact ((contractAttach_adj_u_iff G hne hxu).mpr (Or.inr (Or.inr hxy.symm))).symm
        · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_of_ne_of_ne hyu hyv]
          exact (contractAttach_adj_other_iff G hxu hxv hyu hyv).mpr hxy
    have htrans : ∀ {x y : V} (w : G.Walk x y), (∀ z ∈ w.support, z ∈ p.support) →
        ∃ q : G'.Walk (Equiv.swap u v x) (Equiv.swap u v y),
          q.support = w.support.map (Equiv.swap u v) ∧
          q.edges = w.edges.map (Sym2.map (Equiv.swap u v)) ∧ q.length = w.length := by
      intro x y w
      induction w with
      | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl, rfl, rfl⟩
      | @cons x y z hxy w' ih =>
        intro hsub
        have hx := hsub x (List.mem_cons_self ..)
        have hy := hsub y (List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support w'))
        obtain ⟨q', hq's, hq'e, hq'l⟩ := ih (fun t ht ↦ hsub t (List.mem_cons_of_mem x ht))
        exact ⟨SimpleGraph.Walk.cons (hadj_swap hx hy hxy) q', by simp [hq's], by simp [hq'e],
          by simp [hq'l]⟩
    obtain ⟨q, hqs, hqe, hql⟩ := htrans p (fun _ hz ↦ hz)
    have hqcyc : q.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [hqe]; exact hp.edges_nodup.map (Sym2.map.injective (Equiv.swap u v).injective)
      · intro hnil
        have : q.length = 0 := by rw [hnil]; rfl
        have := hp.three_le_length; omega
      · have : q.support.tail = p.support.tail.map (Equiv.swap u v) := by rw [hqs, List.map_tail]
        rw [this]; exact hp.support_nodup.map (Equiv.swap u v).injective
    refine ⟨Equiv.swap u v a, q, hqcyc, hql, fun e' _ he'p ↦ ?_⟩
    rw [hqe, List.mem_map]
    have he'_ne : e' ≠ s(u, v) := fun h ↦ hne_p (h ▸ he'p)
    refine ⟨e', he'p, ?_⟩
    dsimp only [contractEdgeMap]
    split_ifs with h1 h2
    · exact (he'_ne h1).elim
    · rfl
    · induction e' using Sym2.ind with
      | _ x y =>
        have hxu : x ≠ u := fun h ↦
          hu_nmem (h ▸ SimpleGraph.Walk.fst_mem_support_of_mem_edges p he'p)
        have hyu : y ≠ u := fun h ↦
          hu_nmem (h ▸ SimpleGraph.Walk.snd_mem_support_of_mem_edges p he'p)
        have hxv : x ≠ v := fun h ↦ h2 (by simp [h])
        have hyv : y ≠ v := fun h ↦ h2 (by simp [h])
        simp [Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_of_ne_of_ne hyu hyv]
  · have hv_nmem : v ∉ p.support := fun hv ↦ haV ((hall_same v hv).mp hv_inV)
    have hadj_id : ∀ {x y : V}, x ∈ p.support → y ∈ p.support → G.Adj x y → G'.Adj x y := by
      intro x y hx hy hxy
      have hxv : x ≠ v := fun h ↦ hv_nmem (h ▸ hx)
      have hyv : y ≠ v := fun h ↦ hv_nmem (h ▸ hy)
      by_cases hxu : x = u
      · subst hxu
        exact (contractAttach_adj_u_iff G hne hxy.ne.symm).mpr (Or.inr (Or.inl hxy))
      · by_cases hyu : y = u
        · subst hyu
          exact ((contractAttach_adj_u_iff G hne hxy.ne).mpr (Or.inr (Or.inl hxy.symm))).symm
        · exact (contractAttach_adj_other_iff G hxu hxv hyu hyv).mpr hxy
    have htrans : ∀ {x y : V} (w : G.Walk x y), (∀ z ∈ w.support, z ∈ p.support) →
        ∃ q : G'.Walk x y, q.support = w.support ∧ q.edges = w.edges ∧ q.length = w.length := by
      intro x y w
      induction w with
      | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl, rfl, rfl⟩
      | @cons x y z hxy w' ih =>
        intro hsub
        have hx := hsub x (List.mem_cons_self ..)
        have hy := hsub y (List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support w'))
        obtain ⟨q', hq's, hq'e, hq'l⟩ := ih (fun t ht ↦ hsub t (List.mem_cons_of_mem x ht))
        exact ⟨SimpleGraph.Walk.cons (hadj_id hx hy hxy) q', by simp [hq's], by simp [hq'e],
          by simp [hq'l]⟩
    obtain ⟨q, hqs, hqe, hql⟩ := htrans p (fun _ hz ↦ hz)
    have hqcyc : q.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [hqe]; exact hp.edges_nodup
      · intro hnil
        have : q.length = 0 := by rw [hnil]; rfl
        have := hp.three_le_length; omega
      · rw [hqs]; exact hp.support_nodup
    refine ⟨a, q, hqcyc, hql, fun e' _ he'p ↦ ?_⟩
    rw [hqe]
    have he'_ne : e' ≠ s(u, v) := fun h ↦ hne_p (h ▸ he'p)
    have hv_e' : v ∉ e' := by
      induction e' using Sym2.ind with
      | _ x y =>
        intro h
        rcases Sym2.mem_iff.mp h with rfl | rfl
        · exact hv_nmem (SimpleGraph.Walk.fst_mem_support_of_mem_edges p he'p)
        · exact hv_nmem (SimpleGraph.Walk.snd_mem_support_of_mem_edges p he'p)
    simp [contractEdgeMap, he'_ne, hv_e', he'p]

private lemma cycle_correspondence_G'_to_G (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) (hbr : G.IsBridge s(u, v)) {a : V}
    (q : (contractAttach G u v).Walk a a) (hq : q.IsCycle) :
    ∃ (b : V) (p : G.Walk b b), p.IsCycle ∧ p.length = q.length ∧
      ∀ e ∈ G.edgeFinset, contractEdgeMap u v e ∈ q.edges → e ∈ p.edges := by
  let G' := contractAttach G u v
  have hne : u ≠ v := huv.ne
  have hv_q : v ∉ q.support :=
    not_mem_cycle_of_degree_one (contractAttach_degrees G huv hbr).1 q hq
  let inVSide : V → Prop := fun w ↦ (G.deleteEdges {s(u, v)}).Reachable v w
  have hv_inV : inVSide v := SimpleGraph.Reachable.refl v
  have hu_notV : ¬ inVSide u := fun h ↦ SimpleGraph.isBridge_iff.mp hbr h.symm
  have hadj_same_side : ∀ {x y : V}, G.Adj x y → s(x, y) ≠ s(u, v) →
      (inVSide x ↔ inVSide y) := by
    intro x y hxy hnes
    have hxy' : (G.deleteEdges {s(u, v)}).Adj x y := by
      rw [SimpleGraph.deleteEdges_adj]; exact ⟨hxy, hnes⟩
    exact ⟨fun hx ↦ hx.trans hxy'.reachable, fun hy ↦ hy.trans hxy'.symm.reachable⟩
  have hproj : ∀ {x y : V}, G'.Adj x y → x ≠ v → y ≠ v →
      G.Adj x y ∨ (x = u ∧ G.Adj v y) ∨ (y = u ∧ G.Adj v x) := by
    intro x y hxy hxv hyv
    rw [contractAttach_adj] at hxy
    rcases hxy.2 with ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, _, h⟩
    · exact (hyv rfl).elim
    · exact (hxv rfl).elim
    · exact h
  have hwalk_side : ∀ {s t : V} (w : G'.Walk s t),
      (∀ z ∈ w.support, z ≠ u ∧ z ≠ v) → (inVSide s ↔ inVSide t) := by
    intro s t w
    induction w with
    | nil => intro _; exact Iff.rfl
    | @cons s t₁ t₂ hst w' ih =>
      intro hne_w
      have hs := hne_w s (List.mem_cons_self ..)
      have ht₁ := hne_w t₁ (List.mem_cons_of_mem s (SimpleGraph.Walk.start_mem_support w'))
      have hstG : G.Adj s t₁ := (contractAttach_adj_other_iff G hs.1 hs.2 ht₁.1 ht₁.2).mp hst
      have hst_ne : s(s, t₁) ≠ s(u, v) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hs.1 rfl
        · exact hs.2 rfl
      exact (hadj_same_side hstG hst_ne).trans (ih fun z hz ↦ hne_w z (List.mem_cons_of_mem s hz))
  have hside_const : ∀ x y : V, x ∈ q.support → y ∈ q.support → x ≠ u → y ≠ u →
      (inVSide x ↔ inVSide y) := by
    intro x y hx hy hxu hyu
    by_cases huq : u ∈ q.support
    · let r := q.rotate u huq
      have hr : r.IsCycle := (SimpleGraph.Walk.isCycle_rotate huq).mpr hq
      have hxr : x ∈ r.support := (SimpleGraph.Walk.mem_support_rotate_iff q u huq).mpr hx
      have hyr : y ∈ r.support := (SimpleGraph.Walk.mem_support_rotate_iff q u huq).mpr hy
      cases hr_eq : r with
      | nil => exact (hr.ne_nil hr_eq).elim
      | @cons _ w₁ _ _ r1 =>
        have hr1_ne_u : ∀ z ∈ r1.support.dropLast, z ≠ u := by
          intro z hz hzu
          subst z
          have hnd := hr.support_nodup
          rw [hr_eq, SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
          have hlast : r1.support.getLast (SimpleGraph.Walk.support_ne_nil r1) = u :=
            SimpleGraph.Walk.getLast_support r1
          have hsplit : r1.support = r1.support.dropLast ++ [u] := by
            conv_lhs =>
              rw [← List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil r1), hlast]
          rw [hsplit, List.nodup_append] at hnd
          exact hnd.2.2 u hz u (List.mem_singleton_self u) rfl
        have hto_w1 : ∀ z ∈ r.support, z ≠ u → (inVSide w₁ ↔ inVSide z) := by
          intro z hz hzu
          have hzr1 : z ∈ r1.support := by
            rw [hr_eq, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            exact hz.resolve_left hzu
          let w := r1.takeUntil z hzr1
          apply hwalk_side w
          intro t ht
          have htr1 : t ∈ r1.support := SimpleGraph.Walk.support_takeUntil_subset_support r1 hzr1 ht
          have htv : t ≠ v := fun h ↦
            hv_q ((SimpleGraph.Walk.mem_support_rotate_iff q u huq).mp
              (by change v ∈ r.support
                  rw [hr_eq, SimpleGraph.Walk.support_cons]
                  exact List.mem_cons_of_mem u (h ▸ htr1)))
          have htu : t ≠ u := by
            intro htu_eq
            subst t
            have hprefix : w.support <+: r1.support := by
              have hspec := SimpleGraph.Walk.take_spec r1 hzr1
              have hsupp : (w.append (r1.dropUntil z hzr1)).support = r1.support :=
                congrArg SimpleGraph.Walk.support hspec
              rw [SimpleGraph.Walk.support_append] at hsupp
              rw [← hsupp]; exact List.prefix_append _ _
            have hlen_lt : w.support.length < r1.support.length := by
              rcases eq_or_lt_of_le hprefix.length_le with heq | hlt
              · exfalso
                have hweq : w.support = r1.support := hprefix.eq_of_length heq
                have h1 := SimpleGraph.Walk.getLast_support w
                have h2 := SimpleGraph.Walk.getLast_support r1
                have hget_eq : w.support.getLast (SimpleGraph.Walk.support_ne_nil w) =
                    r1.support.getLast (SimpleGraph.Walk.support_ne_nil r1) := by
                  simp [hweq]
                exact hzu (h1.symm.trans (hget_eq.trans h2))
              · exact hlt
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ht
            have hidx_dl : idx < r1.support.dropLast.length := by
              rw [List.length_dropLast]; omega
            have hget_dl : r1.support.dropLast[idx]'hidx_dl = u := by
              rw [List.getElem_dropLast]
              exact (hprefix.getElem hidx).symm.trans hget
            exact hr1_ne_u _ (List.getElem_mem hidx_dl) hget_dl
          exact ⟨htu, htv⟩
        exact (hto_w1 x hxr hxu).symm.trans (hto_w1 y hyr hyu)
    · let w := (q.rotate x hx).takeUntil y
        ((SimpleGraph.Walk.mem_support_rotate_iff q x hx).mpr hy)
      apply hwalk_side w
      intro z hz
      have hzq : z ∈ q.support :=
        (SimpleGraph.Walk.mem_support_rotate_iff q x hx).mp
          (SimpleGraph.Walk.support_takeUntil_subset_support _ _ hz)
      exact ⟨fun h ↦ huq (h ▸ hzq), fun h ↦ hv_q (h ▸ hzq)⟩
  obtain ⟨x₀, hx₀q, hx₀u⟩ : ∃ x₀ ∈ q.support, x₀ ≠ u := by
    cases hq_eq : q with
    | nil => exact (hq.ne_nil hq_eq).elim
    | @cons _ b _ hab _ =>
      by_cases hau : a = u
      · exact ⟨b, List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support _),
          fun h ↦ hab.ne (hau.trans h.symm)⟩
      · exact ⟨a, List.mem_cons_self .., hau⟩
  by_cases hx₀V : inVSide x₀
  · have hallV : ∀ z ∈ q.support, z ≠ u → inVSide z :=
      fun z hz hzu ↦ (hside_const x₀ z hx₀q hz hx₀u hzu).mp hx₀V
    have hadj_back : ∀ {x y : V}, x ∈ q.support → y ∈ q.support → G'.Adj x y →
        G.Adj (Equiv.swap u v x) (Equiv.swap u v y) := by
      intro x y hx hy hxy
      have hxv : x ≠ v := fun h ↦ hv_q (h ▸ hx)
      have hyv : y ≠ v := fun h ↦ hv_q (h ▸ hy)
      by_cases hxu : x = u
      · subst hxu
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxy.ne.symm hyv]
        rcases hproj hxy hne hyv with huy | ⟨_, hvy⟩ | ⟨hyu', _⟩
        · exfalso
          have hy_notV : ¬ inVSide y := fun h ↦ hu_notV ((hadj_same_side huy
            (fun h' ↦ by
              rw [Sym2.eq_iff] at h'
              rcases h' with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact hyv rfl
              · exact hne rfl)).mpr h)
          exact hy_notV (hallV y hy hxy.ne.symm)
        · exact hvy
        · exact (hxy.ne.symm hyu').elim
      · by_cases hyu : y = u
        · subst hyu
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxu hxv]
          rcases hproj hxy hxv hne with hxu' | ⟨hxu'', _⟩ | ⟨_, hvx⟩
          · exfalso
            have hx_notV : ¬ inVSide x := fun h ↦ hu_notV ((hadj_same_side hxu'.symm
              (fun h' ↦ by
                rw [Sym2.eq_iff] at h'
                rcases h' with ⟨_, rfl⟩ | ⟨rfl, _⟩
                · exact hxv rfl
                · exact hne rfl)).mpr h)
            exact hx_notV (hallV x hx hxu)
          · exact (hxu hxu'').elim
          · exact hvx.symm
        · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_of_ne_of_ne hyu hyv]
          exact (contractAttach_adj_other_iff G hxu hxv hyu hyv).mp hxy
    have htrans : ∀ {x y : V} (w : G'.Walk x y), (∀ z ∈ w.support, z ∈ q.support) →
        ∃ p : G.Walk (Equiv.swap u v x) (Equiv.swap u v y),
          p.support = w.support.map (Equiv.swap u v) ∧
          p.edges = w.edges.map (Sym2.map (Equiv.swap u v)) ∧ p.length = w.length := by
      intro x y w
      induction w with
      | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl, rfl, rfl⟩
      | @cons x y z hxy w' ih =>
        intro hsub
        have hx := hsub x (List.mem_cons_self ..)
        have hy := hsub y (List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support w'))
        obtain ⟨p', hp's, hp'e, hp'l⟩ := ih (fun t ht ↦ hsub t (List.mem_cons_of_mem x ht))
        exact ⟨SimpleGraph.Walk.cons (hadj_back hx hy hxy) p', by simp [hp's], by simp [hp'e],
          by simp [hp'l]⟩
    obtain ⟨p, hps, hpe, hpl⟩ := htrans q (fun _ hz ↦ hz)
    have hpcyc : p.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [hpe]; exact hq.edges_nodup.map (Sym2.map.injective (Equiv.swap u v).injective)
      · intro hnil
        have : p.length = 0 := by rw [hnil]; rfl
        have := hq.three_le_length; omega
      · have : p.support.tail = q.support.tail.map (Equiv.swap u v) := by rw [hps, List.map_tail]
        rw [this]; exact hq.support_nodup.map (Equiv.swap u v).injective
    refine ⟨Equiv.swap u v a, p, hpcyc, hpl, fun e he hφe ↦ ?_⟩
    rw [hpe, List.mem_map]
    refine ⟨contractEdgeMap u v e, hφe, ?_⟩
    have heuv : e ≠ s(u, v) := by
      rintro rfl
      simp only [contractEdgeMap, ↓reduceIte] at hφe
      exact hv_q (SimpleGraph.Walk.snd_mem_support_of_mem_edges q hφe)
    dsimp only [contractEdgeMap]
    by_cases hv_e : v ∈ e
    · simp only [heuv, hv_e, ↓reduceIte, Sym2.map_map]
      simp
    · simp only [heuv, hv_e, ↓reduceIte]
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G.Adj x y := G.mem_edgeFinset.mp he
        have hxv : x ≠ v := fun h ↦ hv_e (by simp [h])
        have hyv : y ≠ v := fun h ↦ hv_e (by simp [h])
        have hxu : x ≠ u := by
          rintro rfl
          have hy_notV : ¬ inVSide y := fun h ↦ hu_notV ((hadj_same_side hxy heuv).mpr h)
          have hy_in_q : y ∈ q.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges q
            (by simpa [contractEdgeMap, heuv, hv_e] using hφe)
          exact hy_notV (hallV y hy_in_q hxy.ne.symm)
        have hyu : y ≠ u := by
          rintro rfl
          have hx_notV : ¬ inVSide x := fun h ↦ hu_notV ((hadj_same_side hxy.symm
            (by simpa [Sym2.eq_swap] using heuv)).mpr h)
          have hx_in_q : x ∈ q.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges q
            (by simpa [contractEdgeMap, heuv, hv_e] using hφe)
          exact hx_notV (hallV x hx_in_q hxy.ne)
        simp [Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_of_ne_of_ne hyu hyv]
  · have hallNV : ∀ z ∈ q.support, z ≠ u → ¬ inVSide z :=
      fun z hz hzu hV ↦ hx₀V ((hside_const x₀ z hx₀q hz hx₀u hzu).mpr hV)
    have hadj_back : ∀ {x y : V}, x ∈ q.support → y ∈ q.support → G'.Adj x y → G.Adj x y := by
      intro x y hx hy hxy
      have hxv : x ≠ v := fun h ↦ hv_q (h ▸ hx)
      have hyv : y ≠ v := fun h ↦ hv_q (h ▸ hy)
      rcases hproj hxy hxv hyv with h | ⟨rfl, hvy⟩ | ⟨rfl, hvx⟩
      · exact h
      · exfalso
        have hyV : inVSide y := (hadj_same_side hvy (fun h' ↦ by
          rw [Sym2.eq_iff] at h'
          rcases h' with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hne rfl
          · exact hxy.ne.symm rfl)).mp hv_inV
        exact hallNV y hy hxy.ne.symm hyV
      · exfalso
        have hxV : inVSide x := (hadj_same_side hvx (fun h' ↦ by
          rw [Sym2.eq_iff] at h'
          rcases h' with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hne rfl
          · exact hxy.ne rfl)).mp hv_inV
        exact hallNV x hx hxy.ne hxV
    have htrans : ∀ {x y : V} (w : G'.Walk x y), (∀ z ∈ w.support, z ∈ q.support) →
        ∃ p : G.Walk x y, p.support = w.support ∧ p.edges = w.edges ∧ p.length = w.length := by
      intro x y w
      induction w with
      | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl, rfl, rfl⟩
      | @cons x y z hxy w' ih =>
        intro hsub
        have hx := hsub x (List.mem_cons_self ..)
        have hy := hsub y (List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support w'))
        obtain ⟨p', hp's, hp'e, hp'l⟩ := ih (fun t ht ↦ hsub t (List.mem_cons_of_mem x ht))
        exact ⟨SimpleGraph.Walk.cons (hadj_back hx hy hxy) p', by simp [hp's], by simp [hp'e],
          by simp [hp'l]⟩
    obtain ⟨p, hps, hpe, hpl⟩ := htrans q (fun _ hz ↦ hz)
    have hpcyc : p.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [hpe]; exact hq.edges_nodup
      · intro hnil
        have : p.length = 0 := by rw [hnil]; rfl
        have := hq.three_le_length; omega
      · rw [hps]; exact hq.support_nodup
    refine ⟨a, p, hpcyc, hpl, fun e he hφe ↦ ?_⟩
    rw [hpe]
    have heuv : e ≠ s(u, v) := by
      rintro rfl
      simp only [contractEdgeMap, ↓reduceIte] at hφe
      exact hv_q (SimpleGraph.Walk.snd_mem_support_of_mem_edges q hφe)
    by_cases hv_e : v ∈ e
    · exfalso
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G.Adj x y := G.mem_edgeFinset.mp he
        rcases Sym2.mem_iff.mp hv_e with rfl | rfl
        · have hyu : y ≠ u := fun h ↦ heuv (by simp [h, Sym2.eq_swap])
          have hyV : inVSide y := (hadj_same_side hxy heuv).mp hv_inV
          have hφ_eq : contractEdgeMap u v s(v, y) = s(u, y) := by
            simp [contractEdgeMap, heuv, Equiv.swap_apply_of_ne_of_ne hyu hxy.ne.symm]
          rw [hφ_eq] at hφe
          exact hallNV y (SimpleGraph.Walk.snd_mem_support_of_mem_edges q hφe) hyu hyV
        · have hxu : x ≠ u := fun h ↦ heuv (by simp [h])
          have hxV : inVSide x := (hadj_same_side hxy.symm
            (by simpa [Sym2.eq_swap] using heuv)).mp hv_inV
          have hφ_eq : contractEdgeMap u v s(x, v) = s(x, u) := by
            simp [contractEdgeMap, heuv, Equiv.swap_apply_of_ne_of_ne hxu hxy.ne]
          rw [hφ_eq] at hφe
          exact hallNV x (SimpleGraph.Walk.fst_mem_support_of_mem_edges q hφe) hxu hxV
    · simpa [contractEdgeMap, heuv, hv_e] using hφe

omit [Fintype V] [DecidableEq V] in
/-- Contracting a bridge preserves the girth `G.girth`. -/
theorem contractAttach_girth_eq [Finite V] (G : SimpleGraph V) {u v : V}
    (huv : G.Adj u v) (hbr : G.IsBridge s(u, v)) :
    (contractAttach G u v).girth = G.girth := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have heg : (contractAttach G u v).egirth = G.egirth := by
    apply le_antisymm
    · refine le_of_forall_le fun n hn ↦ ?_
      rw [SimpleGraph.le_egirth] at hn ⊢
      intro a p hp
      obtain ⟨b, q, hq, hlen, _⟩ := cycle_correspondence_G_to_G' G huv hbr p hp
      rw [← hlen]
      exact hn b q hq
    · refine le_of_forall_le fun n hn ↦ ?_
      rw [SimpleGraph.le_egirth] at hn ⊢
      intro a q hq
      obtain ⟨b, p, hp, hlen, _⟩ := cycle_correspondence_G'_to_G G huv hbr q hq
      rw [← hlen]
      exact hn b p hp
  simpa [SimpleGraph.girth] using congrArg ENat.toNat heg

omit [DecidableEq V] in
/-- Contracting a bridge preserves the exact number of cut edges (bridges). -/
theorem contractAttach_cutEdgeCount_eq (G : SimpleGraph V) {u v : V}
    (huv : G.Adj u v) (hbr : G.IsBridge s(u, v)) :
    cutEdgeCount (contractAttach G u v) = cutEdgeCount G := by
  classical
  let G' := contractAttach G u v
  rw [cutEdgeCount_eq G', cutEdgeCount_eq G]
  have hbridge_iff : ∀ e ∈ G.edgeFinset, (G.IsBridge e ↔ G'.IsBridge (contractEdgeMap u v e)) := by
    intro e he
    have he'_mem : contractEdgeMap u v e ∈ G'.edgeSet :=
      G'.mem_edgeFinset.mp (contractEdgeMap_mem G huv he)
    rw [SimpleGraph.isBridge_iff_forall_cycle_notMem (G.mem_edgeFinset.mp he),
      SimpleGraph.isBridge_iff_forall_cycle_notMem he'_mem]
    constructor
    · intro hG a q hq hmem
      obtain ⟨b, p, hp, _, hep⟩ := cycle_correspondence_G'_to_G G huv hbr q hq
      exact hG p hp (hep e he hmem)
    · intro hG' a p hp hmem
      obtain ⟨b, q, hq, _, hmap⟩ := cycle_correspondence_G_to_G' G huv hbr p hp
      exact hG' q hq (hmap e he hmem)
  have himg_br : (G.edgeFinset.filter G.IsBridge).image (contractEdgeMap u v) =
      G'.edgeFinset.filter G'.IsBridge := by
    ext e'
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨e, ⟨he, hbe⟩, rfl⟩
      exact ⟨contractEdgeMap_mem G huv he, (hbridge_iff e he).mp hbe⟩
    · rintro ⟨he', hbe'⟩
      rw [← contractEdgeMap_image G huv hbr, Finset.mem_image] at he'
      rcases he' with ⟨e, he, rfl⟩
      exact ⟨e, ⟨he, (hbridge_iff e he).mpr hbe'⟩, rfl⟩
  rw [← himg_br, Finset.card_image_of_injOn]
  intro e₁ he₁ e₂ he₂ heq
  exact contractEdgeMap_injOn G huv hbr (Finset.mem_filter.mp he₁).1
    (Finset.mem_filter.mp he₂).1 heq

end BridgeContraction

/-- **Proposition 3.2 (`prop1`, `main.tex:248-253`)**: Let `G` be a connected graph of order `n`
with `k` cut edges. If `SO(G)` is maximum in the class of connected graphs of order `n` with `k`
cut edges, then all `k` cut edges of `G` are pendent. -/
theorem all_cutEdges_pendant_of_max_somborIndex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ)
    (hmax : IsMaxSomborIn (fun H ↦ H.Connected ∧ cutEdgeCount H = k) G) :
    ∀ e ∈ G.edgeSet, G.IsBridge e → IsPendantEdge G e := by
  classical
  rw [isMaxSomborIn_def] at hmax
  intro e he hbr
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp he
    rw [isPendantEdge_def]
    refine ⟨he, ?_⟩
    by_contra hnp
    push Not at hnp
    have hdu1 : 1 ≤ G.degree u := Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
    have hdv1 : 1 ≤ G.degree v := Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
    have hdu_ne1 : G.degree u ≠ 1 := fun h ↦ hnp u (by simp) h
    have hdv_ne1 : G.degree v ≠ 1 := fun h ↦ hnp v (by simp) h
    have hdu2 : 2 ≤ G.degree u := by omega
    have hdv2 : 2 ≤ G.degree v := by omega
    let G' := contractAttach G u v
    have hG'_conn : G'.Connected := contractAttach_connected G hmax.1.1 huv
    have hG'_cut : cutEdgeCount G' = k := (contractAttach_cutEdgeCount_eq G huv hbr).trans hmax.1.2
    have hle : G'.somborIndex ≤ G.somborIndex := hmax.2 G' ⟨hG'_conn, hG'_cut⟩
    have hlt : G.somborIndex < G'.somborIndex := somborIndex_lt_contractAttach G huv hbr hdu2 hdv2
    linarith

end Papers.arxiv_2305_04554

end
