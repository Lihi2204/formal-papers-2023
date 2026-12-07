module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, Anthony Perez, "An improved
   kernelization algorithm for Trivially Perfect Editing", arXiv:2306.16899v2,
   https://arxiv.org/abs/2306.16899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16899.Combs

import Mathlib.Tactic.Linarith

/-!
# Rule 4 (`rule:shaft`), Lemma 4 (`lem:shaft`), and Observation 4 (`obs:shaft`)

This module formalizes the shaft reduction rule from Section 3.2 of Dumas and Perez (2023),
*"An improved kernelization algorithm for Trivially Perfect Editing"* (`arXiv:2306.16899v2`):

* `rule4_lift` and **Lemma 4** (`lem_shaft`, including Claims 1–2): safeness of Rule 4 for
  editing, deletion, and completion.
* **Observation 4** (`obs_shaft`): any comb `(C, R)` in an instance reduced under Rules 2 and 4
  satisfies `|C| ≤ 6k + 2`.
-/

public section

namespace Papers.arxiv_2306_16899

open SimpleGraph

universe u

/-- Core lift for **Rule 4** (`rule:shaft`, **Lemma 4** `lem:shaft`, Claims 1 & 2):
removing `C' = ⋃_{p_a ≤ i < l - p_b} C_i` from a comb `(C, R)` with disjoint `(2k + 1)`-packings
`p_a` and `p_b` preserves any `k`-editing, `k`-deletion, or `k`-completion. -/
theorem rule4_lift {V : Type u} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {C R : Set V} (D : CombDecomp G C R) {pa pb : ℕ}
    (hpa : IsRPacking D.Clist (2 * k + 1) pa)
    (hpb : IsRPacking D.Clist.reverse (2 * k + 1) pb)
    (hdisj : pa + pb ≤ D.l)
    {F' : Finset (Sym2 ((⋃ (i : Fin D.l) (_ : pa ≤ i.val ∧ i.val < D.l - pb), D.Cpart i)ᶜ : Set V))}
    (hF' : IsKEditing
      (G.induce (⋃ (i : Fin D.l) (_ : pa ≤ i.val ∧ i.val < D.l - pb), D.Cpart i)ᶜ) k F') :
    ∃ F : Finset (Sym2 V), IsKEditing G k F ∧
      ((∀ e ∈ F',
          e ∈ (G.induce
            (⋃ (i : Fin D.l) (_ : pa ≤ i.val ∧ i.val < D.l - pb), D.Cpart i)ᶜ).edgeSet) →
        ∀ e ∈ F, e ∈ G.edgeSet) ∧
      ((∀ e ∈ F',
          e ∉ (G.induce
            (⋃ (i : Fin D.l) (_ : pa ≤ i.val ∧ i.val < D.l - pb), D.Cpart i)ᶜ).edgeSet) →
        ∀ e ∈ F, e ∉ G.edgeSet) := by
  classical
  let C' : Set V := ⋃ (i : Fin D.l) (_ : pa ≤ i.val ∧ i.val < D.l - pb), D.Cpart i
  let G' : SimpleGraph (C'ᶜ : Set V) := G.induce C'ᶜ
  have hpa_le : pa ≤ D.l := by omega
  have hpb_le : pb ≤ D.l := by omega
  have hCa_sub : ∀ v, (∃ i : Fin D.l, i.val < pa ∧ v ∈ D.Cpart i) → v ∉ C' := by
    rintro v ⟨i, hi, hvi⟩ hvC'
    simp only [C', Set.mem_iUnion, exists_prop] at hvC'
    rcases hvC' with ⟨j, ⟨hj1, _⟩, hvj⟩
    have hne : i ≠ j := fun h ↦ by subst h; omega
    exact Set.disjoint_left.mp (D.Cpart_disj hne) hvi hvj
  have hCb_sub : ∀ v, (∃ i : Fin D.l, D.l - pb ≤ i.val ∧ v ∈ D.Cpart i) → v ∉ C' := by
    rintro v ⟨i, hi, hvi⟩ hvC'
    simp only [C', Set.mem_iUnion, exists_prop] at hvC'
    rcases hvC' with ⟨j, ⟨_, hj2⟩, hvj⟩
    have hne : i ≠ j := fun h ↦ by subst h; omega
    exact Set.disjoint_left.mp (D.Cpart_disj hne) hvi hvj
  let CaFin : Finset (C'ᶜ : Set V) :=
    Finset.univ.filter fun x ↦ ∃ i : Fin D.l, i.val < pa ∧ x.1 ∈ D.Cpart i
  let CbFin : Finset (C'ᶜ : Set V) :=
    Finset.univ.filter fun x ↦ ∃ i : Fin D.l, D.l - pb ≤ i.val ∧ x.1 ∈ D.Cpart i
  have hCa_card : 2 * k + 1 ≤ CaFin.card := by
    have heq : CaFin.card = (⋃ (i : Fin D.l) (_ : i.val < pa), D.Cpart i).ncard := by
      rw [← Set.ncard_coe_finset]
      have h1 : (⋃ (i : Fin D.l) (_ : i.val < pa), D.Cpart i).ncard =
          (Finset.univ.filter fun v : V ↦ ∃ i : Fin D.l, i.val < pa ∧ v ∈ D.Cpart i).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
      rw [h1, Set.ncard_coe_finset]
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
      · intro x hx; simp only [CaFin, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      · intro x _ y _ h; exact Subtype.ext h
      · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨⟨v, hCa_sub v hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    rw [heq, ← D.sum_map_card_Clist_take pa hpa_le]
    exact hpa.2.2.1
  have hCb_card : 2 * k + 1 ≤ CbFin.card := by
    have heq : CbFin.card = (⋃ (i : Fin D.l) (_ : D.l - pb ≤ i.val), D.Cpart i).ncard := by
      have h1 : (⋃ (i : Fin D.l) (_ : D.l - pb ≤ i.val), D.Cpart i).ncard =
          (Finset.univ.filter fun v : V ↦
            ∃ i : Fin D.l, D.l - pb ≤ i.val ∧ v ∈ D.Cpart i).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
      rw [h1]
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
      · intro x hx; simp only [CbFin, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      · intro x _ y _ h; exact Subtype.ext h
      · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨⟨v, hCb_sub v hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    rw [heq, ← D.sum_map_card_Clist_reverse_take pb hpb_le]
    exact hpb.2.2.1
  have haff_le := card_affected_le F'
  have hFk : F'.card ≤ k := hF'.2.1
  have hex_ca : ∃ ca ∈ CaFin, ¬ IsAffected F' ca := by
    by_contra hall; push Not at hall
    have hle := (Finset.card_le_card (show CaFin ⊆ Finset.univ.filter fun v ↦ ∃ e ∈ F', v ∈ e from
      fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall x hx⟩)).trans haff_le
    omega
  have hex_cb : ∃ cb ∈ CbFin, ¬ IsAffected F' cb := by
    by_contra hall; push Not at hall
    have hle := (Finset.card_le_card (show CbFin ⊆ Finset.univ.filter fun v ↦ ∃ e ∈ F', v ∈ e from
      fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall x hx⟩)).trans haff_le
    omega
  obtain ⟨ca, hcaFin, hca_unaff⟩ := hex_ca
  obtain ⟨cb, hcbFin, hcb_unaff⟩ := hex_cb
  obtain ⟨ia, hia_lt, hca_in⟩ := (Finset.mem_filter.mp hcaFin).2
  obtain ⟨ib, hib_ge, hcb_in⟩ := (Finset.mem_filter.mp hcbFin).2
  have hab_lt : ia < ib := by rw [Fin.lt_def]; omega
  let Co : Set V := ⋃ (i : Fin D.l) (_ : ia < i ∧ i < ib), D.Cpart i
  let Ro : Set V := ⋃ (i : Fin D.l) (_ : ia ≤ i ∧ i < ib), D.Rpart i
  have hC'_sub_Co : C' ⊆ Co := by
    intro v hv
    simp only [C', Co, Set.mem_iUnion, exists_prop] at hv ⊢
    rcases hv with ⟨i, ⟨hi1, hi2⟩, hvi⟩
    exact ⟨i, ⟨by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega⟩, hvi⟩
  have hCo_compl_sub : Coᶜ ⊆ C'ᶜ := Set.compl_subset_compl.mpr hC'_sub_Co
  have hca_notCo : ca.1 ∉ Co := by
    simp only [Co, Set.mem_iUnion, exists_prop]; rintro ⟨i, ⟨hlt, _⟩, hi⟩
    exact Set.disjoint_left.mp (D.Cpart_disj (ne_of_lt hlt)) hca_in hi
  have hcb_notCo : cb.1 ∉ Co := by
    simp only [Co, Set.mem_iUnion, exists_prop]; rintro ⟨i, ⟨_, hlt⟩, hi⟩
    exact Set.disjoint_left.mp (D.Cpart_disj (ne_of_gt hlt)) hcb_in hi
  have hRo_notCo : ∀ v ∈ Ro, v ∉ Co := by
    intro v hvR hvC
    simp only [Ro, Set.mem_iUnion, exists_prop] at hvR
    simp only [Co, Set.mem_iUnion, exists_prop] at hvC
    rcases hvR with ⟨i, _, hi⟩; rcases hvC with ⟨j, _, hj⟩
    exact Set.disjoint_left.mp D.disj_CR (D.Cpart_subset j hj) (D.Rpart_subset i hi)
  let Go : SimpleGraph (Coᶜ : Set V) := G.induce Coᶜ
  let inc : (Coᶜ : Set V) ↪ (C'ᶜ : Set V) :=
    ⟨fun x ↦ ⟨x.1, hCo_compl_sub x.2⟩, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let Fo : Finset (Sym2 (Coᶜ : Set V)) :=
    Finset.univ.filter fun e ↦ Sym2.map inc e ∈ F'
  have hFo_sub : ∀ e ∈ Fo, Sym2.map inc e ∈ F' := fun e he ↦ (Finset.mem_filter.mp he).2
  have hFo_card : Fo.card ≤ k := by
    calc Fo.card = (Fo.map ⟨Sym2.map inc, Sym2.map.injective inc.injective⟩).card :=
          (Finset.card_map _).symm
      _ ≤ F'.card := Finset.card_le_card fun x hx ↦ by
          rcases Finset.mem_map.mp hx with ⟨e, he, rfl⟩; exact hFo_sub e he
      _ ≤ k := hFk
  have hFo_nd : ∀ e ∈ Fo, ¬ e.IsDiag := by
    intro e he hd
    rcases e with ⟨a, b⟩
    rw [Sym2.mk_isDiag_iff] at hd; subst hd
    exact hF'.1 (Sym2.map inc s(a, a)) (hFo_sub _ he) (by simp)
  let Ho : SimpleGraph (Coᶜ : Set V) := editGraph Go Fo
  have hHo_eq_induce : ∀ x y : (Coᶜ : Set V),
      Ho.Adj x y ↔ (editGraph G' F').Adj (inc x) (inc y) := by
    intro x y
    simp only [Ho, Go, G', editGraph_adj, induce_adj, Fo, Finset.mem_filter, Finset.mem_univ,
      true_and, ne_eq, inc.injective.ne_iff]
    rfl
  have hHo_tp : IsTriviallyPerfect Ho := by
    let emb : Ho ↪g editGraph G' F' := ⟨inc, fun {x y} ↦ (hHo_eq_induce x y).symm⟩
    exact hF'.2.2.of_embedding emb
  let cao : (Coᶜ : Set V) := ⟨ca.1, hca_notCo⟩
  let cbo : (Coᶜ : Set V) := ⟨cb.1, hcb_notCo⟩
  have hcao_unaff : ¬ IsAffected Fo cao := by
    rintro ⟨e, he, hmem⟩
    refine hca_unaff ⟨Sym2.map inc e, hFo_sub e he, ?_⟩
    have : inc cao = ca := Subtype.ext rfl
    rw [← this]
    exact Sym2.mem_map.mpr ⟨cao, hmem, rfl⟩
  have hcbo_unaff : ¬ IsAffected Fo cbo := by
    rintro ⟨e, he, hmem⟩
    refine hcb_unaff ⟨Sym2.map inc e, hFo_sub e he, ?_⟩
    have : inc cbo = cb := Subtype.ext rfl
    rw [← this]
    exact Sym2.mem_map.mpr ⟨cbo, hmem, rfl⟩
  have hcab_ne : ca.1 ≠ cb.1 := fun h ↦
    Set.disjoint_left.mp (D.Cpart_disj (ne_of_lt hab_lt)) hca_in (h ▸ hcb_in)
  have hcab_adj_G : G.Adj ca.1 cb.1 :=
    D.C_clique (D.Cpart_subset ia hca_in) (D.Cpart_subset ib hcb_in) hcab_ne
  have hcab_adj_Ho : Ho.Adj cao cbo := (adj_editGraph_of_not_affected hcao_unaff).mpr hcab_adj_G
  have hpair_cl : Ho.IsClique ({cao, cbo} : Set (Coᶜ : Set V)) := by
    intro x hx y hy hne
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact hcab_adj_Ho
    · exact hcab_adj_Ho.symm
    · exact (hne rfl).elim
  obtain ⟨So, hpair_sub, hSo_max⟩ := exists_maximal_isClique_superset Ho hpair_cl
  have hcao_So : cao ∈ So := hpair_sub (Or.inl rfl)
  have hcbo_So : cbo ∈ So := hpair_sub (Or.inr rfl)
  -- Key neighborhood characterization in G_∘:
  -- For v ≠ cbo, (Go.Adj v cao ∧ ¬ Go.Adj v cbo) ↔ v.1 ∈ Ro.
  have hca_not_cb' : ∀ v : (Coᶜ : Set V), v ≠ cbo →
      ((Go.Adj v cao ∧ ¬ Go.Adj v cbo) ↔ v.1 ∈ Ro) := by
    intro ⟨v, hvCo⟩ hvne
    change (G.Adj v ca.1 ∧ ¬ G.Adj v cb.1) ↔ v ∈ Ro
    have hveq : v ≠ cb.1 := fun h ↦ hvne (Subtype.ext h)
    by_cases hvC : v ∈ C
    · constructor
      · rintro ⟨_, hncb⟩
        exact (hncb (D.C_clique hvC (D.Cpart_subset ib hcb_in) hveq)).elim
      · intro hvRo
        simp only [Ro, Set.mem_iUnion, exists_prop] at hvRo
        rcases hvRo with ⟨i, _, hi⟩
        exact (Set.disjoint_left.mp D.disj_CR hvC (D.Rpart_subset i hi)).elim
    · by_cases hvR : v ∈ R
      · rw [D.R_eq] at hvR
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hvR
        rw [adj_comm, D.adj_C_R ia ca.1 hca_in j v hj, adj_comm, D.adj_C_R ib cb.1 hcb_in j v hj]
        simp only [Ro, Set.mem_iUnion, exists_prop, not_le]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨j, ⟨h1, h2⟩, hj⟩
        · rintro ⟨i, ⟨h1, h2⟩, hi⟩
          have heq : i = j := by
            by_contra hne; exact Set.disjoint_left.mp (D.Rpart_disj hne) hi hj
          subst heq; exact ⟨h1, h2⟩
      · have hvCR : v ∉ C ∪ R := fun h ↦ h.elim hvC hvR
        have h1 : v ∈ {w | w ∉ C ∪ R ∧ G.Adj ca.1 w} ↔ v ∈ D.Vp ∪ D.Vf := by
          rw [D.ext_C ca.1 (D.Cpart_subset ia hca_in)]
        have h2 : v ∈ {w | w ∉ C ∪ R ∧ G.Adj cb.1 w} ↔ v ∈ D.Vp ∪ D.Vf := by
          rw [D.ext_C cb.1 (D.Cpart_subset ib hcb_in)]
        simp only [Set.mem_ofPred_eq, hvCR, not_false_eq_true, true_and] at h1 h2
        constructor
        · rintro ⟨hva, hvnb⟩
          exact (hvnb ((h2.mpr (h1.mp hva.symm)).symm)).elim
        · intro hvRo
          simp only [Ro, Set.mem_iUnion, exists_prop] at hvRo
          rcases hvRo with ⟨i, _, hi⟩
          exact (hvR (D.Rpart_subset i hi)).elim
  let Ro_sub : Set (Coᶜ : Set V) := {x | x.1 ∈ Ro}
  have hRo_disj_So : Disjoint Ro_sub So := by
    rw [Set.disjoint_left]
    intro x hxRo hxSo
    have hxne : x ≠ cbo := fun h ↦ by
      subst h
      simp only [Ro_sub, Set.mem_ofPred_eq, Ro, Set.mem_iUnion, exists_prop] at hxRo
      rcases hxRo with ⟨i, _, hi⟩
      exact Set.disjoint_left.mp D.disj_CR (D.Cpart_subset ib hcb_in) (D.Rpart_subset i hi)
    have hncb : ¬ Go.Adj x cbo := ((hca_not_cb' x hxne).mpr hxRo).2
    have hcb_Ho : Ho.Adj x cbo := hSo_max.prop hxSo hcbo_So hxne
    exact hncb ((adj_editGraph_of_not_affected hcbo_unaff).mp hcb_Ho.symm).symm
  have hHo_recons := (lem_TP_recons Ho So hSo_max).mp hHo_tp
  have hRo_nbr_Ho : ∀ v ∈ Ro_sub, ∀ w, Ho.Adj v w → w ∈ So ∨ w ∈ Ro_sub := by
    intro v hv w hvw
    by_cases hwSo : w ∈ So
    · exact Or.inl hwSo
    · right
      have hvnotSo : v ∉ So := Set.disjoint_left.mp hRo_disj_So hv
      let Kv := (Ho.induce Soᶜ).connectedComponentMk ⟨v, hvnotSo⟩
      have hvK : v ∈ Subtype.val '' Kv.supp := ⟨⟨v, hvnotSo⟩, rfl, rfl⟩
      have hvw_ind : (Ho.induce Soᶜ).Adj ⟨v, hvnotSo⟩ ⟨w, hwSo⟩ := hvw
      have hwK : w ∈ Subtype.val '' Kv.supp :=
        ⟨⟨w, hwSo⟩, (ConnectedComponent.eq.mpr (Adj.reachable hvw_ind)).symm, rfl⟩
      have hmod := hHo_recons.2.2 Kv
      have hca_notK : cao ∉ Subtype.val '' Kv.supp := by
        rintro ⟨z, _, hz⟩; exact z.2 (hz.symm ▸ hcao_So)
      have hcb_notK : cbo ∉ Subtype.val '' Kv.supp := by
        rintro ⟨z, _, hz⟩; exact z.2 (hz.symm ▸ hcbo_So)
      have hvne_cb : v ≠ cbo := fun h ↦ hvnotSo (h ▸ hcbo_So)
      have hwne_cb : w ≠ cbo := fun h ↦ hwSo (h ▸ hcbo_So)
      have hv_ab := (hca_not_cb' v hvne_cb).mpr hv
      have hwa : Go.Adj w cao := by
        rw [Go.adj_comm, ← adj_editGraph_of_not_affected hcao_unaff]
        exact (hmod.adj_iff hca_notK hvK hwK).mp
          ((adj_editGraph_of_not_affected hcao_unaff).mpr hv_ab.1.symm)
      have hwnb : ¬ Go.Adj w cbo := by
        intro hwb
        have hwbH : Ho.Adj cbo w := (adj_editGraph_of_not_affected hcbo_unaff).mpr hwb.symm
        have hvbH : Ho.Adj cbo v := (hmod.adj_iff hcb_notK hwK hvK).mp hwbH
        exact hv_ab.2 ((adj_editGraph_of_not_affected hcbo_unaff).mp hvbH).symm
      exact (hca_not_cb' w hwne_cb).mp ⟨hwa, hwnb⟩
  have hRo_mod_Go : Go.IsModule Ro_sub := by
    intro x hx u v hu hv
    have hxRo : x.1 ∉ Ro := hx
    simp only [Ro_sub, Set.mem_ofPred_eq, Ro, Set.mem_iUnion, exists_prop] at hu hv
    rcases hu with ⟨iu, ⟨hiu1, hiu2⟩, hiu⟩
    rcases hv with ⟨iv, ⟨hiv1, hiv2⟩, hiv⟩
    by_cases hxC : x.1 ∈ C
    · rw [D.C_eq] at hxC
      obtain ⟨ix, hix⟩ := Set.mem_iUnion.mp hxC
      change G.Adj x.1 u.1 ↔ G.Adj x.1 v.1
      rw [D.adj_C_R ix x.1 hix iu u.1 hiu, D.adj_C_R ix x.1 hix iv v.1 hiv]
      have hnot_mid : ¬ (ia < ix ∧ ix < ib) := fun h ↦ x.2 (by
        simp only [Co, Set.mem_iUnion, exists_prop]; exact ⟨ix, h, hix⟩)
      have hle_or_ge : ix ≤ ia ∨ ib ≤ ix := by
        by_contra h; push Not at h; exact hnot_mid h
      rcases hle_or_ge with hle | hge
      · exact iff_of_true (hle.trans hiu1) (hle.trans hiv1)
      · exact iff_of_false (not_le_of_gt (lt_of_lt_of_le hiu2 hge))
          (not_le_of_gt (lt_of_lt_of_le hiv2 hge))
    · by_cases hxR : x.1 ∈ R
      · rw [D.R_eq] at hxR
        obtain ⟨ix, hix⟩ := Set.mem_iUnion.mp hxR
        have hne_u : ix ≠ iu := fun h ↦ hxRo (by
          simp only [Ro, Set.mem_iUnion, exists_prop]; exact ⟨iu, ⟨hiu1, hiu2⟩, h ▸ hix⟩)
        have hne_v : ix ≠ iv := fun h ↦ hxRo (by
          simp only [Ro, Set.mem_iUnion, exists_prop]; exact ⟨iv, ⟨hiv1, hiv2⟩, h ▸ hix⟩)
        exact iff_of_false (D.Rpart_nonadj hne_u x.1 hix u.1 hiu)
          (D.Rpart_nonadj hne_v x.1 hix v.1 hiv)
      · have hxCR : x.1 ∉ C ∪ R := fun h ↦ h.elim hxC hxR
        have h1 : x.1 ∈ {w | w ∉ C ∪ R ∧ G.Adj u.1 w} ↔ x.1 ∈ D.Vp := by
          rw [D.ext_R u.1 (D.Rpart_subset iu hiu)]
        have h2 : x.1 ∈ {w | w ∉ C ∪ R ∧ G.Adj v.1 w} ↔ x.1 ∈ D.Vp := by
          rw [D.ext_R v.1 (D.Rpart_subset iv hiv)]
        simp only [Set.mem_ofPred_eq, hxCR, not_false_eq_true, true_and] at h1 h2
        change G.Adj x.1 u.1 ↔ G.Adj x.1 v.1
        rw [adj_comm, h1, ← h2, adj_comm]
  have hRo_tp : IsTriviallyPerfect (Go.induce Ro_sub) := by
    rw [isTriviallyPerfect_iff_isP4C4Free]
    have hsame : ∀ {x y : Ro_sub}, (Go.induce Ro_sub).Adj x y →
        ∀ {i j}, x.1.1 ∈ D.Rpart i → y.1.1 ∈ D.Rpart j → i = j := by
      intro x y hxy i j hx hy
      by_contra hne; exact D.Rpart_nonadj hne x.1.1 hx y.1.1 hy hxy
    have hidx : ∀ x : Ro_sub, ∃ i : Fin D.l, x.1.1 ∈ D.Rpart i := by
      intro x
      have hx := x.2
      simp only [Ro_sub, Set.mem_ofPred_eq, Ro, Set.mem_iUnion, exists_prop] at hx
      rcases hx with ⟨i, _, hi⟩; exact ⟨i, hi⟩
    constructor
    · intro a b c d ⟨hab, hbc, hcd, hac, had, hbd⟩
      obtain ⟨ia, hia⟩ := hidx a; obtain ⟨ib', hib'⟩ := hidx b
      obtain ⟨ic, hic⟩ := hidx c; obtain ⟨id, hid⟩ := hidx d
      have h1 := hsame hab hia hib'; subst h1
      have h2 := hsame hbc hib' hic; subst h2
      have h3 := hsame hcd hic hid; subst h3
      exact (isTriviallyPerfect_iff_isP4C4Free.mp (D.Rpart_tp ia)).1
        ⟨a.1.1, hia⟩ ⟨b.1.1, hib'⟩ ⟨c.1.1, hic⟩ ⟨d.1.1, hid⟩ ⟨hab, hbc, hcd, hac, had, hbd⟩
    · intro a b c d ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
      obtain ⟨ia, hia⟩ := hidx a; obtain ⟨ib', hib'⟩ := hidx b
      obtain ⟨ic, hic⟩ := hidx c; obtain ⟨id, hid⟩ := hidx d
      have h1 := hsame hab hia hib'; subst h1
      have h2 := hsame hbc hib' hic; subst h2
      have h3 := hsame hcd hic hid; subst h3
      exact (isTriviallyPerfect_iff_isP4C4Free.mp (D.Rpart_tp ia)).2
        ⟨a.1.1, hia⟩ ⟨b.1.1, hib'⟩ ⟨c.1.1, hic⟩ ⟨d.1.1, hid⟩
        ⟨hab, hbc, hcd, hda, hac, hbd,
         fun h ↦ hne_ac (Subtype.ext (Subtype.ext (Subtype.mk.inj h))),
         fun h ↦ hne_bd (Subtype.ext (Subtype.ext (Subtype.mk.inj h)))⟩
  -- CLAIM 1 (`claim:RMmodule`): pick vo ∈ Ro_sub minimizing external edits in Fo, blow up!
  let RoFin : Finset (Coᶜ : Set V) := Finset.univ.filter (· ∈ Ro_sub)
  have hRoFin_ne : RoFin.Nonempty := by
    obtain ⟨r₀, hr₀⟩ := D.Rpart_nonempty ia
    have hr₀Ro : r₀ ∈ Ro := by
      simp only [Ro, Set.mem_iUnion, exists_prop]
      exact ⟨ia, ⟨le_rfl, hab_lt⟩, hr₀⟩
    exact ⟨⟨r₀, hRo_notCo r₀ hr₀Ro⟩, by simp [RoFin, Ro_sub, hr₀Ro]⟩
  let extEdits (x : (Coᶜ : Set V)) : Finset (Coᶜ : Set V) :=
    Finset.univ.filter fun y ↦ y ∉ Ro_sub ∧ s(x, y) ∈ Fo
  obtain ⟨vo, hvoFin, hvo_min⟩ :=
    Finset.exists_min_image RoFin (fun x ↦ (extEdits x).card) hRoFin_ne
  have hvoRo : vo ∈ Ro_sub := (Finset.mem_filter.mp hvoFin).2
  let Hstar : SimpleGraph (Coᶜ : Set V) := {
    Adj x y :=
      if x ∈ Ro_sub then
        if y ∈ Ro_sub then Go.Adj x y else Ho.Adj vo y
      else
        if y ∈ Ro_sub then Ho.Adj x vo else Ho.Adj x y
    symm.symm x y := by
      split_ifs with hx hy
      · exact Go.adj_symm
      · exact Ho.adj_symm
      · exact Ho.adj_symm
      · exact Ho.adj_symm
    loopless.irrefl x := by
      split_ifs with hx
      · exact Go.loopless.irrefl x
      · exact Ho.loopless.irrefl x }
  have hHstar_tp : IsTriviallyPerfect Hstar := by
    refine isTriviallyPerfect_replace_module hHo_tp hvoRo ?_ hRo_tp Hstar ?_ ?_ ?_
    · intro x ⟨hxnot, hxv⟩ y ⟨hynot, hyv⟩ hne
      have hxSo : x ∈ So := (hRo_nbr_Ho vo hvoRo x hxv).resolve_right hxnot
      have hySo : y ∈ So := (hRo_nbr_Ho vo hvoRo y hyv).resolve_right hynot
      exact hSo_max.prop hxSo hySo hne
    · intro x y hx hy; simp [Hstar, hx, hy]
    · intro x y; simp [Hstar, x.2, y.2]
    · intro x hx y hy; simp [Hstar, hx, hy]
  let Fstar : Finset (Sym2 (Coᶜ : Set V)) := diffEdges Go Hstar
  have hHstar_eq : editGraph Go Fstar = Hstar := editGraph_diffEdges Go Hstar
  have hFstar_mem : ∀ x y : (Coᶜ : Set V),
      s(x, y) ∈ Fstar ↔
        (x ∉ Ro_sub ∧ y ∉ Ro_sub ∧ s(x, y) ∈ Fo) ∨
        (x ∈ Ro_sub ∧ y ∉ Ro_sub ∧ s(vo, y) ∈ Fo) ∨
        (x ∉ Ro_sub ∧ y ∈ Ro_sub ∧ s(vo, x) ∈ Fo) := by
    intro x y
    rw [mem_diffEdges]
    by_cases hx : x ∈ Ro_sub <;> by_cases hy : y ∈ Ro_sub
    · simp [Hstar, hx, hy]
    · have hne : x ≠ y := fun h ↦ hy (h ▸ hx)
      have hvne : vo ≠ y := fun h ↦ hy (h ▸ hvoRo)
      have hmod : Go.Adj x y ↔ Go.Adj vo y := hRo_mod_Go.adj_iff_left hy hx hvoRo
      simp only [Hstar, hx, hy, ↓reduceIte, hne, ne_eq, not_false_eq_true, true_and, Ho,
        editGraph_adj, hvne, hmod, false_and]
      by_cases hG : Go.Adj vo y <;> by_cases hF : s(vo, y) ∈ Fo <;> simp [hG, hF]
    · have hne : x ≠ y := fun h ↦ hx (h ▸ hy)
      have hvne : vo ≠ x := fun h ↦ hx (h ▸ hvoRo)
      have hmod : Go.Adj x y ↔ Go.Adj vo x := by
        rw [Go.adj_comm, hRo_mod_Go.adj_iff_left hx hy hvoRo]
      have hswap : s(x, vo) = s(vo, x) := Sym2.eq_swap
      simp only [Hstar, hx, hy, ↓reduceIte, hne, ne_eq, not_false_eq_true, true_and, Ho,
        editGraph_adj, hmod, false_and, false_or, hswap]
      have hvnx : x ≠ vo := hvne.symm
      have hGx : Go.Adj x vo ↔ Go.Adj vo x := Go.adj_comm _ _
      simp only [hvnx, not_false_eq_true, true_and, hGx]
      by_cases hG : Go.Adj vo x <;> by_cases hF : s(vo, x) ∈ Fo <;> simp [hG, hF]
    · simp only [Hstar, hx, hy, ↓reduceIte, Ho, editGraph_adj, not_false_eq_true, true_and,
        false_and, or_false]
      by_cases hne : x = y
      · subst hne
        simp only [ne_eq, not_true_eq_false, false_and, false_iff]
        intro hm; exact hFo_nd s(x, x) hm (Sym2.mk_isDiag_iff.mpr rfl)
      · simp only [hne, ne_eq, not_false_eq_true, true_and]
        by_cases hG : Go.Adj x y <;> by_cases hF : s(x, y) ∈ Fo <;> simp [hG, hF]
  have hFstar_card : Fstar.card ≤ Fo.card := by
    let Fstar_out : Finset (Sym2 (Coᶜ : Set V)) :=
      Fstar.filter fun e ↦ ∀ x ∈ e, x ∉ Ro_sub
    let Fstar_cross : Finset (Sym2 (Coᶜ : Set V)) :=
      Fstar.filter fun e ↦ ¬ ∀ x ∈ e, x ∉ Ro_sub
    have hsplit : Fstar.card = Fstar_out.card + Fstar_cross.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    let Fo_out : Finset (Sym2 (Coᶜ : Set V)) :=
      Fo.filter fun e ↦ ∀ x ∈ e, x ∉ Ro_sub
    let Fo_cross : Finset (Sym2 (Coᶜ : Set V)) :=
      Fo.filter fun e ↦ ∃ x ∈ e, x ∈ Ro_sub ∧ ∃ y ∈ e, y ∉ Ro_sub
    have hdisj_Fo : Disjoint Fo_out Fo_cross := by
      rw [Finset.disjoint_left]
      rintro e he1 he2
      rcases (Finset.mem_filter.mp he2).2 with ⟨x, hxe, hxRo, _⟩
      exact (Finset.mem_filter.mp he1).2 x hxe hxRo
    have hFo_sum : Fo_out.card + Fo_cross.card ≤ Fo.card := by
      rw [← Finset.card_union_of_disjoint hdisj_Fo]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    have hout_le : Fstar_out.card ≤ Fo_out.card := by
      refine Finset.card_le_card fun e he ↦ ?_
      rcases e with ⟨a, b⟩
      have hmem := (Finset.mem_filter.mp he).1
      have hall := (Finset.mem_filter.mp he).2
      have ha : a ∉ Ro_sub := hall a (Sym2.mem_mk_left _ _)
      have hb : b ∉ Ro_sub := hall b (Sym2.mem_mk_right _ _)
      have hFo_ab : s(a, b) ∈ Fo := by
        rcases (hFstar_mem a b).mp hmem with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, h, _⟩
        · exact h
        · exact (ha h).elim
        · exact (hb h).elim
      exact Finset.mem_filter.mpr ⟨hFo_ab, hall⟩
    have hsplit_e : ∀ e ∈ Fstar_cross, ∃ p : (Coᶜ : Set V) × (Coᶜ : Set V),
        p.1 ∈ Ro_sub ∧ p.2 ∉ Ro_sub ∧ e = s(p.1, p.2) := by
      intro e he
      rcases e with ⟨a, b⟩
      have hmem := (Finset.mem_filter.mp he).1
      have hnot := (Finset.mem_filter.mp he).2
      push Not at hnot
      rcases (hFstar_mem a b).mp hmem with ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩
      · rcases hnot with ⟨z, hz, hzRo⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact (ha hzRo).elim
        · exact (hb hzRo).elim
      · exact ⟨(a, b), ha, hb, rfl⟩
      · exact ⟨(b, a), hb, ha, Sym2.eq_swap⟩
    have hcross_eq : Fstar_cross.card = RoFin.card * (extEdits vo).card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun e he ↦ Classical.choose (hsplit_e e he)) ?_ ?_ ?_
      · intro e he
        let p := Classical.choose (hsplit_e e he)
        have hp := Classical.choose_spec (hsplit_e e he)
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1, ?_⟩⟩
        have hm : s(p.1, p.2) ∈ Fstar := hp.2.2 ▸ (Finset.mem_filter.mp he).1
        rcases (hFstar_mem p.1 p.2).mp hm with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩
        · exact (h hp.1).elim
        · exact h
        · exact (h hp.1).elim
      · intro e₁ he₁ e₂ he₂ heq
        have hp1 := Classical.choose_spec (hsplit_e e₁ he₁)
        have hp2 := Classical.choose_spec (hsplit_e e₂ he₂)
        rw [hp1.2.2, hp2.2.2, heq]
      · rintro ⟨x, y⟩ hxy
        rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
        have hxRo : x ∈ Ro_sub := (Finset.mem_filter.mp hx).2
        rcases (Finset.mem_filter.mp hy).2 with ⟨hyNot, hvoFo⟩
        have he_mem : s(x, y) ∈ Fstar_cross := by
          refine Finset.mem_filter.mpr ⟨(hFstar_mem x y).mpr (Or.inr (Or.inl ⟨hxRo, hyNot, hvoFo⟩)),
            fun hall ↦ hall x (Sym2.mem_mk_left _ _) hxRo⟩
        refine ⟨s(x, y), he_mem, ?_⟩
        have hp := Classical.choose_spec (hsplit_e s(x, y) he_mem)
        rcases Sym2.eq_iff.mp hp.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1.symm h2.symm
        · exact (hyNot (h2 ▸ hp.1)).elim
    have hFo_cross_ge : RoFin.card * (extEdits vo).card ≤ Fo_cross.card := by
      have hsum_le : RoFin.card * (extEdits vo).card ≤ ∑ x ∈ RoFin, (extEdits x).card := by
        calc RoFin.card * (extEdits vo).card = ∑ _ ∈ RoFin, (extEdits vo).card := by simp
          _ ≤ ∑ x ∈ RoFin, (extEdits x).card := Finset.sum_le_sum fun x hx ↦ hvo_min x hx
      have hbi : ∑ x ∈ RoFin, (extEdits x).card = Fo_cross.card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
        · rintro ⟨x, y⟩ hxy
          rcases Finset.mem_sigma.mp hxy with ⟨hx, hy⟩
          have hxRo : x ∈ Ro_sub := (Finset.mem_filter.mp hx).2
          rcases (Finset.mem_filter.mp hy).2 with ⟨hyNot, hFo_xy⟩
          exact Finset.mem_filter.mpr ⟨hFo_xy, x, Sym2.mem_mk_left _ _, hxRo, y,
            Sym2.mem_mk_right _ _, hyNot⟩
        · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
          rcases Finset.mem_sigma.mp h₁ with ⟨hx₁, hy₁⟩
          rcases Finset.mem_sigma.mp h₂ with ⟨hx₂, hy₂⟩
          have hx₁Ro : x₁ ∈ Ro_sub := (Finset.mem_filter.mp hx₁).2
          have hy₁Not : y₁ ∉ Ro_sub := (Finset.mem_filter.mp hy₁).2.1
          have hx₂Ro : x₂ ∈ Ro_sub := (Finset.mem_filter.mp hx₂).2
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact (hy₁Not hx₂Ro).elim
        · intro e he
          rcases (Finset.mem_filter.mp he).2 with ⟨x, hxe, hxRo, y, hye, hyNot⟩
          have hxy_ne : x ≠ y := fun h ↦ hyNot (h ▸ hxRo)
          have he_eq : e = s(x, y) := by
            rcases e with ⟨a, b⟩
            simp only [Sym2.mem_iff] at hxe hye
            rcases hxe with rfl | rfl <;> rcases hye with hy1 | hy2
            · exact (hxy_ne hy1.symm).elim
            · rw [hy2]
            · rw [hy1, Sym2.eq_swap]
            · exact (hxy_ne hy2.symm).elim
          refine ⟨⟨x, y⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxRo⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyNot, he_eq ▸ (Finset.mem_filter.mp he).1⟩⟩,
            he_eq.symm⟩
      omega
    omega
  have hcao_unaff_star : ¬ IsAffected Fstar cao := by
    rintro ⟨e, he, hmem⟩
    rcases e with ⟨a, b⟩
    have hcao_notRo : cao ∉ Ro_sub := fun h ↦
      Set.disjoint_left.mp hRo_disj_So h hcao_So
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · rcases (hFstar_mem cao b).mp he with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, _, h⟩
      · exact hcao_unaff ⟨s(cao, b), h, Sym2.mem_mk_left _ _⟩
      · exact hcao_notRo h
      · exact hcao_unaff ⟨s(vo, cao), h, Sym2.mem_mk_right _ _⟩
    · rcases (hFstar_mem a cao).mp he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩
      · exact hcao_unaff ⟨s(a, cao), h, Sym2.mem_mk_right _ _⟩
      · exact hcao_unaff ⟨s(vo, cao), h, Sym2.mem_mk_right _ _⟩
      · exact hcao_notRo h
  have hcbo_unaff_star : ¬ IsAffected Fstar cbo := by
    rintro ⟨e, he, hmem⟩
    rcases e with ⟨a, b⟩
    have hcbo_notRo : cbo ∉ Ro_sub := fun h ↦
      Set.disjoint_left.mp hRo_disj_So h hcbo_So
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · rcases (hFstar_mem cbo b).mp he with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, _, h⟩
      · exact hcbo_unaff ⟨s(cbo, b), h, Sym2.mem_mk_left _ _⟩
      · exact hcbo_notRo h
      · exact hcbo_unaff ⟨s(vo, cbo), h, Sym2.mem_mk_right _ _⟩
    · rcases (hFstar_mem a cbo).mp he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩
      · exact hcbo_unaff ⟨s(a, cbo), h, Sym2.mem_mk_right _ _⟩
      · exact hcbo_unaff ⟨s(vo, cbo), h, Sym2.mem_mk_right _ _⟩
      · exact hcbo_notRo h
  have hSo_max_star : Maximal Hstar.IsClique So := by
    refine ⟨fun x hx y hy hne ↦ ?_, fun T hTcl hST x hxT ↦ ?_⟩
    · have hxnot : x ∉ Ro_sub := fun h ↦ Set.disjoint_left.mp hRo_disj_So h hx
      have hynot : y ∉ Ro_sub := fun h ↦ Set.disjoint_left.mp hRo_disj_So h hy
      simp only [Hstar, hxnot, hynot, ↓reduceIte]
      exact hSo_max.prop hx hy hne
    · by_contra hxSo
      by_cases hxRo : x ∈ Ro_sub
      · have hxne : x ≠ cbo := fun h ↦ hxSo (h ▸ hcbo_So)
        have hxc_star : Hstar.Adj x cbo := hTcl hxT (hST hcbo_So) hxne
        rw [← hHstar_eq] at hxc_star
        have hxc_Go : Go.Adj x cbo :=
          ((adj_editGraph_of_not_affected hcbo_unaff_star).mp hxc_star.symm).symm
        exact ((hca_not_cb' x hxne).mpr hxRo).2 hxc_Go
      · have hcl_Ho : Ho.IsClique (insert x So) := by
          intro a ha b hb hab
          rcases ha with rfl | haS <;> rcases hb with rfl | hbS
          · exact (hab rfl).elim
          · have hbnot : b ∉ Ro_sub := fun h ↦ Set.disjoint_left.mp hRo_disj_So h hbS
            have := hTcl hxT (hST hbS) hab
            simpa [Hstar, hxRo, hbnot] using this
          · have hanot : a ∉ Ro_sub := fun h ↦ Set.disjoint_left.mp hRo_disj_So h haS
            have := hTcl (hST haS) hxT hab
            simpa [Hstar, hanot, hxRo] using this
          · exact hSo_max.prop haS hbS hab
        exact hxSo (hSo_max.le_of_ge hcl_Ho (Set.subset_insert x So) (Set.mem_insert x So))
  -- CLAIM 2 (`claim:tp`): Lift Fstar to F = liftEdit Fstar on G, and prove H = G △ F is TP!
  let F : Finset (Sym2 V) := liftEdit Fstar
  let H : SimpleGraph V := editGraph G F
  have hH_out : ∀ {x y : (Coᶜ : Set V)}, H.Adj x.1 y.1 ↔ Hstar.Adj x y := by
    intro x y
    rw [← hHstar_eq]
    change x.1 ≠ y.1 ∧ (G.Adj x.1 y.1 ↔ s(x.1, y.1) ∉ F) ↔
      x ≠ y ∧ (Go.Adj x y ↔ s(x, y) ∉ Fstar)
    have hmem_iff : s(x.1, y.1) ∈ F ↔ s(x, y) ∈ Fstar := by
      rw [mem_liftEdit_pair]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨x.2, y.2, h⟩⟩
    have hne_iff : x.1 ≠ y.1 ↔ x ≠ y := Subtype.coe_ne_coe
    change x.1 ≠ y.1 ∧ (G.Adj x.1 y.1 ↔ s(x.1, y.1) ∉ F) ↔
      x ≠ y ∧ (G.Adj x.1 y.1 ↔ s(x, y) ∉ Fstar)
    rw [hne_iff, hmem_iff]
  have hH_Co : ∀ {x : V}, x ∈ Co → ∀ {y : V}, H.Adj x y ↔ G.Adj x y := by
    intro x hx y
    have hnotF : s(x, y) ∉ F := by
      rw [mem_liftEdit_pair]; rintro ⟨hx', _, _⟩; exact hx' hx
    simp only [H, editGraph_adj, hnotF, not_false_eq_true, iff_true]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
  let S : Set V := (Subtype.val '' So) ∪ Co
  have hSo_sub_nbr_Co : ∀ s ∈ So, ∀ c ∈ Co, G.Adj s.1 c := by
    intro s hs c hc
    simp only [Co, Set.mem_iUnion, exists_prop] at hc
    rcases hc with ⟨ic, ⟨hic1, hic2⟩, hic⟩
    have hs_cb : s = cbo ∨ G.Adj cb.1 s.1 := by
      by_cases hsc : s = cbo
      · exact Or.inl hsc
      · right
        have hadj : Hstar.Adj cbo s := hSo_max_star.prop hcbo_So hs (Ne.symm hsc)
        rw [← hHstar_eq] at hadj
        exact (adj_editGraph_of_not_affected hcbo_unaff_star).mp hadj
    by_cases hsC : s.1 ∈ C
    · have hne : s.1 ≠ c := fun h ↦ s.2 (h ▸ (by
        simp only [Co, Set.mem_iUnion, exists_prop]; exact ⟨ic, ⟨hic1, hic2⟩, hic⟩))
      exact D.C_clique hsC (D.Cpart_subset ic hic) hne
    · rcases hs_cb with rfl | hcb_s
      · exact (hsC (D.Cpart_subset ib hcb_in)).elim
      · by_cases hsR : s.1 ∈ R
        · rw [D.R_eq] at hsR
          obtain ⟨is, his⟩ := Set.mem_iUnion.mp hsR
          have hle : ib ≤ is := (D.adj_C_R ib cb.1 hcb_in is s.1 his).mp hcb_s
          exact ((D.adj_C_R ic c hic is s.1 his).mpr ((le_of_lt hic2).trans hle)).symm
        · have hsCR : s.1 ∉ C ∪ R := fun h ↦ h.elim hsC hsR
          have h1 : s.1 ∈ {w | w ∉ C ∪ R ∧ G.Adj cb.1 w} ↔ s.1 ∈ D.Vp ∪ D.Vf := by
            rw [D.ext_C cb.1 (D.Cpart_subset ib hcb_in)]
          have h2 : s.1 ∈ {w | w ∉ C ∪ R ∧ G.Adj c w} ↔ s.1 ∈ D.Vp ∪ D.Vf := by
            rw [D.ext_C c (D.Cpart_subset ic hic)]
          simp only [Set.mem_ofPred_eq, hsCR, not_false_eq_true, true_and] at h1 h2
          exact (h2.mpr (h1.mp hcb_s)).symm
  have hS_max : Maximal H.IsClique S := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hne
      rcases hx with ⟨sx, hsx, rfl⟩ | hxCo <;> rcases hy with ⟨sy, hsy, rfl⟩ | hyCo
      · exact hH_out.mpr (hSo_max_star.prop hsx hsy (fun h ↦ hne (congrArg Subtype.val h)))
      · rw [H.adj_comm, hH_Co hyCo, G.adj_comm]; exact hSo_sub_nbr_Co sx hsx y hyCo
      · rw [hH_Co hxCo]; exact (hSo_sub_nbr_Co sy hsy x hxCo).symm
      · rw [hH_Co hxCo]
        simp only [Co, Set.mem_iUnion, exists_prop] at hxCo hyCo
        rcases hxCo with ⟨ix, _, hix⟩; rcases hyCo with ⟨iy, _, hiy⟩
        exact D.C_clique (D.Cpart_subset ix hix) (D.Cpart_subset iy hiy) hne
    · intro T hTcl hST x hxT
      by_contra hxS
      have hxnotCo : x ∉ Co := fun h ↦ hxS (Or.inr h)
      have hxnotSo : (⟨x, hxnotCo⟩ : (Coᶜ : Set V)) ∉ So := fun h ↦ hxS (Or.inl ⟨_, h, rfl⟩)
      have hcl_star : Hstar.IsClique (insert ⟨x, hxnotCo⟩ So) := by
        intro a ha b hb hab
        rcases ha with rfl | haS <;> rcases hb with rfl | hbS
        · exact (hab rfl).elim
        · exact hH_out.mp (hTcl hxT (hST (Or.inl ⟨b, hbS, rfl⟩)) (Subtype.coe_ne_coe.mpr hab))
        · exact hH_out.mp (hTcl (hST (Or.inl ⟨a, haS, rfl⟩)) hxT (Subtype.coe_ne_coe.mpr hab))
        · exact hSo_max_star.prop haS hbS hab
      exact hxnotSo (hSo_max_star.le_of_ge hcl_star (Set.subset_insert _ So) (Set.mem_insert _ So))
  have hstar_recons := (lem_TP_recons Hstar So hSo_max_star).mp hHstar_tp
  have hS_compl_eq : ∀ v : V, v ∉ S ↔ ∃ hv : v ∉ Co, (⟨v, hv⟩ : (Coᶜ : Set V)) ∉ So := by
    intro v
    constructor
    · intro hv
      refine ⟨fun h ↦ hv (Or.inr h), fun h ↦ hv (Or.inl ⟨_, h, rfl⟩)⟩
    · rintro ⟨hv, hnot⟩ (⟨s, hs, rfl⟩ | h)
      · exact hnot hs
      · exact hv h
  let eComp : H.induce Sᶜ ≃g Hstar.induce Soᶜ :=
    { toEquiv := {
        toFun := fun ⟨v, hv⟩ ↦ ⟨⟨v, ((hS_compl_eq v).mp hv).1⟩, ((hS_compl_eq v).mp hv).2⟩
        invFun := fun ⟨⟨v, hvCo⟩, hvSo⟩ ↦ ⟨v, (hS_compl_eq v).mpr ⟨hvCo, hvSo⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      map_rel_iff' := fun {a b} ↦ (hH_out).symm }
  have hK_star_mod : ∀ K : (H.induce Sᶜ).ConnectedComponent,
      Hstar.IsModule (Subtype.val '' (K.map eComp.toHom).supp) := fun K ↦
    hstar_recons.2.2 (K.map eComp.toHom)
  have hK_supp_eq : ∀ (K : (H.induce Sᶜ).ConnectedComponent) (x : (Coᶜ : Set V)),
      x ∈ Subtype.val '' (K.map eComp.toHom).supp ↔ x.1 ∈ Subtype.val '' K.supp := by
    intro K x
    constructor
    · rintro ⟨⟨x', hx'So⟩, hxK, rfl⟩
      let xS : (Sᶜ : Set V) := ⟨x'.1, (hS_compl_eq x'.1).mpr ⟨x'.2, hx'So⟩⟩
      have heq : (⟨x', hx'So⟩ : (Soᶜ : Set _)) = eComp xS := rfl
      rw [heq] at hxK
      obtain ⟨w, hw⟩ := K.nonempty_supp
      have hreach_star : (Hstar.induce Soᶜ).Reachable (eComp xS) (eComp w) := by
        have hw1 : (Hstar.induce Soᶜ).connectedComponentMk (eComp w) = K.map eComp.toHom := by
          rw [← hw]; rfl
        exact ConnectedComponent.exact (hxK.trans hw1.symm)
      have hreach : (H.induce Sᶜ).Reachable xS w := by
        obtain ⟨p⟩ := hreach_star
        exact ⟨p.map eComp.symm.toHom⟩
      exact ⟨xS, (ConnectedComponent.eq.mpr hreach).trans hw, rfl⟩
    · rintro ⟨⟨v, hvS⟩, hvK, hxv⟩
      have hx' : x = ⟨v, ((hS_compl_eq v).mp hvS).1⟩ := Subtype.ext hxv.symm
      rw [hx']
      refine ⟨eComp ⟨v, hvS⟩, ?_, rfl⟩
      change (Hstar.induce Soᶜ).connectedComponentMk (eComp ⟨v, hvS⟩) = K.map eComp.toHom
      rw [← hvK]; rfl
  have hK_mod_H : ∀ K : (H.induce Sᶜ).ConnectedComponent,
      H.IsModule (Subtype.val '' K.supp) := by
    intro K
    rw [isModule_iff_forall_or_forall_not]
    intro w hw
    by_cases hwS : w ∈ S
    · rcases hwS with ⟨ws, hws, rfl⟩ | hwCo
      · have hws_notK : ws ∉ Subtype.val '' (K.map eComp.toHom).supp := fun h ↦
          hw ((hK_supp_eq K ws).mp h)
        rcases isModule_iff_forall_or_forall_not.mp (hK_star_mod K) hws_notK with hall | hnone
        · left
          rintro u ⟨⟨u', hu'S⟩, hu'K, rfl⟩
          have hu_in : (⟨u', ((hS_compl_eq u').mp hu'S).1⟩ : (Coᶜ : Set V)) ∈
              Subtype.val '' (K.map eComp.toHom).supp :=
            (hK_supp_eq K _).mpr ⟨⟨u', hu'S⟩, hu'K, rfl⟩
          exact hH_out.mpr (hall _ hu_in)
        · right
          rintro u ⟨⟨u', hu'S⟩, hu'K, rfl⟩ hadj
          have hu_in : (⟨u', ((hS_compl_eq u').mp hu'S).1⟩ : (Coᶜ : Set V)) ∈
              Subtype.val '' (K.map eComp.toHom).supp :=
            (hK_supp_eq K _).mpr ⟨⟨u', hu'S⟩, hu'K, rfl⟩
          exact hnone _ hu_in (hH_out.mp hadj)
      · simp only [Co, Set.mem_iUnion, exists_prop] at hwCo
        rcases hwCo with ⟨iw, ⟨hiw1, hiw2⟩, hiw⟩
        have hwC : w ∈ C := D.Cpart_subset iw hiw
        obtain ⟨u₀, hu₀⟩ := K.nonempty_supp
        let u₀o : (Coᶜ : Set V) := ⟨u₀.1, ((hS_compl_eq u₀.1).mp u₀.2).1⟩
        have hu₀_notSo : u₀o ∉ So := ((hS_compl_eq u₀.1).mp u₀.2).2
        have hu₀_inK : u₀o ∈ Subtype.val '' (K.map eComp.toHom).supp :=
          (hK_supp_eq K u₀o).mpr ⟨u₀, hu₀, rfl⟩
        have hca_notK : cao ∉ Subtype.val '' (K.map eComp.toHom).supp := by
          rintro ⟨z, _, hz⟩; exact z.2 (hz.symm ▸ hcao_So)
        have hcb_notK : cbo ∉ Subtype.val '' (K.map eComp.toHom).supp := by
          rintro ⟨z, _, hz⟩; exact z.2 (hz.symm ▸ hcbo_So)
        have hsame_ab : ∀ u ∈ Subtype.val '' K.supp,
            (G.Adj ca.1 u ↔ G.Adj ca.1 u₀.1) ∧ (G.Adj cb.1 u ↔ G.Adj cb.1 u₀.1) := by
          rintro u ⟨⟨u', hu'S⟩, hu'K, rfl⟩
          let u'o : (Coᶜ : Set V) := ⟨u', ((hS_compl_eq u').mp hu'S).1⟩
          have hu'in : u'o ∈ Subtype.val '' (K.map eComp.toHom).supp :=
            (hK_supp_eq K u'o).mpr ⟨⟨u', hu'S⟩, hu'K, rfl⟩
          have h1 : Hstar.Adj cao u'o ↔ Hstar.Adj cao u₀o :=
            (hK_star_mod K).adj_iff hca_notK hu'in hu₀_inK
          have h2 : Hstar.Adj cbo u'o ↔ Hstar.Adj cbo u₀o :=
            (hK_star_mod K).adj_iff hcb_notK hu'in hu₀_inK
          rw [← hHstar_eq, adj_editGraph_of_not_affected hcao_unaff_star,
              adj_editGraph_of_not_affected hcao_unaff_star] at h1
          rw [← hHstar_eq, adj_editGraph_of_not_affected hcbo_unaff_star,
              adj_editGraph_of_not_affected hcbo_unaff_star] at h2
          exact ⟨h1, h2⟩
        by_cases hcb_u₀ : G.Adj cb.1 u₀.1
        · left
          intro u hu
          have hcb_u : G.Adj cb.1 u := (hsame_ab u hu).2.mpr hcb_u₀
          rw [hH_Co (by simp only [Co, Set.mem_iUnion, exists_prop]; exact ⟨iw, ⟨hiw1, hiw2⟩, hiw⟩)]
          by_cases huC : u ∈ C
          · exact D.C_clique hwC huC (fun h ↦ hw (h ▸ hu))
          · by_cases huR : u ∈ R
            · rw [D.R_eq] at huR
              obtain ⟨ju, hju⟩ := Set.mem_iUnion.mp huR
              have hle : ib ≤ ju := (D.adj_C_R ib cb.1 hcb_in ju u hju).mp hcb_u
              exact (D.adj_C_R iw w hiw ju u hju).mpr ((le_of_lt hiw2).trans hle)
            · have huCR : u ∉ C ∪ R := fun h ↦ h.elim huC huR
              have h1 : u ∈ {z | z ∉ C ∪ R ∧ G.Adj cb.1 z} ↔ u ∈ D.Vp ∪ D.Vf := by
                rw [D.ext_C cb.1 (D.Cpart_subset ib hcb_in)]
              have h2 : u ∈ {z | z ∉ C ∪ R ∧ G.Adj w z} ↔ u ∈ D.Vp ∪ D.Vf := by
                rw [D.ext_C w hwC]
              simp only [Set.mem_ofPred_eq, huCR, not_false_eq_true, true_and] at h1 h2
              exact h2.mpr (h1.mp hcb_u)
        · by_cases hca_u₀ : G.Adj ca.1 u₀.1
          · have hu₀_Ro : u₀.1 ∈ Ro :=
              (hca_not_cb' u₀o (fun h ↦ hu₀_notSo (h ▸ hcbo_So))).mp
                ⟨hca_u₀.symm, fun h ↦ hcb_u₀ h.symm⟩
            simp only [Ro, Set.mem_iUnion, exists_prop] at hu₀_Ro
            obtain ⟨j₀, ⟨hj₀1, hj₀2⟩, hj₀⟩ := hu₀_Ro
            have hall_j₀ : ∀ u ∈ Subtype.val '' K.supp, u ∈ D.Rpart j₀ := by
              rintro u ⟨u', hu'K, rfl⟩
              have hreach : (H.induce Sᶜ).Reachable u₀ u' :=
                ConnectedComponent.exact (hu₀.trans hu'K.symm)
              obtain ⟨p⟩ := hreach
              have hwalk : ∀ {a b : (Sᶜ : Set V)} (q : (H.induce Sᶜ).Walk a b),
                  a.1 ∈ Subtype.val '' K.supp → a.1 ∈ D.Rpart j₀ → b.1 ∈ D.Rpart j₀ := by
                intro a b q
                induction q with
                | nil => intro _ ha; exact ha
                | @cons a b c hab q ih =>
                  intro haK haR
                  have hbK : b.1 ∈ Subtype.val '' K.supp := by
                    rcases haK with ⟨a', ha'K, ha'eq⟩
                    have haeq : a' = a := Subtype.ext ha'eq
                    subst haeq
                    exact ⟨b, (ConnectedComponent.eq.mpr (Adj.reachable hab.symm)).trans ha'K, rfl⟩
                  have hb_ab := hsame_ab b.1 hbK
                  let bo : (Coᶜ : Set V) := ⟨b.1, ((hS_compl_eq b.1).mp b.2).1⟩
                  have hb_notSo : bo ∉ So := ((hS_compl_eq b.1).mp b.2).2
                  have hb_Ro : b.1 ∈ Ro :=
                    (hca_not_cb' bo (fun h ↦ hb_notSo (h ▸ hcbo_So))).mp
                      ⟨(hb_ab.1.mpr hca_u₀).symm, fun h ↦ hcb_u₀ (hb_ab.2.mp h.symm)⟩
                  have ha_Ro : a.1 ∈ Ro := by
                    simp only [Ro, Set.mem_iUnion, exists_prop]
                    exact ⟨j₀, ⟨hj₀1, hj₀2⟩, haR⟩
                  have hab_G : G.Adj a.1 b.1 := by
                    let ao : (Coᶜ : Set V) := ⟨a.1, ((hS_compl_eq a.1).mp a.2).1⟩
                    have hab_star : Hstar.Adj ao bo := (hH_out (x := ao) (y := bo)).mp hab
                    have ha_Ro' : ao ∈ Ro_sub := ha_Ro
                    have hb_Ro' : bo ∈ Ro_sub := hb_Ro
                    simp only [Hstar, ha_Ro', hb_Ro', ↓reduceIte] at hab_star
                    exact hab_star
                  simp only [Ro, Set.mem_iUnion, exists_prop] at hb_Ro
                  rcases hb_Ro with ⟨jb, _, hjb⟩
                  have heq : j₀ = jb := by
                    by_contra hne; exact D.Rpart_nonadj hne a.1 haR b.1 hjb hab_G
                  exact ih hbK (heq ▸ hjb)
              exact hwalk p ⟨u₀, hu₀, rfl⟩ hj₀
            by_cases hle : iw ≤ j₀
            · left
              intro u hu
              have hwCo' : w ∈ Co := by
                simp only [Co, Set.mem_iUnion, exists_prop]; exact ⟨iw, ⟨hiw1, hiw2⟩, hiw⟩
              rw [hH_Co hwCo']
              exact (D.adj_C_R iw w hiw j₀ u (hall_j₀ u hu)).mpr hle
            · right
              intro u hu hadj
              have hwCo' : w ∈ Co := by
                simp only [Co, Set.mem_iUnion, exists_prop]; exact ⟨iw, ⟨hiw1, hiw2⟩, hiw⟩
              rw [hH_Co hwCo'] at hadj
              exact hle ((D.adj_C_R iw w hiw j₀ u (hall_j₀ u hu)).mp hadj)
          · right
            intro u hu hadj
            have hnca_u : ¬ G.Adj ca.1 u := fun h ↦ hca_u₀ ((hsame_ab u hu).1.mp h)
            have hwCo' : w ∈ Co := by
              simp only [Co, Set.mem_iUnion, exists_prop]; exact ⟨iw, ⟨hiw1, hiw2⟩, hiw⟩
            rw [hH_Co hwCo'] at hadj
            by_cases huC : u ∈ C
            · have hne : ca.1 ≠ u := fun h ↦ by
                subst h
                rcases hu with ⟨u', _, hu'eq⟩
                exact u'.2 (Or.inl ⟨cao, hcao_So, hu'eq.symm⟩)
              exact hnca_u (D.C_clique (D.Cpart_subset ia hca_in) huC hne)
            · by_cases huR : u ∈ R
              · rw [D.R_eq] at huR
                obtain ⟨ju, hju⟩ := Set.mem_iUnion.mp huR
                have hle : iw ≤ ju := (D.adj_C_R iw w hiw ju u hju).mp hadj
                exact hnca_u ((D.adj_C_R ia ca.1 hca_in ju u hju).mpr ((le_of_lt hiw1).trans hle))
              · have huCR : u ∉ C ∪ R := fun h ↦ h.elim huC huR
                have h1 : u ∈ {z | z ∉ C ∪ R ∧ G.Adj ca.1 z} ↔ u ∈ D.Vp ∪ D.Vf := by
                  rw [D.ext_C ca.1 (D.Cpart_subset ia hca_in)]
                have h2 : u ∈ {z | z ∉ C ∪ R ∧ G.Adj w z} ↔ u ∈ D.Vp ∪ D.Vf := by
                  rw [D.ext_C w hwC]
                simp only [Set.mem_ofPred_eq, huCR, not_false_eq_true, true_and] at h1 h2
                exact hnca_u (h1.mpr (h2.mp hadj))
    · right
      rintro u ⟨⟨u', hu'S⟩, hu'K, rfl⟩ hwu
      have hwu_ind : (H.induce Sᶜ).Adj ⟨u', hu'S⟩ ⟨w, hwS⟩ := hwu.symm
      have hreach : (H.induce Sᶜ).Reachable ⟨u', hu'S⟩ ⟨w, hwS⟩ := Adj.reachable hwu_ind
      exact hw ⟨⟨w, hwS⟩, (ConnectedComponent.eq.mpr hreach.symm).trans hu'K, rfl⟩
  have hH_tp : IsTriviallyPerfect H := by
    rw [lem_TP_recons H S hS_max]
    refine ⟨?_, ?_, hK_mod_H⟩
    · intro K
      rw [isTriviallyPerfect_iff_isP4C4Free]
      have hK_tp : IsTriviallyPerfect (H.induce (Subtype.val '' K.supp)) := by
        let Kstar := K.map eComp.toHom
        have hKstar_tp : IsTriviallyPerfect (Hstar.induce (Subtype.val '' Kstar.supp)) :=
          (hstar_recons.1 Kstar).induce_set _ |> fun h ↦
            h.of_embedding {
              toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, Or.inr hx⟩, Set.mem_univ _⟩
              inj' := fun a b hab ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) hab)
              map_rel_iff' := Iff.rfl }
        let eK : H.induce (Subtype.val '' K.supp) ↪g Hstar.induce (Subtype.val '' Kstar.supp) :=
          { toFun := fun ⟨v, hv⟩ ↦
              have hvS : v ∉ S := by rcases hv with ⟨w, _, rfl⟩; exact w.2
              ⟨⟨v, ((hS_compl_eq v).mp hvS).1⟩, (hK_supp_eq K _).mpr hv⟩
            inj' := fun a b hab ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) hab)
            map_rel_iff' := fun {a b} ↦ (hH_out).symm }
        exact hKstar_tp.of_embedding eK
      have hfK := isTriviallyPerfect_iff_isP4C4Free.mp hK_tp
      have hmodK := hK_mod_H K
      have hScl := hS_max.prop
      have hdisjKS : ∀ x ∈ S, x ∉ Subtype.val '' K.supp := by
        rintro x hx ⟨w, _, rfl⟩; exact w.2 hx
      constructor
      · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨hab, hbc, hcd, hac, had, hbd⟩
        change H.Adj a b at hab; change H.Adj b c at hbc; change H.Adj c d at hcd
        change ¬ H.Adj a c at hac; change ¬ H.Adj a d at had; change ¬ H.Adj b d at hbd
        have hne_ac : a ≠ c := fun h ↦ by subst h; exact had hcd
        have hne_ad : a ≠ d := fun h ↦ by subst h; exact hac hcd.symm
        have hne_bd : b ≠ d := fun h ↦ by subst h; exact had hab
        rcases ha with haS | haK <;> rcases hb with hbS | hbK <;>
          rcases hc with hcS | hcK <;> rcases hd with hdS | hdK
        · exact hac (hScl haS hcS hne_ac)
        · exact hac (hScl haS hcS hne_ac)
        · exact had (hScl haS hdS hne_ad)
        · exact hbd ((hmodK.adj_iff (hdisjKS b hbS) hcK hdK).mp hbc)
        · exact hac (hScl haS hcS hne_ac)
        · exact hac (hScl haS hcS hne_ac)
        · exact had (hScl haS hdS hne_ad)
        · exact hac ((hmodK.adj_iff (hdisjKS a haS) hbK hcK).mp hab)
        · exact hbd (hScl hbS hdS hne_bd)
        · exact hbd ((hmodK.adj_iff (hdisjKS b hbS) haK hdK).mp hab.symm)
        · exact hbd (hScl hbS hdS hne_bd)
        · exact hbd ((hmodK.adj_iff (hdisjKS b hbS) hcK hdK).mp hbc)
        · exact hac ((hmodK.adj_iff (hdisjKS c hcS) hbK haK).mp hbc.symm).symm
        · exact hac ((hmodK.adj_iff (hdisjKS c hcS) hbK haK).mp hbc.symm).symm
        · exact hbd ((hmodK.adj_iff (hdisjKS d hdS) hcK hbK).mp hcd.symm).symm
        · exact hfK.1 ⟨a, haK⟩ ⟨b, hbK⟩ ⟨c, hcK⟩ ⟨d, hdK⟩ ⟨hab, hbc, hcd, hac, had, hbd⟩
      · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
        change H.Adj a b at hab; change H.Adj b c at hbc; change H.Adj c d at hcd
        change H.Adj d a at hda; change ¬ H.Adj a c at hac; change ¬ H.Adj b d at hbd
        have hne_ac' : a ≠ c := Subtype.coe_ne_coe.mpr hne_ac
        have hne_bd' : b ≠ d := Subtype.coe_ne_coe.mpr hne_bd
        rcases ha with haS | haK <;> rcases hb with hbS | hbK <;>
          rcases hc with hcS | hcK <;> rcases hd with hdS | hdK
        · exact hac (hScl haS hcS hne_ac')
        · exact hac (hScl haS hcS hne_ac')
        · exact hbd (hScl hbS hdS hne_bd')
        · exact hbd ((hmodK.adj_iff (hdisjKS b hbS) hcK hdK).mp hbc)
        · exact hac (hScl haS hcS hne_ac')
        · exact hac (hScl haS hcS hne_ac')
        · exact hac ((hmodK.adj_iff (hdisjKS a haS) hbK hcK).mp hab)
        · exact hac ((hmodK.adj_iff (hdisjKS a haS) hbK hcK).mp hab)
        · exact hbd (hScl hbS hdS hne_bd')
        · exact hbd ((hmodK.adj_iff (hdisjKS b hbS) haK hdK).mp hab.symm)
        · exact hbd (hScl hbS hdS hne_bd')
        · exact hbd ((hmodK.adj_iff (hdisjKS b hbS) haK hdK).mp hab.symm)
        · exact hac ((hmodK.adj_iff (hdisjKS c hcS) hbK haK).mp hbc.symm).symm
        · exact hac ((hmodK.adj_iff (hdisjKS c hcS) hbK haK).mp hbc.symm).symm
        · exact hbd ((hmodK.adj_iff (hdisjKS d hdS) hcK hbK).mp hcd.symm).symm
        · exact hfK.2 ⟨a, haK⟩ ⟨b, hbK⟩ ⟨c, hcK⟩ ⟨d, hdK⟩
            ⟨hab, hbc, hcd, hda, hac, hbd, Subtype.coe_ne_coe.mp hne_ac',
             Subtype.coe_ne_coe.mp hne_bd'⟩
    · rintro _ ⟨K₁, rfl⟩ _ ⟨K₂, rfl⟩
      let K₁s := K₁.map eComp.toHom
      let K₂s := K₂.map eComp.toHom
      have hN_So : ∀ (K : (H.induce Sᶜ).ConnectedComponent) (s : (Coᶜ : Set V)), s ∈ So →
          (s.1 ∈ setNeighborSet H (Subtype.val '' K.supp) ↔
           s ∈ setNeighborSet Hstar (Subtype.val '' (K.map eComp.toHom).supp)) := by
        intro K s hs
        constructor
        · rintro ⟨_, u, ⟨⟨u', hu'S⟩, hu'K, rfl⟩, hus⟩
          have hsnot : s ∉ Subtype.val '' (K.map eComp.toHom).supp := by
            rintro ⟨z, _, hz⟩; exact z.2 (hz.symm ▸ hs)
          exact ⟨hsnot, ⟨u', ((hS_compl_eq u').mp hu'S).1⟩,
            (hK_supp_eq K _).mpr ⟨⟨u', hu'S⟩, hu'K, rfl⟩, hH_out.mp hus⟩
        · rintro ⟨_, u, huK, hus⟩
          have hsnot : s.1 ∉ Subtype.val '' K.supp := by
            rintro ⟨z, _, hz⟩; exact z.2 (Or.inl ⟨s, hs, hz.symm⟩)
          exact ⟨hsnot, u.1, (hK_supp_eq K u).mp huK, hH_out.mpr hus⟩
      have hN_sub_S : ∀ K : (H.induce Sᶜ).ConnectedComponent,
          setNeighborSet H (Subtype.val '' K.supp) ⊆ S := by
        rintro K v ⟨hvnot, _, ⟨⟨u', hu'S⟩, hu'K, rfl⟩, huv⟩
        by_contra hvS
        have huv_ind : (H.induce Sᶜ).Adj ⟨u', hu'S⟩ ⟨v, hvS⟩ := huv
        have hreach : (H.induce Sᶜ).Reachable ⟨u', hu'S⟩ ⟨v, hvS⟩ := Adj.reachable huv_ind
        exact hvnot ⟨⟨v, hvS⟩, (ConnectedComponent.eq.mpr hreach.symm).trans hu'K, rfl⟩
      have hN_type : ∀ K : (H.induce Sᶜ).ConnectedComponent,
          (ca.1 ∉ setNeighborSet H (Subtype.val '' K.supp) ∧
            ∀ c ∈ Co, c ∉ setNeighborSet H (Subtype.val '' K.supp)) ∨
          (cb.1 ∈ setNeighborSet H (Subtype.val '' K.supp) ∧
            ∀ c ∈ Co, c ∈ setNeighborSet H (Subtype.val '' K.supp)) ∨
          (ca.1 ∈ setNeighborSet H (Subtype.val '' K.supp) ∧
            cb.1 ∉ setNeighborSet H (Subtype.val '' K.supp) ∧
            (∀ u ∈ Subtype.val '' K.supp, u ∈ Ro) ∧
            ∃ j : Fin D.l, ia ≤ j ∧ j < ib ∧
              ∀ c ∈ Co, (c ∈ setNeighborSet H (Subtype.val '' K.supp) ↔
                ∃ ic : Fin D.l, ia < ic ∧ ic ≤ j ∧ c ∈ D.Cpart ic)) := by
        intro K
        obtain ⟨u₀, hu₀⟩ := K.nonempty_supp
        let u₀o : (Coᶜ : Set V) := ⟨u₀.1, ((hS_compl_eq u₀.1).mp u₀.2).1⟩
        have hu₀_inK : u₀.1 ∈ Subtype.val '' K.supp := ⟨u₀, hu₀, rfl⟩
        have hmem_S_iff : ∀ w ∈ S,
            (w ∈ setNeighborSet H (Subtype.val '' K.supp) ↔ H.Adj w u₀.1) := by
          intro w hw
          have hwnot : w ∉ Subtype.val '' K.supp := by rintro ⟨z, _, rfl⟩; exact z.2 hw
          exact ⟨fun ⟨_, u, hu, huw⟩ ↦ ((hK_mod_H K).adj_iff hwnot hu hu₀_inK).mp huw.symm,
            fun h ↦ ⟨hwnot, u₀.1, hu₀_inK, h.symm⟩⟩
        have hca_iff : ca.1 ∈ setNeighborSet H (Subtype.val '' K.supp) ↔ G.Adj ca.1 u₀.1 := by
          rw [hmem_S_iff ca.1 (Or.inl ⟨cao, hcao_So, rfl⟩), hH_out (x := cao) (y := u₀o),
            ← hHstar_eq, adj_editGraph_of_not_affected hcao_unaff_star]; rfl
        have hcb_iff : cb.1 ∈ setNeighborSet H (Subtype.val '' K.supp) ↔ G.Adj cb.1 u₀.1 := by
          rw [hmem_S_iff cb.1 (Or.inl ⟨cbo, hcbo_So, rfl⟩), hH_out (x := cbo) (y := u₀o),
            ← hHstar_eq, adj_editGraph_of_not_affected hcbo_unaff_star]; rfl
        by_cases hcb : G.Adj cb.1 u₀.1
        · right; left
          refine ⟨hcb_iff.mpr hcb, fun c hc ↦ ?_⟩
          rw [hmem_S_iff c (Or.inr hc), hH_Co hc]
          simp only [Co, Set.mem_iUnion, exists_prop] at hc
          rcases hc with ⟨ic, ⟨hic1, hic2⟩, hic⟩
          by_cases huC : u₀.1 ∈ C
          · exact D.C_clique (D.Cpart_subset ic hic) huC (fun h ↦ u₀.2 (Or.inr (by
              simp only [Co, Set.mem_iUnion, exists_prop]; exact ⟨ic, ⟨hic1, hic2⟩, h ▸ hic⟩)))
          · by_cases huR : u₀.1 ∈ R
            · rw [D.R_eq] at huR
              obtain ⟨ju, hju⟩ := Set.mem_iUnion.mp huR
              have hle : ib ≤ ju := (D.adj_C_R ib cb.1 hcb_in ju u₀.1 hju).mp hcb
              exact (D.adj_C_R ic c hic ju u₀.1 hju).mpr ((le_of_lt hic2).trans hle)
            · have huCR : u₀.1 ∉ C ∪ R := fun h ↦ h.elim huC huR
              have h1 : u₀.1 ∈ {z | z ∉ C ∪ R ∧ G.Adj cb.1 z} ↔ u₀.1 ∈ D.Vp ∪ D.Vf := by
                rw [D.ext_C cb.1 (D.Cpart_subset ib hcb_in)]
              have h2 : u₀.1 ∈ {z | z ∉ C ∪ R ∧ G.Adj c z} ↔ u₀.1 ∈ D.Vp ∪ D.Vf := by
                rw [D.ext_C c (D.Cpart_subset ic hic)]
              simp only [Set.mem_ofPred_eq, huCR, not_false_eq_true, true_and] at h1 h2
              exact h2.mpr (h1.mp hcb)
        · by_cases hca : G.Adj ca.1 u₀.1
          · right; right
            have hu₀_notSo : u₀o ∉ So := ((hS_compl_eq u₀.1).mp u₀.2).2
            have hu₀_Ro : u₀.1 ∈ Ro :=
              (hca_not_cb' u₀o (fun h ↦ hu₀_notSo (h ▸ hcbo_So))).mp
                ⟨hca.symm, fun h ↦ hcb h.symm⟩
            have hall_Ro : ∀ u ∈ Subtype.val '' K.supp, u ∈ Ro := by
              rintro u ⟨u', hu'K, rfl⟩
              let u'o : (Coᶜ : Set V) := ⟨u'.1, ((hS_compl_eq u'.1).mp u'.2).1⟩
              have hu'notSo : u'o ∉ So := ((hS_compl_eq u'.1).mp u'.2).2
              have h1 : H.Adj ca.1 u'.1 :=
                ((hK_mod_H K).adj_iff
                  (by rintro ⟨z, _, hz⟩; exact z.2 (Or.inl ⟨cao, hcao_So, hz.symm⟩))
                  hu₀_inK ⟨u', hu'K, rfl⟩).mp
                  ((hmem_S_iff ca.1 (Or.inl ⟨cao, hcao_So, rfl⟩)).mp (hca_iff.mpr hca))
              have h2 : ¬ H.Adj cb.1 u'.1 := fun h ↦ hcb (hcb_iff.mp ((hmem_S_iff cb.1
                (Or.inl ⟨cbo, hcbo_So, rfl⟩)).mpr (((hK_mod_H K).adj_iff
                (by rintro ⟨z, _, hz⟩; exact z.2 (Or.inl ⟨cbo, hcbo_So, hz.symm⟩))
                ⟨u', hu'K, rfl⟩ hu₀_inK).mp h)))
              have h1G : G.Adj ca.1 u'.1 := by
                have hstar := (hH_out (x := cao) (y := u'o)).mp h1
                rw [← hHstar_eq, adj_editGraph_of_not_affected hcao_unaff_star] at hstar
                exact hstar
              have h2G : ¬ G.Adj cb.1 u'.1 := fun h ↦ h2 ((hH_out (x := cbo) (y := u'o)).mpr (by
                rw [← hHstar_eq, adj_editGraph_of_not_affected hcbo_unaff_star]; exact h))
              exact (hca_not_cb' u'o (fun h ↦ hu'notSo (h ▸ hcbo_So))).mp
                ⟨h1G.symm, fun h ↦ h2G h.symm⟩
            simp only [Ro, Set.mem_iUnion, exists_prop] at hu₀_Ro
            obtain ⟨j₀, ⟨hj₀1, hj₀2⟩, hj₀⟩ := hu₀_Ro
            refine ⟨hca_iff.mpr hca, fun h ↦ hcb (hcb_iff.mp h), hall_Ro, j₀, hj₀1, hj₀2,
              fun c hc ↦ ?_⟩
            rw [hmem_S_iff c (Or.inr hc), hH_Co hc]
            simp only [Co, Set.mem_iUnion, exists_prop] at hc
            rcases hc with ⟨ic, ⟨hic1, hic2⟩, hic⟩
            rw [D.adj_C_R ic c hic j₀ u₀.1 hj₀]
            constructor
            · intro hle; exact ⟨ic, hic1, hle, hic⟩
            · rintro ⟨ic', _, hle, hic'⟩
              have heq : ic = ic' := by
                by_contra hne; exact Set.disjoint_left.mp (D.Cpart_disj hne) hic hic'
              exact heq ▸ hle
          · left
            refine ⟨fun h ↦ hca (hca_iff.mp h), fun c hc hcN ↦ ?_⟩
            have hc_adj : G.Adj c u₀.1 := (hH_Co hc).mp ((hmem_S_iff c (Or.inr hc)).mp hcN)
            simp only [Co, Set.mem_iUnion, exists_prop] at hc
            rcases hc with ⟨ic, ⟨hic1, _⟩, hic⟩
            by_cases huC : u₀.1 ∈ C
            · have hne : ca.1 ≠ u₀.1 := fun h ↦ u₀.2 (Or.inl ⟨cao, hcao_So, h⟩)
              exact hca (D.C_clique (D.Cpart_subset ia hca_in) huC hne)
            · by_cases huR : u₀.1 ∈ R
              · rw [D.R_eq] at huR
                obtain ⟨ju, hju⟩ := Set.mem_iUnion.mp huR
                have hle : ic ≤ ju := (D.adj_C_R ic c hic ju u₀.1 hju).mp hc_adj
                exact hca ((D.adj_C_R ia ca.1 hca_in ju u₀.1 hju).mpr ((le_of_lt hic1).trans hle))
              · have huCR : u₀.1 ∉ C ∪ R := fun h ↦ h.elim huC huR
                have h1 : u₀.1 ∈ {z | z ∉ C ∪ R ∧ G.Adj ca.1 z} ↔ u₀.1 ∈ D.Vp ∪ D.Vf := by
                  rw [D.ext_C ca.1 (D.Cpart_subset ia hca_in)]
                have h2 : u₀.1 ∈ {z | z ∉ C ∪ R ∧ G.Adj c z} ↔ u₀.1 ∈ D.Vp ∪ D.Vf := by
                  rw [D.ext_C c (D.Cpart_subset ic hic)]
                simp only [Set.mem_ofPred_eq, huCR, not_false_eq_true, true_and] at h1 h2
                exact hca (h1.mpr (h2.mp hc_adj))
      have hbeta_same_So : ∀ (Ka Kb : (H.induce Sᶜ).ConnectedComponent),
          (∀ u ∈ Subtype.val '' Ka.supp, u ∈ Ro) →
          (∀ u ∈ Subtype.val '' Kb.supp, u ∈ Ro) →
          ∀ s ∈ So, (s.1 ∈ setNeighborSet H (Subtype.val '' Ka.supp) ↔
            s.1 ∈ setNeighborSet H (Subtype.val '' Kb.supp)) := by
        intro Ka Kb hKa hKb s hs
        rw [hN_So Ka s hs, hN_So Kb s hs]
        obtain ⟨ua, hua⟩ := Ka.nonempty_supp
        obtain ⟨ub, hub⟩ := Kb.nonempty_supp
        let uao : (Coᶜ : Set V) := ⟨ua.1, ((hS_compl_eq ua.1).mp ua.2).1⟩
        let ubo : (Coᶜ : Set V) := ⟨ub.1, ((hS_compl_eq ub.1).mp ub.2).1⟩
        have hua_Ro : uao ∈ Ro_sub := hKa ua.1 ⟨ua, hua, rfl⟩
        have hub_Ro : ubo ∈ Ro_sub := hKb ub.1 ⟨ub, hub, rfl⟩
        have hs_notRo : s ∉ Ro_sub := fun h ↦ Set.disjoint_left.mp hRo_disj_So h hs
        have h1 : s ∈ setNeighborSet Hstar (Subtype.val '' (Ka.map eComp.toHom).supp) ↔
            Hstar.Adj s uao := by
          have hsnot : s ∉ Subtype.val '' (Ka.map eComp.toHom).supp := by
            rintro ⟨z, _, hz⟩; exact z.2 (hz.symm ▸ hs)
          have hua_in := (hK_supp_eq Ka uao).mpr ⟨ua, hua, rfl⟩
          constructor
          · rintro ⟨_, u, hu, hus⟩
            exact ((hK_star_mod Ka).adj_iff hsnot hu hua_in).mp hus.symm
          · intro h
            exact ⟨hsnot, uao, hua_in, h.symm⟩
        have h2 : s ∈ setNeighborSet Hstar (Subtype.val '' (Kb.map eComp.toHom).supp) ↔
            Hstar.Adj s ubo := by
          have hsnot : s ∉ Subtype.val '' (Kb.map eComp.toHom).supp := by
            rintro ⟨z, _, hz⟩; exact z.2 (hz.symm ▸ hs)
          have hub_in := (hK_supp_eq Kb ubo).mpr ⟨ub, hub, rfl⟩
          constructor
          · rintro ⟨_, u, hu, hus⟩
            exact ((hK_star_mod Kb).adj_iff hsnot hu hub_in).mp hus.symm
          · intro h
            exact ⟨hsnot, ubo, hub_in, h.symm⟩
        rw [h1, h2]
        simp [Hstar, hs_notRo, hua_Ro, hub_Ro]
      have hcb_implies_ca : ∀ K : (H.induce Sᶜ).ConnectedComponent,
          cb.1 ∈ setNeighborSet H (Subtype.val '' K.supp) →
          ca.1 ∈ setNeighborSet H (Subtype.val '' K.supp) := by
        intro K hcbK
        obtain ⟨u₀, hu₀⟩ := K.nonempty_supp
        let u₀o : (Coᶜ : Set V) := ⟨u₀.1, ((hS_compl_eq u₀.1).mp u₀.2).1⟩
        have hcbG : G.Adj cb.1 u₀.1 := by
          have hwnot : cb.1 ∉ Subtype.val '' K.supp := by
            rintro ⟨z, _, hz⟩; exact z.2 (Or.inl ⟨cbo, hcbo_So, hz.symm⟩)
          rcases hcbK with ⟨_, u, hu, huc⟩
          have hH := ((hK_mod_H K).adj_iff hwnot hu ⟨u₀, hu₀, rfl⟩).mp huc.symm
          have hstar := (hH_out (x := cbo) (y := u₀o)).mp hH
          rw [← hHstar_eq, adj_editGraph_of_not_affected hcbo_unaff_star] at hstar
          exact hstar
        have hcaG : G.Adj ca.1 u₀.1 := by
          by_cases huC : u₀.1 ∈ C
          · exact D.C_clique (D.Cpart_subset ia hca_in) huC
              (fun h ↦ u₀.2 (Or.inl ⟨cao, hcao_So, h⟩))
          · by_cases huR : u₀.1 ∈ R
            · rw [D.R_eq] at huR
              obtain ⟨ju, hju⟩ := Set.mem_iUnion.mp huR
              have hle : ib ≤ ju := (D.adj_C_R ib cb.1 hcb_in ju u₀.1 hju).mp hcbG
              exact (D.adj_C_R ia ca.1 hca_in ju u₀.1 hju).mpr ((le_of_lt hab_lt).trans hle)
            · have huCR : u₀.1 ∉ C ∪ R := fun h ↦ h.elim huC huR
              have h1 : u₀.1 ∈ {z | z ∉ C ∪ R ∧ G.Adj cb.1 z} ↔ u₀.1 ∈ D.Vp ∪ D.Vf := by
                rw [D.ext_C cb.1 (D.Cpart_subset ib hcb_in)]
              have h2 : u₀.1 ∈ {z | z ∉ C ∪ R ∧ G.Adj ca.1 z} ↔ u₀.1 ∈ D.Vp ∪ D.Vf := by
                rw [D.ext_C ca.1 (D.Cpart_subset ia hca_in)]
              simp only [Set.mem_ofPred_eq, huCR, not_false_eq_true, true_and] at h1 h2
              exact h2.mpr (h1.mp hcbG)
        have hcaH : H.Adj ca.1 u₀.1 := (hH_out (x := cao) (y := u₀o)).mpr (by
          rw [← hHstar_eq, adj_editGraph_of_not_affected hcao_unaff_star]; exact hcaG)
        exact ⟨by rintro ⟨z, _, hz⟩; exact z.2 (Or.inl ⟨cao, hcao_So, hz.symm⟩),
          u₀.1, ⟨u₀, hu₀, rfl⟩, hcaH.symm⟩
      have hnest_star :
          setNeighborSet Hstar (Subtype.val '' K₁s.supp) ⊆
            setNeighborSet Hstar (Subtype.val '' K₂s.supp) ∨
          setNeighborSet Hstar (Subtype.val '' K₂s.supp) ⊆
            setNeighborSet Hstar (Subtype.val '' K₁s.supp) :=
        hstar_recons.2.1 _ ⟨K₁s, rfl⟩ _ ⟨K₂s, rfl⟩
      rcases hN_type K₁ with
          ⟨h1nca, h1noCo⟩ | ⟨h1cb, h1allCo⟩ | ⟨h1ca, h1ncb, h1Ro, j1, _, _, h1Co⟩ <;>
        rcases hN_type K₂ with
          ⟨h2nca, h2noCo⟩ | ⟨h2cb, h2allCo⟩ | ⟨h2ca, h2ncb, h2Ro, j2, _, _, h2Co⟩
      · rcases hnest_star with hsub | hsub
        · left; intro v hv
          rcases hN_sub_S K₁ hv with ⟨s, hs, rfl⟩ | hvCo
          · exact (hN_So K₂ s hs).mpr (hsub ((hN_So K₁ s hs).mp hv))
          · exact (h1noCo v hvCo hv).elim
        · right; intro v hv
          rcases hN_sub_S K₂ hv with ⟨s, hs, rfl⟩ | hvCo
          · exact (hN_So K₁ s hs).mpr (hsub ((hN_So K₂ s hs).mp hv))
          · exact (h2noCo v hvCo hv).elim
      · left; intro v hv
        rcases hN_sub_S K₁ hv with ⟨s, hs, rfl⟩ | hvCo
        · rcases hnest_star with hsub | hsub
          · exact (hN_So K₂ s hs).mpr (hsub ((hN_So K₁ s hs).mp hv))
          · exact (h1nca (hcb_implies_ca K₁ ((hN_So K₁ cbo hcbo_So).mpr
              (hsub ((hN_So K₂ cbo hcbo_So).mp h2cb))))).elim
        · exact (h1noCo v hvCo hv).elim
      · left; intro v hv
        rcases hN_sub_S K₁ hv with ⟨s, hs, rfl⟩ | hvCo
        · rcases hnest_star with hsub | hsub
          · exact (hN_So K₂ s hs).mpr (hsub ((hN_So K₁ s hs).mp hv))
          · exact (h1nca ((hN_So K₁ cao hcao_So).mpr (hsub ((hN_So K₂ cao hcao_So).mp h2ca)))).elim
        · exact (h1noCo v hvCo hv).elim
      · right; intro v hv
        rcases hN_sub_S K₂ hv with ⟨s, hs, rfl⟩ | hvCo
        · rcases hnest_star with hsub | hsub
          · exact (h2nca (hcb_implies_ca K₂ ((hN_So K₂ cbo hcbo_So).mpr
              (hsub ((hN_So K₁ cbo hcbo_So).mp h1cb))))).elim
          · exact (hN_So K₁ s hs).mpr (hsub ((hN_So K₂ s hs).mp hv))
        · exact (h2noCo v hvCo hv).elim
      · rcases hnest_star with hsub | hsub
        · left; intro v hv
          rcases hN_sub_S K₁ hv with ⟨s, hs, rfl⟩ | hvCo
          · exact (hN_So K₂ s hs).mpr (hsub ((hN_So K₁ s hs).mp hv))
          · exact h2allCo v hvCo
        · right; intro v hv
          rcases hN_sub_S K₂ hv with ⟨s, hs, rfl⟩ | hvCo
          · exact (hN_So K₁ s hs).mpr (hsub ((hN_So K₂ s hs).mp hv))
          · exact h1allCo v hvCo
      · right; intro v hv
        rcases hN_sub_S K₂ hv with ⟨s, hs, rfl⟩ | hvCo
        · rcases hnest_star with hsub | hsub
          · exact (h2ncb ((hN_So K₂ cbo hcbo_So).mpr (hsub ((hN_So K₁ cbo hcbo_So).mp h1cb)))).elim
          · exact (hN_So K₁ s hs).mpr (hsub ((hN_So K₂ s hs).mp hv))
        · exact h1allCo v hvCo
      · right; intro v hv
        rcases hN_sub_S K₂ hv with ⟨s, hs, rfl⟩ | hvCo
        · rcases hnest_star with hsub | hsub
          · exact (h2nca ((hN_So K₂ cao hcao_So).mpr (hsub ((hN_So K₁ cao hcao_So).mp h1ca)))).elim
          · exact (hN_So K₁ s hs).mpr (hsub ((hN_So K₂ s hs).mp hv))
        · exact (h2noCo v hvCo hv).elim
      · left; intro v hv
        rcases hN_sub_S K₁ hv with ⟨s, hs, rfl⟩ | hvCo
        · rcases hnest_star with hsub | hsub
          · exact (hN_So K₂ s hs).mpr (hsub ((hN_So K₁ s hs).mp hv))
          · exact (h1ncb ((hN_So K₁ cbo hcbo_So).mpr (hsub ((hN_So K₂ cbo hcbo_So).mp h2cb)))).elim
        · exact h2allCo v hvCo
      · rcases le_total j1 j2 with hle | hle
        · left; intro v hv
          rcases hN_sub_S K₁ hv with ⟨s, hs, rfl⟩ | hvCo
          · exact (hbeta_same_So K₁ K₂ h1Ro h2Ro s hs).mp hv
          · rcases (h1Co v hvCo).mp hv with ⟨ic, hic1, hic2, hic⟩
            exact (h2Co v hvCo).mpr ⟨ic, hic1, hic2.trans hle, hic⟩
        · right; intro v hv
          rcases hN_sub_S K₂ hv with ⟨s, hs, rfl⟩ | hvCo
          · exact (hbeta_same_So K₁ K₂ h1Ro h2Ro s hs).mpr hv
          · rcases (h2Co v hvCo).mp hv with ⟨ic, hic1, hic2, hic⟩
            exact (h1Co v hvCo).mpr ⟨ic, hic1, hic2.trans hle, hic⟩
  refine ⟨F, ⟨?_, ?_, hH_tp⟩, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    rcases e' with ⟨a, b⟩
    intro hd
    exact diffEdges_nonDiag Go Hstar he' (by
      rw [Sym2.mk_isDiag_iff]; exact Subtype.ext (Sym2.mk_isDiag_iff.mp hd))
  · calc F.card = Fstar.card := Finset.card_map _
      _ ≤ Fo.card := hFstar_card
      _ ≤ k := hFo_card
  · intro hdel e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    rcases e' with ⟨x, y⟩
    rcases (hFstar_mem x y).mp he' with ⟨_, _, hFo_xy⟩ | ⟨hx, hy, hFo_vy⟩ | ⟨hx, hy, hFo_vx⟩
    · exact hdel (Sym2.map inc s(x, y)) (hFo_sub s(x, y) hFo_xy)
    · have hGvy : Go.Adj vo y := hdel (Sym2.map inc s(vo, y)) (hFo_sub s(vo, y) hFo_vy)
      exact (hRo_mod_Go.adj_iff_left hy hx hvoRo).mpr hGvy
    · have hGvx : Go.Adj vo x := hdel (Sym2.map inc s(vo, x)) (hFo_sub s(vo, x) hFo_vx)
      exact ((hRo_mod_Go.adj_iff_left hx hy hvoRo).mpr hGvx).symm
  · intro hcomp e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    rcases e' with ⟨x, y⟩
    rcases (hFstar_mem x y).mp he' with ⟨_, _, hFo_xy⟩ | ⟨hx, hy, hFo_vy⟩ | ⟨hx, hy, hFo_vx⟩
    · exact hcomp (Sym2.map inc s(x, y)) (hFo_sub s(x, y) hFo_xy)
    · have hGvy : ¬ Go.Adj vo y := hcomp (Sym2.map inc s(vo, y)) (hFo_sub s(vo, y) hFo_vy)
      exact fun h ↦ hGvy ((hRo_mod_Go.adj_iff_left hy hx hvoRo).mp h)
    · have hGvx : ¬ Go.Adj vo x := hcomp (Sym2.map inc s(vo, x)) (hFo_sub s(vo, x) hFo_vx)
      exact fun h ↦ hGvx ((hRo_mod_Go.adj_iff_left hx hy hvoRo).mp h.symm)

/-- **Lemma 4** (`lem:shaft`, `rule:shaft`): Rule 4 is safe for editing, deletion, and
completion. -/
theorem lem_shaft {V : Type u} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {C R : Set V} (D : CombDecomp G C R) {pa pb : ℕ}
    (hpa : IsRPacking D.Clist (2 * k + 1) pa)
    (hpb : IsRPacking D.Clist.reverse (2 * k + 1) pb)
    (hdisj : pa + pb ≤ D.l) :
    let S : Set V := (⋃ (i : Fin D.l) (_ : pa ≤ i.val ∧ i.val < D.l - pb), D.Cpart i)ᶜ
    (HasKEditing G k ↔ HasKEditing (G.induce S) k) ∧
    (HasKDeletion G k ↔ HasKDeletion (G.induce S) k) ∧
    (HasKCompletion G k ↔ HasKCompletion (G.induce S) k) := by
  intro S
  refine ⟨⟨fun h ↦ h.induce S, fun ⟨F', hF'⟩ ↦
      let ⟨F, hF, _, _⟩ := rule4_lift D hpa hpb hdisj hF'
      ⟨F, hF⟩⟩,
    ⟨fun h ↦ h.induce S, fun ⟨F', hF', hd⟩ ↦
      let ⟨F, hF, hfd, _⟩ := rule4_lift D hpa hpb hdisj hF'
      ⟨F, hF, hfd hd⟩⟩,
    ⟨fun h ↦ h.induce S, fun ⟨F', hF', hc⟩ ↦
      let ⟨F, hF, _, hfc⟩ := rule4_lift D hpa hpb hdisj hF'
      ⟨F, hF, hfc hc⟩⟩⟩

/-- **Observation 4** (`obs:shaft`): If `(G, k)` is reduced under Rules 2 and 4, then for any comb
`(C, R)` of `G`, `|C| ≤ 6k + 2`. -/
theorem obs_shaft {V : Type u} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hR2 : ReducedRule2 G k) (hR4 : ReducedRule4 G k)
    {C R : Set V} (D : CombDecomp G C R) :
    C.ncard ≤ 6 * k + 2 := by
  classical
  have hClist_len : D.Clist.length = D.l := D.length_Clist
  have hC_sum : (D.Clist.map Finset.card).sum = C.ncard := by
    have h1 := D.sum_map_card_Clist_take D.l le_rfl
    have htake : D.Clist.take D.l = D.Clist := List.take_of_length_le (by rw [hClist_len])
    rw [htake] at h1
    rw [h1]
    congr 1; ext v
    simp only [D.C_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, i.isLt, hi⟩⟩
  have hC_bound : ∀ X ∈ D.Clist, X.card ≤ k + 1 := by
    intro X hX
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hX
    rw [D.card_getElem_Clist i hi]
    exact hR2 (D.Cpart ⟨i, D.length_Clist ▸ hi⟩) (D.Cpart_crit ⟨i, D.length_Clist ▸ hi⟩)
  by_contra hgt
  push Not at hgt
  have htot : 2 * k + 1 ≤ (D.Clist.map Finset.card).sum := by omega
  obtain ⟨pa, hpa⟩ := exists_isRPacking (by omega : 1 ≤ 2 * k + 1) htot
  have hpa_sum : ((D.Clist.take pa).map Finset.card).sum ≤ 3 * k + 1 := by
    have := obs_packing (by omega : 1 ≤ 2 * k + 1) (by omega : 1 ≤ k + 1) hC_bound hpa
    omega
  have htot_rev : 2 * k + 1 ≤ (D.Clist.reverse.map Finset.card).sum := by
    rw [List.map_reverse, List.sum_reverse]; exact htot
  obtain ⟨pb, hpb⟩ := exists_isRPacking (by omega : 1 ≤ 2 * k + 1) htot_rev
  have hpb_bound : ∀ X ∈ D.Clist.reverse, X.card ≤ k + 1 := fun X hX ↦
    hC_bound X (List.mem_reverse.mp hX)
  have hpb_sum : ((D.Clist.reverse.take pb).map Finset.card).sum ≤ 3 * k + 1 := by
    have := obs_packing (by omega : 1 ≤ 2 * k + 1) (by omega : 1 ≤ k + 1) hpb_bound hpb
    omega
  have hpa_le : pa ≤ D.l := hClist_len ▸ hpa.2.1
  have hpb_le : pb ≤ D.l := by simpa [hClist_len] using hpb.2.1
  have hsum_pa_pb : ((D.Clist.take pa).map Finset.card).sum +
      ((D.Clist.reverse.take pb).map Finset.card).sum ≤ 6 * k + 2 := by omega
  have hlt_sum : pa + pb < D.l := by
    by_contra hge
    push Not at hge
    have hcov : C.ncard ≤
        (⋃ (i : Fin D.l) (_ : i.val < pa), D.Cpart i).ncard +
        (⋃ (i : Fin D.l) (_ : D.l - pb ≤ i.val), D.Cpart i).ncard := by
      calc C.ncard ≤
            ((⋃ (i : Fin D.l) (_ : i.val < pa), D.Cpart i) ∪
             (⋃ (i : Fin D.l) (_ : D.l - pb ≤ i.val), D.Cpart i)).ncard := by
            refine Set.ncard_le_ncard ?_
            intro v hv
            rw [D.C_eq] at hv
            rcases Set.mem_iUnion.mp hv with ⟨i, hi⟩
            by_cases hlt : i.val < pa
            · exact Or.inl (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hlt, hi⟩⟩)
            · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by omega, hi⟩⟩)
        _ ≤ _ := Set.ncard_union_le _ _
    rw [← D.sum_map_card_Clist_take pa hpa_le,
      ← D.sum_map_card_Clist_reverse_take pb hpb_le] at hcov
    omega
  have heq := hR4 D pa pb hpa hpb (le_of_lt hlt_sum)
  omega

end Papers.arxiv_2306_16899

end
