module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Roberson, Tim Seppelt, "Lasserre
   Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability", arXiv:2302.10538,
   https://arxiv.org/abs/2302.10538, DOI: https://doi.org/10.46298/theoretics.24.20. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import Papers.arxiv_2302_10538.Bilabelled

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
import PaperLib.Combinatorics.GraphMinor.TreeAttachment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Bodlaender's Lemma, Bounded Treewidth of $\mathcal{L}_t^+$, and Level Inclusion

This module formalizes Bodlaender's uniform-bag tree and path decomposition lemmas, the
`3 * t - 1` treewidth upper bound for graphs underlying $\mathcal{L}_t^+$, and the level
inclusion $\mathcal{L}_t \subseteq \mathcal{L}_{t+1}$ and
$\mathcal{L}_t^+ \subseteq \mathcal{L}_{t+1}^+$ (up to unlabelling) from `arXiv:2302.10538`.

## Main declarations

* `exists_treeDecomposition_card_eq_of_treewidth_le` (`lem:bodlaender8`): uniform-bag
  (`k + 1`) and uniform-intersection (`k`) tree decomposition.
* `exists_pathDecomposition_card_eq_of_pathwidth_le` (`lem:bodlaender8pw`): pathwidth analogue
  over `pathGraph m`.
* `hasTreewidthLe_of_inLasserrePlus`, `hasTreewidthLe_of_underlyingLasserrePlus`,
  `treewidth_le_of_underlyingLasserrePlus` (`lem:tw3t`): `treewidth ≤ 3 * t - 1` for
  $\mathcal{L}_t^+$.
* `liftBilabelled`, `slotSumEquiv`, `embedSlot`, `liftPerm`, `diagLeft`, `diagRight`,
  `liftBilabelled_permAct_iso`, `not_literal_liftBilabelled_permAct_iso`,
  `inLasserrePlus_liftBilabelled`, `underlyingLasserrePlus_mono`, `inLasserre_liftBilabelled`,
  `underlyingLasserre_mono` (`lem:inclusion-plus`, `lem:inclusion`): level lifting `t → t + 1`
  and monotonicity in `t`.

## Source correspondence

Corresponds to Section 2.3 (Lemma 2.6 / `lem:bodlaender8`, `lem:bodlaender8pw`), Section 4.1
(Lemma 4.6 / `lem:tw3t`), and Appendix C (`app:lt-ltplus`) of `final-theoretics.tex`
(`arXiv:2302.10538`).

Note on `lem:inclusion-plus`: the permutation identity writes $\boldsymbol{I}^{t+1, s(\sigma(t))}$
and $\boldsymbol{I}^{2t+2, s(\sigma(2t))}$ in the outer diagonal factors around
$\widehat{\boldsymbol{F}}^{\widehat{\sigma}}$. Since $\widehat{\sigma}$ has already placed
$(\boldsymbol{u}\boldsymbol{v})_{\sigma(t)}$ at in-slot $t$ and
$(\boldsymbol{u}\boldsymbol{v})_{\sigma(2t)}$ at out-slot $t$ (global slot $2t+1$), the matching
series factors use $\boldsymbol{I}^{t+1, t}$ and $\boldsymbol{I}^{2t+2, 2t+1}$
(`liftBilabelled_permAct_iso`; see `not_literal_liftBilabelled_permAct_iso`).
-/

@[expose] public section

namespace Papers.arxiv_2302_10538

open SimpleGraph

section BodlaenderTreewidth

private lemma inter_ncard_eq_of_ne {V : Type*} {A B : Set V} {k : ℕ}
    (hAf : A.Finite) (hAc : A.ncard = k + 1) (hBf : B.Finite) (hBc : B.ncard = k + 1)
    (hne : A ≠ B) (hge : ¬ (A ∩ B).ncard < k) : (A ∩ B).ncard = k := by
  have hsub : (A ∩ B).ncard ≤ A.ncard := Set.ncard_le_ncard Set.inter_subset_left hAf
  by_contra! hne_k
  have hge1 : k + 1 ≤ (A ∩ B).ncard := by omega
  exact hne ((Set.eq_of_subset_of_ncard_le Set.inter_subset_left (hAc ▸ hge1) hAf).symm.trans
    (Set.eq_of_subset_of_ncard_le Set.inter_subset_right (hBc ▸ hge1) hBf))

private lemma exists_interp_bag {V : Type*} {A C : Set V} {k : ℕ}
    (hAf : A.Finite) (hAc : A.ncard = k + 1) (hCf : C.Finite) (hCc : C.ncard = k + 1)
    (hne : A ≠ C) (hlt : (A ∩ C).ncard < k) :
    ∃ B : Set V,
      B.Finite ∧ B.ncard = k + 1 ∧ A ≠ B ∧ (A ∩ B).ncard = k ∧
      B ≠ C ∧ (B ∩ C).ncard = (A ∩ C).ncard + 1 ∧ A ∩ C ⊆ B ∧ B ⊆ A ∪ C := by
  obtain ⟨v, hvA, hvC⟩ := Set.not_subset.mp fun h ↦
    hne (Set.eq_of_subset_of_ncard_le h (by rw [hAc, hCc]) hCf)
  obtain ⟨w, hwC, hwA⟩ := Set.not_subset.mp fun h ↦
    hne (Set.eq_of_subset_of_ncard_le h (by rw [hAc, hCc]) hAf).symm
  let B : Set V := insert w (A \ {v})
  have hdiff : (A \ {v}).ncard = k := by
    have hd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hvA) hAf
    rw [Set.ncard_singleton, hAc] at hd; omega
  have hB_card : B.ncard = k + 1 := by
    have hwAv : w ∉ A \ {v} := fun h ↦ hwA h.1
    rw [show B = insert w (A \ {v}) from rfl, Set.ncard_insert_of_notMem hwAv hAf.sdiff, hdiff]
  have hAB : A ∩ B = A \ {v} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, B,
      Set.mem_insert_iff]
    exact ⟨fun ⟨hxA, h⟩ ↦ h.elim (fun hxw ↦ (hwA (hxw ▸ hxA)).elim) id,
      fun ⟨hxA, hxv⟩ ↦ ⟨hxA, .inr ⟨hxA, hxv⟩⟩⟩
  have hAB_ne : A ≠ B := fun heq ↦ by
    rcases (heq ▸ hvA : v ∈ B) with rfl | h <;> [exact hwA hvA; exact h.2 rfl]
  have hBC : B ∩ C = insert w (A ∩ C) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, B, Set.mem_sdiff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨hB, hxC⟩ ↦ hB.elim .inl fun ⟨hxA, _⟩ ↦ .inr ⟨hxA, hxC⟩,
      fun h ↦ h.elim (fun hxw ↦ ⟨.inl hxw, hxw ▸ hwC⟩)
        fun ⟨hxA, hxC⟩ ↦ ⟨.inr ⟨hxA, fun hxv ↦ hvC (hxv ▸ hxC)⟩, hxC⟩⟩
  have hBC_card : (B ∩ C).ncard = (A ∩ C).ncard + 1 := by
    rw [hBC, Set.ncard_insert_of_notMem (fun (h : w ∈ A ∩ C) ↦ hwA h.1) (hAf.inter_of_left C)]
  have hBC_ne : B ≠ C := fun heq ↦ by
    have h1 : (B ∩ C).ncard = k + 1 := by rw [heq, Set.inter_self, hCc]
    omega
  refine ⟨B, hAf.sdiff.insert w, hB_card, hAB_ne, hAB ▸ hdiff, hBC_ne, hBC_card,
    fun x ⟨hxA, hxC⟩ ↦ .inr ⟨hxA, fun hxv ↦ hvC (hxv ▸ hxC)⟩,
    fun x (h : x ∈ insert w (A \ {v})) ↦ h.elim (fun hxw ↦ .inr (hxw ▸ hwC)) fun hx ↦ .inl hx.1⟩

private lemma preconnected_induce_insert_of_adj {I : Type*} {T : SimpleGraph I} {F : Set I}
    (hF : (T.induce F).Preconnected) {s u : I} (hs : s ∈ F) (hadj : T.Adj s u) :
    (T.induce (insert u F)).Preconnected := by
  have to_s : ∀ z : ↥(insert u F), (T.induce (insert u F)).Reachable ⟨s, Or.inr hs⟩ z := by
    rintro ⟨z, rfl | hz⟩
    · exact Adj.reachable hadj
    · obtain ⟨p⟩ := hF ⟨s, hs⟩ ⟨z, hz⟩
      exact ⟨p.map (T.induceHomOfLE (Set.subset_insert u F)).toHom⟩
  exact fun a b ↦ (to_s a).symm.trans (to_s b)

private lemma neighborSet_inter_empty_of_isTree {I : Type*} {T : SimpleGraph I}
    (hT : T.IsTree) {s t : I} (hadj : T.Adj s t) :
    T.neighborSet s ∩ T.neighborSet t = ∅ := by
  ext w; simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hsw, htw⟩
  let p₁ : T.Walk s t := .cons hsw (.cons htw.symm .nil)
  have hp₁ : p₁.IsPath := by simp [p₁, hsw.ne, htw.ne.symm, hadj.ne]
  have hlen := congrArg Walk.length ((hT.existsUnique_path s t).unique hp₁ hadj.isPath_toWalk)
  simp [p₁] at hlen

private lemma isTree_contractEdge_of_adj {I : Type*} [Finite I] {T : SimpleGraph I}
    (hT : T.IsTree) {s t : I} (hadj : T.Adj s t) : (T.contractEdge s(s, t)).IsTree := by
  rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq]
  refine ⟨hadj.connected_contractEdge_iff.mpr hT.connected, ?_⟩
  have hedge := hadj.ncard_edgeSet_eq_ncard_contractEdge_add
  rw [neighborSet_inter_empty_of_isTree hT hadj, Set.ncard_empty, add_zero] at hedge
  have hcardT := hT.ncard_edgeSet_add_one; have hcardQ := hadj.natCard_quotient_edgeSetoid_add_one
  omega

private lemma isTree_subdivideEdge_of_adj {I : Type*} [Finite I] {T : SimpleGraph I}
    (hT : T.IsTree) {s t : I} (hadj : T.Adj s t) : (T.subdivideEdge s(s, t)).IsTree := by
  let G := T.subdivideEdge s(s, t); let u : I ⊕ Unit := .inl s; let v : I ⊕ Unit := .inr ()
  have huv : G.Adj u v := (subdivideEdge_adj_inl_inr T s(s, t) s ()).mpr (Sym2.mem_mk_left s t)
  have hTq : (G.contractEdge s(u, v)).IsTree :=
    (subdivideEdgeQuotientIso hadj (edgeSetoid s(u, v))
      (fun _ _ ↦ edgeSetoid_rel_iff)).isTree_iff.mpr hT
  have hdisj : G.neighborSet u ∩ G.neighborSet v = ∅ := by
    ext z; simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_empty_iff_false, iff_false]
    rintro ⟨huz, hvz⟩
    rcases z with y | ⟨⟩
    · obtain ⟨hty, hne⟩ := (subdivideEdge_adj_inl_inl T s(s, t) s y).mp huz
      rcases Sym2.mem_iff.mp ((subdivideEdge_adj_inr_inl T s(s, t) () y).mp hvz) with
        rfl | rfl <;> [exact hty.ne rfl; exact hne rfl]
    · exact (subdivideEdge_adj_inr_inr T s(s, t) () ()) hvz
  have hedge := huv.ncard_edgeSet_eq_ncard_contractEdge_add
  rw [hdisj, Set.ncard_empty, add_zero] at hedge
  have hcardQ := huv.natCard_quotient_edgeSetoid_add_one; have hcardT := hTq.ncard_edgeSet_add_one
  rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq]
  refine ⟨huv.connected_contractEdge_iff.mp hTq.connected, ?_⟩
  change G.edgeSet.ncard + 1 = Nat.card (I ⊕ Unit); omega

private lemma bodlaender_growBags {V : Type*} [Finite V] {G : SimpleGraph V} {k n : ℕ}
    {T : SimpleGraph (Fin n)} (hcard : k + 1 ≤ Nat.card V) :
    ∀ (m : ℕ) (X : Fin n → Set V), G.IsTreeDecompositionOfWidthLe T X k →
      (∑ t : Fin n, (k + 1 - (X t).ncard)) = m →
      ∃ X' : Fin n → Set V, G.IsTreeDecomposition T X' ∧
        ∀ t : Fin n, (X' t).Finite ∧ (X' t).ncard = k + 1 := by
  classical
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro X ⟨hTD, hbags⟩ hm
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨X, hTD, fun t ↦ ⟨(hbags t).1, ?_⟩⟩
      have h0 := Finset.sum_eq_zero_iff.mp hm t (Finset.mem_univ t)
      have := (hbags t).2; omega
    · have ⟨r, hr⟩ : ∃ r : Fin n, (X r).ncard < k + 1 := by
        by_contra! hall
        exact hm0 (hm ▸ Finset.sum_eq_zero fun t _ ↦ Nat.sub_eq_zero_of_le (hall t))
      have hex_s : ∃ s : Fin n, ¬ (X s ⊆ X r) := by
        by_contra! hall
        have hle := Set.ncard_le_ncard (hTD.iUnion_eq_univ ▸ Set.iUnion_subset hall) (hbags r).1
        rw [Set.ncard_univ] at hle; omega
      let S : Finset (Fin n) := Finset.univ.filter (fun s ↦ ¬ (X s ⊆ X r))
      have hS_ne : S.Nonempty :=
        let ⟨s0, hs0⟩ := hex_s; ⟨s0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0⟩⟩
      obtain ⟨s, hsS, hs_min⟩ := S.exists_min_image (T.dist r) hS_ne
      have hs_not : ¬ (X s ⊆ X r) := (Finset.mem_filter.mp hsS).2
      have hsr_ne : r ≠ s := by rintro rfl; exact hs_not Set.Subset.rfl
      obtain ⟨p, _, hp_len⟩ := hTD.isTree.connected.exists_path_of_dist r s
      have hrev_len : p.reverse.length = T.dist r s := by simp [hp_len]
      have hpos_dist : 0 < T.dist r s := hTD.isTree.connected.pos_dist_of_ne hsr_ne
      cases hpr : p.reverse with
      | nil => simp [hpr] at hrev_len; omega
      | @cons _ u _ hsu q =>
        have hq_len : q.length + 1 = T.dist r s := by simpa [hpr] using hrev_len
        have hdist_u : T.dist r u < T.dist r s := by
          have hle := T.dist_le q.reverse; rw [Walk.length_reverse] at hle; omega
        have hu_sub : X u ⊆ X r := by
          by_contra hu_not
          have := hs_min u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_not⟩); omega
        have hu_lt : (X u).ncard < k + 1 := (Set.ncard_le_ncard hu_sub (hbags r).1).trans_lt hr
        obtain ⟨v, hvs, hvu⟩ := Set.not_subset.mp fun hsub ↦ hs_not (hsub.trans hu_sub)
        let X' : Fin n → Set V := fun t ↦ if t = u then insert v (X u) else X t
        have hTD' : G.IsTreeDecomposition T X' := by
          refine ⟨hTD.isTree, ?_, ?_, ?_⟩
          · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
            obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex x
            exact ⟨t, by
              by_cases htu : t = u; · subst htu; simp [X', ht]
              · simp [X', htu, ht]⟩
          · intro a b hab; obtain ⟨t, ha, hb⟩ := hTD.exists_bag_of_adj hab
            by_cases htu : t = u
            · subst htu; exact ⟨t, by simp [X', ha], by simp [X', hb]⟩
            · exact ⟨t, by simp [X', htu, ha], by simp [X', htu, hb]⟩
          · intro x; by_cases hxv : x = v
            · subst hxv
              have hset : {t : Fin n | x ∈ X' t} = insert u {t : Fin n | x ∈ X t} := by
                ext t; by_cases htu : t = u <;> simp [X', htu]
              change (T.induce {t : Fin n | x ∈ X' t}).Preconnected
              rw [hset]; exact preconnected_induce_insert_of_adj (hTD.preconnected_fiber x) hvs hsu
            · have hset : {t : Fin n | x ∈ X' t} = {t : Fin n | x ∈ X t} := by
                ext t; by_cases htu : t = u <;> simp [X', htu, hxv]
              change (T.induce {t : Fin n | x ∈ X' t}).Preconnected
              rw [hset]; exact hTD.preconnected_fiber x
        have hbags' : ∀ t : Fin n, (X' t).Finite ∧ (X' t).ncard ≤ k + 1 := fun t ↦ by
          by_cases htu : t = u
          · subst htu
            have hnc : (insert v (X t)).ncard = (X t).ncard + 1 :=
              Set.ncard_insert_of_notMem hvu (hbags t).1
            exact ⟨Set.toFinite _, by simp only [X', ↓reduceIte]; omega⟩
          · simp only [X', htu, ↓reduceIte]; exact hbags t
        have hnc : (X' u).ncard = (X u).ncard + 1 := by
          simpa [X'] using Set.ncard_insert_of_notMem hvu (hbags u).1
        have hm_drop : (∑ t : Fin n, (k + 1 - (X' t).ncard)) < m :=
          hm ▸ Finset.sum_lt_sum
            (fun t _ ↦ by
              by_cases htu : t = u
              · subst htu; rw [hnc]; omega
              · rw [show X' t = X t from ite_eq_right htu])
            ⟨u, Finset.mem_univ u, by rw [hnc]; omega⟩
        exact ih _ hm_drop X' ⟨hTD', hbags'⟩ rfl

private noncomputable def bodlaenderEdgeWeight {V I : Type*} (k : ℕ)
    (X : I → Set V) : Sym2 I → ℕ :=
  Sym2.lift ⟨fun s t ↦ if X s = X t then 1 else 2 * (k - (X s ∩ X t).ncard),
    fun s t ↦ by simp only [eq_comm, Set.inter_comm]⟩

@[simp]
private lemma bodlaenderEdgeWeight_mk {V I : Type*} (k : ℕ) (X : I → Set V) (s t : I) :
    bodlaenderEdgeWeight k X s(s, t) =
      if X s = X t then 1 else 2 * (k - (X s ∩ X t).ncard) := rfl

private lemma edge_weight_sum_comap_iso {V I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (k : ℕ) {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂}
    [DecidableRel T₁.Adj] [DecidableRel T₂.Adj] (e : T₁ ≃g T₂) (X₂ : I₂ → Set V) :
    (∑ a ∈ T₁.edgeFinset, bodlaenderEdgeWeight k (X₂ ∘ e) a) =
    ∑ b ∈ T₂.edgeFinset, bodlaenderEdgeWeight k X₂ b := by
  refine Finset.sum_bij (fun a _ ↦ Sym2.map e a) ?_
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h)
    ?_ (fun a _ ↦ by induction a using Sym2.ind with | _ s t => rfl)
  · intro a ha; induction a using Sym2.ind with | _ s t =>
      simp only [mem_edgeFinset, mem_edgeSet, Sym2.map_mk] at ha ⊢; exact e.map_rel_iff.mpr ha
  · intro b hb; induction b using Sym2.ind with | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet] at hb
      exact ⟨s(e.symm u, e.symm v),
        by simp [mem_edgeFinset, mem_edgeSet, e.symm.map_rel_iff.mpr hb], by simp⟩

private lemma bodlaender_equalize_reduce {V I : Type*} [Fintype I] {G : SimpleGraph V}
    {k : ℕ} {T₁ : SimpleGraph I} [DecidableRel T₁.Adj] {X₁ : I → Set V}
    (hTD₁ : G.IsTreeDecomposition T₁ X₁) (hbags₁ : ∀ z, (X₁ z).Finite ∧ (X₁ z).ncard = k + 1)
    {m : ℕ} (hm_lt : (∑ b ∈ T₁.edgeFinset, bodlaenderEdgeWeight k X₁ b) < m)
    (ih : ∀ m₁ < m, ∀ (n : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
      (X : Fin n → Set V), G.IsTreeDecomposition T X →
      (∀ t : Fin n, (X t).Finite ∧ (X t).ncard = k + 1) →
      (∑ e ∈ T.edgeFinset, bodlaenderEdgeWeight k X e) = m₁ →
      ∃ n' T' X', G.IsTreeDecomposition T' X' ∧
        (∀ t : Fin n', (X' t).Finite ∧ (X' t).ncard = k + 1) ∧
        ∀ {s t : Fin n'}, T'.Adj s t → (X' s ∩ X' t).ncard = k) :
    ∃ (n' : ℕ) (T' : SimpleGraph (Fin n')) (X' : Fin n' → Set V),
      G.IsTreeDecomposition T' X' ∧ (∀ t : Fin n', (X' t).Finite ∧ (X' t).ncard = k + 1) ∧
        ∀ {s t : Fin n'}, T'.Adj s t → (X' s ∩ X' t).ncard = k := by
  let n' := Fintype.card I; let e : Fin n' ≃ I := (Fintype.equivFin I).symm
  let T' : SimpleGraph (Fin n') := T₁.comap e; let iso : T' ≃g T₁ := ⟨e, Iff.rfl⟩
  refine ih _ ?_ n' T' (X₁ ∘ e) (hTD₁.comap_treeIso iso) (fun q ↦ hbags₁ (e q)) rfl
  change (∑ a ∈ T'.edgeFinset, bodlaenderEdgeWeight k (X₁ ∘ iso) a) < m
  rwa [edge_weight_sum_comap_iso k iso X₁]

private lemma bodlaender_equalizeInter {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    ∀ (m n : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (X : Fin n → Set V),
      G.IsTreeDecomposition T X → (∀ t : Fin n, (X t).Finite ∧ (X t).ncard = k + 1) →
      (∑ e ∈ T.edgeFinset, bodlaenderEdgeWeight k X e) = m →
      ∃ (n' : ℕ) (T' : SimpleGraph (Fin n')) (X' : Fin n' → Set V),
        G.IsTreeDecomposition T' X' ∧ (∀ t : Fin n', (X' t).Finite ∧ (X' t).ncard = k + 1) ∧
          ∀ {s t : Fin n'}, T'.Adj s t → (X' s ∩ X' t).ncard = k := by
  classical
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro n T _ X hTD hbags hm
    by_cases hdup : ∃ s t : Fin n, T.Adj s t ∧ X s = X t
    · obtain ⟨s, t, hadj, hXst⟩ := hdup
      let eqS := edgeSetoid s(s, t); let T₁ := T.contractEdge s(s, t)
      have hX_inv : ∀ a b : Fin n, eqS.r a b → X a = X b := fun a b hab ↦ by
        rcases edgeSetoid_rel_iff.mp hab with rfl | hpair
        · rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            [exact hXst; exact hXst.symm]
      let X₁ : Quotient eqS → Set V := Quotient.lift X hX_inv
      have hTD₁ : G.IsTreeDecomposition T₁ X₁ := by
        refine ⟨isTree_contractEdge_of_adj hTD.isTree hadj, ?_, ?_, ?_⟩
        · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          obtain ⟨q, hq⟩ := hTD.exists_mem_of_vertex v; exact ⟨contractProj s(s, t) q, hq⟩
        · intro u v huv; obtain ⟨q, hu, hv⟩ := hTD.exists_bag_of_adj huv
          exact ⟨contractProj s(s, t) q, hu, hv⟩
        · intro v ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
          obtain ⟨a, rfl⟩ := Quotient.exists_rep c₁; obtain ⟨b, rfl⟩ := Quotient.exists_rep c₂
          have hlift : ∀ {u w : {q : Fin n | v ∈ X q}}, (T.induce {q | v ∈ X q}).Walk u w →
              (T₁.induce {c : Quotient eqS | v ∈ X₁ c}).Reachable
                ⟨contractProj s(s, t) u.1, u.2⟩ ⟨contractProj s(s, t) w.1, w.2⟩ := by
            intro u w q; induction q with
            | nil => exact .refl _
            | @cons x y _ hxy _ ihq =>
              by_cases heq : contractProj s(s, t) x.1 = contractProj s(s, t) y.1
              · exact (Subtype.ext heq : (⟨contractProj s(s, t) x.1, x.2⟩ :
                  {c | v ∈ X₁ c}) = ⟨contractProj s(s, t) y.1, y.2⟩) ▸ ihq
              · exact (Adj.reachable (G := T₁.induce _)
                  (contractEdge_adj_iff.mpr ⟨heq, x.1, y.1, hxy, rfl, rfl⟩)).trans ihq
          exact hlift (hTD.preconnected_fiber v ⟨a, hc₁⟩ ⟨b, hc₂⟩).some
      have hbags₁ : ∀ c, (X₁ c).Finite ∧ (X₁ c).ncard = k + 1 := fun c ↦ by
        obtain ⟨a, rfl⟩ := Quotient.exists_rep c; exact hbags a
      have hm_lt : (∑ b ∈ T₁.edgeFinset, bodlaenderEdgeWeight k X₁ b) < m := by
        have hdisj := neighborSet_inter_empty_of_isTree hTD.isTree hadj
        have he_mem : s(s, t) ∈ T.edgeFinset := mem_edgeFinset.mpr (T.mem_edgeSet.mpr hadj)
        have hbij : (∑ b ∈ T₁.edgeFinset, bodlaenderEdgeWeight k X₁ b) =
            ∑ a ∈ T.edgeFinset.erase s(s, t), bodlaenderEdgeWeight k X a := by
          refine (Finset.sum_bij (fun a _ ↦ Sym2.map (contractProj s(s, t)) a) ?_ ?_ ?_ ?_).symm
          · intro a ha; induction a using Sym2.ind with | _ u v =>
              simp only [Finset.mem_erase, mem_edgeFinset, mem_edgeSet] at ha ⊢
              exact contractEdge_adj_iff.mpr
                ⟨fun h ↦ ha.1 ((contractProj_eq_iff.mp h).resolve_left ha.2.ne),
                  u, v, ha.2, rfl, rfl⟩
          · intro a₁ ha₁ a₂ ha₂ heq
            induction a₁ using Sym2.ind with | _ u₁ v₁ =>
              induction a₂ using Sym2.ind with | _ u₂ v₂ =>
                simp only [Finset.mem_erase, mem_edgeFinset, mem_edgeSet] at ha₁ ha₂
                rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq
                have hpair : ∀ {a b c d : Fin n}, T.Adj a b → s(a, b) ≠ s(s, t) → T.Adj c d →
                    contractProj s(s, t) a = contractProj s(s, t) c →
                    contractProj s(s, t) b = contractProj s(s, t) d → s(a, b) = s(c, d) := by
                  intro a b c d hab habe hcd hac hbd
                  rcases contractProj_eq_iff.mp hac with rfl | hac_e
                  · rcases contractProj_eq_iff.mp hbd with rfl | hbd_e; · rfl
                    exact False.elim <| Set.notMem_empty a <| hdisj ▸ by
                      rcases Sym2.eq_iff.mp hbd_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                        [exact ⟨hab.symm, hcd.symm⟩; exact ⟨hcd.symm, hab.symm⟩]
                  · rcases contractProj_eq_iff.mp hbd with rfl | hbd_e
                    · exact False.elim <| Set.notMem_empty b <| hdisj ▸ by
                        rcases Sym2.eq_iff.mp hac_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                          [exact ⟨hab, hcd⟩; exact ⟨hcd, hab⟩]
                    · rcases Sym2.eq_iff.mp hac_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                        rcases Sym2.eq_iff.mp hbd_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                        first | exact (hab.ne rfl).elim | exact (habe rfl).elim |
                          exact (habe Sym2.eq_swap).elim
                rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
                · exact hpair ha₁.2 ha₁.1 ha₂.2 hx hy
                · exact (hpair ha₁.2 ha₁.1 ha₂.2.symm hx hy).trans Sym2.eq_swap
          · intro b hb; induction b using Sym2.ind with | _ c₁ c₂ =>
              simp only [mem_edgeFinset, mem_edgeSet] at hb
              obtain ⟨hcne, x, y, hxy, rfl, rfl⟩ := contractEdge_adj_iff.mp hb
              exact ⟨s(x, y), Finset.mem_erase.mpr
                ⟨fun h ↦ hcne (contractProj_eq_iff.mpr (.inr h)), mem_edgeFinset.mpr hxy⟩, rfl⟩
          · intro a _; induction a using Sym2.ind with | _ u v => rfl
        have hm_split := Finset.add_sum_erase T.edgeFinset (bodlaenderEdgeWeight k X) he_mem
        have hwt_st : bodlaenderEdgeWeight k X s(s, t) = 1 := by simp [hXst]
        omega
      exact bodlaender_equalize_reduce hTD₁ hbags₁ hm_lt ih
    · by_cases hlt : ∃ s t : Fin n, T.Adj s t ∧ (X s ∩ X t).ncard < k
      · obtain ⟨s, t, hadj, hlt_st⟩ := hlt
        have hXne : X s ≠ X t := fun h ↦ hdup ⟨s, t, hadj, h⟩
        obtain ⟨B, hB_fin, hB_card, hBs_ne, hBs_card, hBt_ne, hBt_card, h_inter_sub,
            h_sub_union⟩ :=
          exists_interp_bag (hbags s).1 (hbags s).2 (hbags t).1 (hbags t).2 hXne hlt_st
        let T₁ := T.subdivideEdge s(s, t)
        let X₁ : Fin n ⊕ Unit → Set V | .inl q => X q | .inr () => B
        have hTD₁ : G.IsTreeDecomposition T₁ X₁ := by
          refine ⟨isTree_subdivideEdge_of_adj hTD.isTree hadj, ?_, ?_, ?_⟩
          · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
            obtain ⟨q, hq⟩ := hTD.exists_mem_of_vertex x; exact ⟨.inl q, hq⟩
          · intro x y hxy; obtain ⟨q, hx, hy⟩ := hTD.exists_bag_of_adj hxy; exact ⟨.inl q, hx, hy⟩
          · intro x
            let F := {q : Fin n | x ∈ X q}; let F₁ := {z : Fin n ⊕ Unit | x ∈ X₁ z}
            have hwalk : ∀ {a₀ b₀ : F}, (T.induce F).Walk a₀ b₀ →
                (x ∈ B ∨ ¬ (x ∈ X s ∧ x ∈ X t)) →
                (T₁.induce F₁).Reachable ⟨.inl a₀.1, a₀.2⟩ ⟨.inl b₀.1, b₀.2⟩ := by
              intro a₀ b₀ p hp; induction p with
              | nil => exact .refl _
              | @cons u₁ u₂ _ hu _ ihp =>
                refine .trans ?_ ihp
                by_cases he : s(u₁.1, u₂.1) = s(s, t)
                · have hxB : x ∈ B := hp.elim id fun hnot ↦ False.elim <| by
                    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                      [exact hnot ⟨u₁.2, u₂.2⟩; exact hnot ⟨u₂.2, u₁.2⟩]
                  exact (Adj.reachable (show (T₁.induce F₁).Adj ⟨.inl u₁.1, u₁.2⟩ ⟨.inr (), hxB⟩
                    from (subdivideEdge_adj_inl_inr T s(s, t) u₁.1 ()).mpr
                      (he ▸ Sym2.mem_mk_left u₁.1 u₂.1))).trans
                    (Adj.reachable (show (T₁.induce F₁).Adj ⟨.inr (), hxB⟩ ⟨.inl u₂.1, u₂.2⟩
                      from (subdivideEdge_adj_inr_inl T s(s, t) () u₂.1).mpr
                        (he ▸ Sym2.mem_mk_right u₁.1 u₂.1)))
                · exact Adj.reachable (show (T₁.induce F₁).Adj ⟨.inl u₁.1, u₁.2⟩
                    ⟨.inl u₂.1, u₂.2⟩ from
                    (subdivideEdge_adj_inl_inl T s(s, t) u₁.1 u₂.1).mpr ⟨hu, he⟩)
            by_cases hxB : x ∈ B
            · have hq₀ : ∃ q : F, (T₁.induce F₁).Adj ⟨.inl q.1, q.2⟩ ⟨.inr (), hxB⟩ := by
                rcases h_sub_union hxB with hxs | hxt
                · exact ⟨⟨s, hxs⟩, (subdivideEdge_adj_inl_inr T s(s, t) s ()).mpr
                    (Sym2.mem_mk_left s t)⟩
                · exact ⟨⟨t, hxt⟩, (subdivideEdge_adj_inl_inr T s(s, t) t ()).mpr
                    (Sym2.mem_mk_right s t)⟩
              obtain ⟨q₀, hq₀⟩ := hq₀
              have to_mid : ∀ z : F₁, (T₁.induce F₁).Reachable ⟨.inr (), hxB⟩ z := by
                rintro ⟨a | ⟨⟩, ha⟩
                · exact hq₀.symm.reachable.trans
                    (hwalk (hTD.preconnected_fiber x q₀ ⟨a, ha⟩).some (.inl hxB))
                · exact .refl _
              exact fun a b ↦ (to_mid a).symm.trans (to_mid b)
            · rintro ⟨a | ⟨⟩, ha⟩ ⟨b | ⟨⟩, hb⟩ <;>
                [exact hwalk (hTD.preconnected_fiber x ⟨a, ha⟩ ⟨b, hb⟩).some
                  (.inr fun h ↦ hxB (h_inter_sub h));
                 exact (hxB hb).elim; exact (hxB ha).elim; exact (hxB ha).elim]
        have hbags₁ : ∀ z, (X₁ z).Finite ∧ (X₁ z).ncard = k + 1 := fun
          | .inl a => hbags a | .inr () => ⟨hB_fin, hB_card⟩
        have hm_lt : (∑ b ∈ T₁.edgeFinset, bodlaenderEdgeWeight k X₁ b) < m := by
          have hwt_s : bodlaenderEdgeWeight k X₁ s(Sum.inl s, Sum.inr ()) = 0 := by
            rw [bodlaenderEdgeWeight_mk]; change (if X s = B then 1 else _) = 0
            rw [ite_eq_right hBs_ne, hBs_card, Nat.sub_self, mul_zero]
          have hwt_t : bodlaenderEdgeWeight k X₁ s(Sum.inl t, Sum.inr ()) =
              2 * (k - ((X s ∩ X t).ncard + 1)) := by
            rw [bodlaenderEdgeWeight_mk]; change (if X t = B then 1 else _) = _
            rw [ite_eq_right hBt_ne.symm, Set.inter_comm, hBt_card]
          let e₁ := s(Sum.inl s, Sum.inr ()); let e₂ := s(Sum.inl t, Sum.inr ())
          have he₁_mem : e₁ ∈ T₁.edgeFinset := mem_edgeFinset.mpr
            ((subdivideEdge_adj_inl_inr T s(s, t) s ()).mpr (Sym2.mem_mk_left s t))
          have he₂_ne : e₂ ≠ e₁ := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨hts, _⟩ | ⟨h1, _⟩
            · exact hadj.ne (Sum.inl.inj hts).symm
            · cases h1
          have he₂_mem : e₂ ∈ T₁.edgeFinset.erase e₁ := Finset.mem_erase.mpr
            ⟨he₂_ne, mem_edgeFinset.mpr
              ((subdivideEdge_adj_inl_inr T s(s, t) t ()).mpr (Sym2.mem_mk_right s t))⟩
          have hbij : (∑ b ∈ (T₁.edgeFinset.erase e₁).erase e₂, bodlaenderEdgeWeight k X₁ b) =
              ∑ a ∈ T.edgeFinset.erase s(s, t), bodlaenderEdgeWeight k X a := by
            refine (Finset.sum_bij (fun a _ ↦ Sym2.map Sum.inl a) ?_
              (fun _ _ _ _ h ↦ Sym2.map.injective Sum.inl_injective h) ?_
              (fun a _ ↦ by induction a using Sym2.ind with | _ u v => rfl)).symm
            · intro a ha; induction a using Sym2.ind with | _ u v =>
                simp only [Finset.mem_erase, mem_edgeFinset, mem_edgeSet] at ha ⊢
                refine ⟨fun h ↦ ?_, fun h ↦ ?_,
                    (subdivideEdge_adj_inl_inl T s(s, t) u v).mpr ⟨ha.2, ha.1⟩⟩ <;>
                  · rw [Sym2.map_mk, Sym2.eq_iff] at h
                    rcases h with ⟨_, h1⟩ | ⟨h1, _⟩ <;> cases h1
            · intro b hb; induction b using Sym2.ind with | _ x y =>
                simp only [Finset.mem_erase, mem_edgeFinset, mem_edgeSet] at hb
                rcases x with u | ⟨⟩ <;> rcases y with v | ⟨⟩
                · obtain ⟨huv, hne⟩ := (subdivideEdge_adj_inl_inl T s(s, t) u v).mp hb.2.2
                  exact ⟨s(u, v), Finset.mem_erase.mpr ⟨hne, mem_edgeFinset.mpr huv⟩, rfl⟩
                · rcases Sym2.mem_iff.mp
                      ((subdivideEdge_adj_inl_inr T s(s, t) u ()).mp hb.2.2) with rfl | rfl <;>
                    [exact (hb.2.1 rfl).elim; exact (hb.1 rfl).elim]
                · rcases Sym2.mem_iff.mp
                      ((subdivideEdge_adj_inr_inl T s(s, t) () v).mp hb.2.2) with rfl | rfl <;>
                    [exact (hb.2.1 Sym2.eq_swap).elim; exact (hb.1 Sym2.eq_swap).elim]
                · exact ((subdivideEdge_adj_inr_inr T s(s, t) () ()) hb.2.2).elim
          have hT₁_sum := Finset.add_sum_erase T₁.edgeFinset (bodlaenderEdgeWeight k X₁) he₁_mem
          have hT₁_sum2 := Finset.add_sum_erase _ (bodlaenderEdgeWeight k X₁) he₂_mem
          have hT_sum := Finset.add_sum_erase T.edgeFinset (bodlaenderEdgeWeight k X)
            (mem_edgeFinset.mpr (T.mem_edgeSet.mpr hadj))
          have hX_ne_st : bodlaenderEdgeWeight k X s(s, t) = 2 * (k - (X s ∩ X t).ncard) := by
            simp [hXne]
          change (∑ b ∈ T₁.edgeFinset, bodlaenderEdgeWeight k X₁ b) < m
          rw [← hT₁_sum, ← hT₁_sum2, hbij]
          change bodlaenderEdgeWeight k X₁ e₁ + (bodlaenderEdgeWeight k X₁ e₂ + _) < m
          rw [← hm, ← hT_sum, hX_ne_st, hwt_s, hwt_t]; omega
        exact bodlaender_equalize_reduce hTD₁ hbags₁ hm_lt ih
      · exact ⟨n, T, X, hTD, hbags, fun {s t} hadj ↦ inter_ncard_eq_of_ne (hbags s).1
          (hbags s).2 (hbags t).1 (hbags t).2 (fun h ↦ hdup ⟨s, t, hadj, h⟩)
          (fun h ↦ hlt ⟨s, t, hadj, h⟩)⟩

/-- **Bodlaender's Lemma (`lem:bodlaender8`)**: if a finite graph `G` has treewidth at most `k` and
at least `k + 1` vertices, then `G` admits a tree decomposition `(T, X)` over a finite tree `T`
such that every bag has cardinality `k + 1` and every adjacent pair of bags intersects in `k`
vertices. -/
theorem exists_treeDecomposition_card_eq_of_treewidth_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (htw : G.HasTreewidthLe k) (hcard : k + 1 ≤ Nat.card V) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
      G.IsTreeDecomposition T X ∧ (∀ t : Fin n, (X t).Finite ∧ (X t).ncard = k + 1) ∧
        ∀ {s t : Fin n}, T.Adj s t → (X s ∩ X t).ncard = k := by
  classical
  obtain ⟨n, T, X, hTDW⟩ := htw
  obtain ⟨X₁, hTD₁, hbags₁⟩ :=
    bodlaender_growBags hcard (∑ t : Fin n, (k + 1 - (X t).ncard)) X hTDW rfl
  exact bodlaender_equalizeInter _ n T X₁ hTD₁ hbags₁ rfl

end BodlaenderTreewidth

section BodlaenderPathwidth

private lemma bodlaender_growBags_path {V : Type*} [Finite V] {G : SimpleGraph V} {k m : ℕ}
    (hcard : k + 1 ≤ Nat.card V) (X : Fin m → Set V)
    (hPDW : G.IsPathDecompositionOfWidthLe X k) :
    ∃ X' : Fin m → Set V, G.IsPathDecomposition X' ∧
      ∀ i : Fin m, (X' i).Finite ∧ (X' i).ncard = k + 1 := by
  obtain ⟨X', hTD', hbags'⟩ := bodlaender_growBags hcard
    (∑ t : Fin m, (k + 1 - (X t).ncard)) X
    (isPathDecompositionOfWidthLe_iff_isTreeDecompositionOfWidthLe_pathGraph.mp hPDW) rfl
  exact ⟨X', isPathDecomposition_iff_isTreeDecomposition_pathGraph.mpr hTD', hbags'⟩

private noncomputable def bodlaenderPathWeight {V : Type*} (k : ℕ) :
    ∀ {m : ℕ}, (Fin m → Set V) → Fin (m - 1) → ℕ
  | 0, _, i => Fin.elim0 i
  | _ + 1, X, i =>
    if X i.castSucc = X i.succ then 1 else 2 * (k - (X i.castSucc ∩ X i.succ).ncard)

private lemma bodlaender_equalizeInter_path {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    ∀ (d m : ℕ) (X : Fin m → Set V),
      G.IsPathDecomposition X → (∀ i : Fin m, (X i).Finite ∧ (X i).ncard = k + 1) →
      (∑ i : Fin (m - 1), bodlaenderPathWeight k X i) = d →
      ∃ (m' : ℕ) (X' : Fin m' → Set V),
        G.IsPathDecomposition X' ∧ (∀ i : Fin m', (X' i).Finite ∧ (X' i).ncard = k + 1) ∧
          ∀ {i j : Fin m'}, (pathGraph m').Adj i j → (X' i ∩ X' j).ncard = k := by
  classical
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro m X hPD hbags hd
    by_cases hm1 : m ≤ 1
    · refine ⟨m, X, hPD, hbags, fun {a b} hab ↦ ?_⟩
      rcases pathGraph_adj.mp hab with h | h <;> omega
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
      by_cases hdup : ∃ i : Fin (n + 1), X i.castSucc = X i.succ
      · obtain ⟨i, hXeq⟩ := hdup
        let X' : Fin (n + 1) → Set V := X ∘ i.succ.succAbove
        have hcov : ∀ q : Fin (n + 2), ∃ j : Fin (n + 1), X q = X' j := fun q ↦
          if hq : q = i.succ then ⟨i, by simp [X', hq, hXeq]⟩
          else let ⟨j, hj⟩ := Fin.exists_succAbove_eq hq; ⟨j, hj ▸ rfl⟩
        have hPD' : G.IsPathDecomposition X' := by
          refine ⟨Nat.succ_pos _, ?_, ?_, ?_⟩
          · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
            obtain ⟨q, hq⟩ := hPD.exists_mem_of_vertex v
            obtain ⟨j, hj⟩ := hcov q; exact ⟨j, hj ▸ hq⟩
          · intro u v huv; obtain ⟨q, hu, hv⟩ := hPD.exists_bag_of_adj huv
            obtain ⟨j, hj⟩ := hcov q; exact ⟨j, hj ▸ hu, hj ▸ hv⟩
          · exact fun a b c hab hbc ↦ hPD.inter_subset_of_le
              (Fin.succAbove_le_succAbove_iff.mpr hab) (Fin.succAbove_le_succAbove_iff.mpr hbc)
        have hbags' : ∀ j : Fin (n + 1), (X' j).Finite ∧ (X' j).ncard = k + 1 := fun _ ↦ hbags _
        have hd_drop : (∑ a : Fin ((n + 1) - 1), bodlaenderPathWeight k X' a) < d := by
          have hwt_i : bodlaenderPathWeight k X i = 1 := by simp [bodlaenderPathWeight, hXeq]
          cases n with
          | zero => rw [← hd, Fin.sum_univ_succAbove (bodlaenderPathWeight k X) i, hwt_i]; simp
          | succ r =>
            have hwt_eq : ∀ a : Fin (r + 1),
                bodlaenderPathWeight k X' a = bodlaenderPathWeight k X (i.succAbove a) := by
              intro a
              have hL : X' a.castSucc = X (i.succAbove a).castSucc := by
                by_cases hae : a.1 = i.1
                · have hc1 : i.succ.succAbove a.castSucc = i.castSucc := by
                    apply Fin.ext; dsimp [Fin.succAbove]; split_ifs <;>
                      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
                  have hc2 : (i.succAbove a).castSucc = i.succ := by
                    apply Fin.ext; dsimp [Fin.succAbove]; split_ifs <;>
                      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
                  dsimp [X']; rw [hc1, hc2, hXeq]
                · dsimp [X']; congr 1; apply Fin.ext; dsimp [Fin.succAbove]; split_ifs <;>
                    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
              have hR : X' a.succ = X (i.succAbove a).succ := by
                change X (i.succ.succAbove a.succ) = X (i.succAbove a).succ
                rw [Fin.succ_succAbove_succ]
              dsimp [bodlaenderPathWeight]; simp only [hL, hR]
            have hd' : (∑ j : Fin (r + 2), bodlaenderPathWeight k X j) = d := hd
            have hsum_d : d = 1 + ∑ a : Fin (r + 1), bodlaenderPathWeight k X (i.succAbove a) := by
              rw [← hd', Fin.sum_univ_succAbove (bodlaenderPathWeight k X) i, hwt_i]
            change (∑ a : Fin (r + 1), bodlaenderPathWeight k X' a) < d
            simp_rw [hwt_eq]; omega
        exact ih _ hd_drop (n + 1) X' hPD' hbags' rfl
      · by_cases hlt : ∃ i : Fin (n + 1), (X i.castSucc ∩ X i.succ).ncard < k
        · obtain ⟨i, hlt_i⟩ := hlt
          let s := i.castSucc; let t := i.succ
          have hlt_st : (X s ∩ X t).ncard < k := hlt_i
          have hXne : X s ≠ X t := fun h ↦ hdup ⟨i, h⟩
          obtain ⟨B, hB_fin, hB_card, hBs_ne, hBs_card, hBt_ne, hBt_card, h_inter_sub,
              h_sub_union⟩ :=
            exists_interp_bag (hbags s).1 (hbags s).2 (hbags t).1 (hbags t).2 hXne hlt_st
          let p : Fin (n + 3) := i.succ.castSucc
          let X' : Fin (n + 3) → Set V := p.insertNth B X
          have hPD' : G.IsPathDecomposition X' := by
            refine ⟨Nat.succ_pos _, ?_, ?_, ?_⟩
            · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
              obtain ⟨q, hq⟩ := hPD.exists_mem_of_vertex x
              exact ⟨p.succAbove q, by simpa [X', Fin.insertNth_apply_succAbove] using hq⟩
            · intro u v huv; obtain ⟨q, hu, hv⟩ := hPD.exists_bag_of_adj huv
              exact ⟨p.succAbove q, by simpa [X', Fin.insertNth_apply_succAbove] using hu,
                by simpa [X', Fin.insertNth_apply_succAbove] using hv⟩
            · intro j₁ j₂ j₃ hj₁₂ hj₂₃ x ⟨hx₁, hx₃⟩
              have aux : ∀ j : Fin (n + 3), j = p ∨ ∃ q : Fin (n + 2), p.succAbove q = j :=
                fun j ↦ (em (j = p)).imp id Fin.exists_succAbove_eq
              have hst : s ≤ t := Fin.le_def.mpr (by dsimp [s, t]; omega)
              have hle_s : ∀ {q}, p.succAbove q ≤ p → q ≤ s := fun {q} hq ↦ by
                have h := (Fin.succAbove_lt_iff_castSucc_lt p q).mp
                  (lt_of_le_of_ne hq (Fin.succAbove_ne _ _))
                rw [Fin.lt_def] at h; rw [Fin.le_def]; dsimp [s, p] at *; omega
              have hge_t : ∀ {q}, p ≤ p.succAbove q → t ≤ q := fun {q} hq ↦ by
                have h := (Fin.lt_succAbove_iff_le_castSucc p q).mp
                  (lt_of_le_of_ne hq (Fin.succAbove_ne _ _).symm)
                rw [Fin.le_def] at h ⊢; dsimp [t, p] at *; omega
              rcases aux j₂ with rfl | ⟨q₂, rfl⟩
              · rcases aux j₁ with rfl | ⟨q₁, rfl⟩; · exact hx₁
                rcases aux j₃ with rfl | ⟨q₃, rfl⟩; · exact hx₃
                simp only [X', Fin.insertNth_apply_succAbove] at hx₁ hx₃
                simp only [X', Fin.insertNth_apply_same]
                exact h_inter_sub
                  ⟨hPD.inter_subset_of_le (hle_s hj₁₂) (hst.trans (hge_t hj₂₃)) ⟨hx₁, hx₃⟩,
                   hPD.inter_subset_of_le ((hle_s hj₁₂).trans hst) (hge_t hj₂₃) ⟨hx₁, hx₃⟩⟩
              · have hleft : ∃ a₁ : Fin (n + 2), a₁ ≤ q₂ ∧ x ∈ X a₁ := by
                  rcases aux j₁ with rfl | ⟨q₁, rfl⟩
                  · simp only [X', Fin.insertNth_apply_same] at hx₁
                    rcases h_sub_union hx₁ with hxs | hxt
                    exacts [⟨s, hst.trans (hge_t hj₁₂), hxs⟩, ⟨t, hge_t hj₁₂, hxt⟩]
                  · simp only [X', Fin.insertNth_apply_succAbove] at hx₁
                    exact ⟨q₁, Fin.succAbove_le_succAbove_iff.mp hj₁₂, hx₁⟩
                have hright : ∃ a₃ : Fin (n + 2), q₂ ≤ a₃ ∧ x ∈ X a₃ := by
                  rcases aux j₃ with rfl | ⟨q₃, rfl⟩
                  · simp only [X', Fin.insertNth_apply_same] at hx₃
                    rcases h_sub_union hx₃ with hxs | hxt
                    exacts [⟨s, hle_s hj₂₃, hxs⟩, ⟨t, (hle_s hj₂₃).trans hst, hxt⟩]
                  · simp only [X', Fin.insertNth_apply_succAbove] at hx₃
                    exact ⟨q₃, Fin.succAbove_le_succAbove_iff.mp hj₂₃, hx₃⟩
                obtain ⟨a₁, ha₁, hxa₁⟩ := hleft; obtain ⟨a₃, ha₃, hxa₃⟩ := hright
                simp only [X', Fin.insertNth_apply_succAbove]
                exact hPD.inter_subset_of_le ha₁ ha₃ ⟨hxa₁, hxa₃⟩
          have hbags' : ∀ j : Fin (n + 3), (X' j).Finite ∧ (X' j).ncard = k + 1 := fun j ↦ by
            rcases em (j = p) with rfl | hj
            · simpa [X'] using ⟨hB_fin, hB_card⟩
            · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hj
              simpa [X', Fin.insertNth_apply_succAbove] using hbags q
          have hd_drop : (∑ a : Fin ((n + 3) - 1), bodlaenderPathWeight k X' a) < d := by
            have hwt_0 : bodlaenderPathWeight k X' i.castSucc = 0 := by
              have hL0 : X' i.castSucc.castSucc = X s := by
                have hc : i.castSucc.castSucc = p.succAbove s := (Fin.succAbove_of_castSucc_lt p s
                  (by rw [Fin.lt_def]; dsimp [s, p]; omega)).symm
                simp only [X', hc, Fin.insertNth_apply_succAbove]
              have hR0 : X' i.castSucc.succ = B := by change X' p = B; simp [X']
              dsimp [bodlaenderPathWeight]
              simp only [hL0, hR0, ite_eq_right hBs_ne, hBs_card, Nat.sub_self, mul_zero]
            have hwt_1 : bodlaenderPathWeight k X' i.succ = 2 * (k - ((X s ∩ X t).ncard + 1)) := by
              have hL1 : X' i.succ.castSucc = B := by change X' p = B; simp [X']
              have hR1 : X' i.succ.succ = X t := by
                have hc : i.succ.succ = p.succAbove t :=
                  (Fin.succAbove_of_le_castSucc p t (Fin.le_def.mpr le_rfl)).symm
                simp only [X', hc, Fin.insertNth_apply_succAbove]
              change (if X' i.succ.castSucc = X' i.succ.succ then 1 else _) = _
              rw [hL1, hR1, ite_eq_right hBt_ne, hBt_card]
            have hwt_rest : ∀ b : Fin n,
                bodlaenderPathWeight k X' (i.castSucc.succAbove (i.succAbove b)) =
                  bodlaenderPathWeight k X (i.succAbove b) := fun b ↦ by
              let c := i.castSucc.succAbove (i.succAbove b); let q := i.succAbove b
              have hcL : c.castSucc = p.succAbove q.castSucc := by
                apply Fin.ext; dsimp [c, q, p, Fin.succAbove]; split_ifs <;>
                  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
              have hcR : c.succ = p.succAbove q.succ := by
                apply Fin.ext; dsimp [c, q, p, Fin.succAbove]; split_ifs <;>
                  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
              change (if X' c.castSucc = X' c.succ then 1
                else 2 * (k - (X' c.castSucc ∩ X' c.succ).ncard)) =
                if X q.castSucc = X q.succ then 1 else 2 * (k - (X q.castSucc ∩ X q.succ).ncard)
              simp only [X', hcL, hcR, Fin.insertNth_apply_succAbove]
            have hsum_new : (∑ a : Fin ((n + 3) - 1), bodlaenderPathWeight k X' a) =
                0 + (2 * (k - ((X s ∩ X t).ncard + 1)) +
                  ∑ b : Fin n, bodlaenderPathWeight k X (i.succAbove b)) := by
              change (∑ a : Fin (n + 2), bodlaenderPathWeight k X' a) = _
              rw [Fin.sum_univ_succAbove (bodlaenderPathWeight k X') i.castSucc,
                Fin.sum_univ_succAbove
                  (fun a ↦ bodlaenderPathWeight k X' (i.castSucc.succAbove a)) i,
                Fin.succAbove_castSucc_self]
              simp_rw [hwt_0, hwt_1, hwt_rest]
            have hsum_old : bodlaenderPathWeight k X i +
                ∑ b : Fin n, bodlaenderPathWeight k X (i.succAbove b) = d := by
              rw [← Fin.sum_univ_succAbove (bodlaenderPathWeight k X) i]; exact hd
            have hwt_orig : bodlaenderPathWeight k X i = 2 * (k - (X s ∩ X t).ncard) := by
              dsimp [bodlaenderPathWeight]; rw [ite_eq_right hXne]
            omega
          exact ih _ hd_drop (n + 3) X' hPD' hbags' rfl
        · refine ⟨n + 2, X, hPD, hbags, fun {a b} hab ↦ ?_⟩
          rcases pathGraph_adj.mp hab with hab_s | hba_s
          · have hb_lt := b.isLt; let i : Fin (n + 1) := ⟨a.1, by omega⟩
            rw [show a = i.castSucc from rfl, show b = i.succ from Fin.ext hab_s.symm]
            exact inter_ncard_eq_of_ne (hbags _).1 (hbags _).2 (hbags _).1 (hbags _).2
              (fun h ↦ hdup ⟨i, h⟩) (fun h ↦ hlt ⟨i, h⟩)
          · have ha_lt := a.isLt; let i : Fin (n + 1) := ⟨b.1, by omega⟩
            rw [show a = i.succ from Fin.ext hba_s.symm, show b = i.castSucc from rfl,
              Set.inter_comm]
            exact inter_ncard_eq_of_ne (hbags _).1 (hbags _).2 (hbags _).1 (hbags _).2
              (fun h ↦ hdup ⟨i, h⟩) (fun h ↦ hlt ⟨i, h⟩)

/-- **Bodlaender's Lemma for Pathwidth (`lem:bodlaender8pw`)**: if a finite graph `G` has
pathwidth at most `k` and at least `k + 1` vertices, then `G` admits a path decomposition
`X : Fin m → Set V` such that every bag has cardinality `k + 1` and every pair of adjacent bags
intersects in `k` vertices. -/
theorem exists_pathDecomposition_card_eq_of_pathwidth_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hpw : G.HasPathwidthLe k) (hcard : k + 1 ≤ Nat.card V) :
    ∃ (m : ℕ) (X : Fin m → Set V),
      G.IsPathDecomposition X ∧ (∀ i : Fin m, (X i).Finite ∧ (X i).ncard = k + 1) ∧
        ∀ {i j : Fin m}, (pathGraph m).Adj i j → (X i ∩ X j).ncard = k := by
  obtain ⟨m, X, hPDW⟩ := hpw
  obtain ⟨X₁, hPD₁, hbags₁⟩ := bodlaender_growBags_path hcard X hPDW
  exact bodlaender_equalizeInter_path _ m X₁ hPD₁ hbags₁ rfl

end BodlaenderPathwidth

section BoundedTreewidthLasserrePlus

private lemma eqvGen_ne_imp {α : Type*} {r : α → α → Prop} {P : α → Prop}
    (hr : ∀ a b, r a b → P a ∧ P b) {a b : α} (h : Relation.EqvGen r a b) (hne : a ≠ b) :
    P a ∧ P b := by
  induction h with
  | rel _ _ hrel => exact hr _ _ hrel
  | refl _ => exact (hne rfl).elim
  | symm _ _ _ ih => exact ⟨(ih hne.symm).2, (ih hne.symm).1⟩
  | @trans x y z _ _ ih1 ih2 =>
    by_cases h1 : x = y; · subst h1; exact ih2 hne
    by_cases h2 : y = z; · subst h2; exact ih1 hne
    exact ⟨(ih1 h1).1, (ih2 h2).2⟩

private lemma seriesSetoid_ne_imp {k l m : ℕ} {F₁ : BilabelledGraph k l}
    {F₂ : BilabelledGraph l m} {a b : F₁.Vertex ⊕ F₂.Vertex}
    (h : (BilabelledGraph.seriesSetoid F₁ F₂).r a b) (hne : a ≠ b) :
    (∃ u ∈ Set.range F₁.outLabel, a = .inl u) ∨
    (∃ v ∈ Set.range F₂.inLabel, a = .inr v) := by
  refine (eqvGen_ne_imp (P := fun x ↦
      (∃ u ∈ Set.range F₁.outLabel, x = .inl u) ∨
      (∃ v ∈ Set.range F₂.inLabel, x = .inr v)) ?_ h hne).1
  rintro x y ⟨i, rfl, rfl⟩
  exact ⟨.inl ⟨_, ⟨i, rfl⟩, rfl⟩, .inr ⟨_, ⟨i, rfl⟩, rfl⟩⟩

private lemma parallelSetoid_ne_imp {k l : ℕ} {F₁ F₂ : BilabelledGraph k l}
    {a b : F₁.Vertex ⊕ F₂.Vertex}
    (h : (BilabelledGraph.parallelSetoid F₁ F₂).r a b) (hne : a ≠ b) :
    (∃ u ∈ Set.range F₁.inLabel ∪ Set.range F₁.outLabel, a = .inl u) ∨
    (∃ v ∈ Set.range F₂.inLabel ∪ Set.range F₂.outLabel, a = .inr v) := by
  refine (eqvGen_ne_imp (P := fun x ↦
      (∃ u ∈ Set.range F₁.inLabel ∪ Set.range F₁.outLabel, x = .inl u) ∨
      (∃ v ∈ Set.range F₂.inLabel ∪ Set.range F₂.outLabel, x = .inr v)) ?_ h hne).1
  rintro x y (⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩)
  · exact ⟨.inl ⟨_, .inl ⟨i, rfl⟩, rfl⟩, .inr ⟨_, .inl ⟨i, rfl⟩, rfl⟩⟩
  · exact ⟨.inl ⟨_, .inr ⟨j, rfl⟩, rfl⟩, .inr ⟨_, .inr ⟨j, rfl⟩, rfl⟩⟩

private lemma ncard_range_fin_le {α : Type*} {t : ℕ} (f : Fin t → α) :
    (Set.range f).Finite ∧ (Set.range f).ncard ≤ t :=
  ⟨Set.finite_range f,
    by rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans (by simp)⟩

private lemma preconnected_fiber_side {V W : Type*} {n : ℕ} {T : SimpleGraph (Fin n)}
    {X : Fin n → Set V} (hfib : ∀ v : V, (T.induce {z | v ∈ X z}).Preconnected)
    (π : V → W) (w : W)
    (hbridge : ∀ ⦃z₁ z₂ : Fin n⦄ ⦃v₁ v₂ : V⦄, v₁ ∈ X z₁ → π v₁ = w → v₂ ∈ X z₂ → π v₂ = w →
      v₁ = v₂ ∨ ∃ r : Fin n, v₁ ∈ X r ∧ v₂ ∈ X r) :
    (T.induce {z | w ∈ π '' X z}).Preconnected := by
  rintro ⟨z₁, v₁, hv₁, hw₁⟩ ⟨z₂, v₂, hv₂, hw₂⟩
  have lift : ∀ {v : V} {a b : Fin n} (ha : v ∈ X a) (hb : v ∈ X b) (hw : π v = w),
      (T.induce {z | w ∈ π '' X z}).Reachable ⟨a, v, ha, hw⟩ ⟨b, v, hb, hw⟩ := by
    intro v a b ha hb hw; obtain ⟨p⟩ := hfib v ⟨a, ha⟩ ⟨b, hb⟩
    let φ : T.induce {q | v ∈ X q} →g T.induce {z | w ∈ π '' X z} :=
      { toFun := fun q ↦ ⟨q.1, v, q.2, hw⟩, map_rel' := id }
    exact ⟨p.map φ⟩
  rcases hbridge hv₁ hw₁ hv₂ hw₂ with rfl | ⟨r, hr₁, hr₂⟩
  · exact lift hv₁ hv₂ hw₁
  · exact (lift hv₁ hr₁ hw₁).trans (lift hr₂ hv₂ hw₂)

private lemma attachTwoTreeDecomps {V₁ V₂ W : Type*} {G : SimpleGraph W} {t : ℕ} (ht : 1 ≤ t)
    {n₁ n₂ : ℕ} {T₁ : SimpleGraph (Fin n₁)} {T₂ : SimpleGraph (Fin n₂)}
    {X₁ : Fin n₁ → Set V₁} {X₂ : Fin n₂ → Set V₂} {r₁ : Fin n₁} {r₂ : Fin n₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hcov₁ : (⋃ z, X₁ z) = Set.univ) (hcov₂ : (⋃ z, X₂ z) = Set.univ)
    (hfib₁ : ∀ v : V₁, (T₁.induce {z | v ∈ X₁ z}).Preconnected)
    (hfib₂ : ∀ v : V₂, (T₂.induce {z | v ∈ X₂ z}).Preconnected)
    (hbags₁ : ∀ z, (X₁ z).Finite ∧ (X₁ z).ncard ≤ (3 * t - 1) + 1)
    (hbags₂ : ∀ z, (X₂ z).Finite ∧ (X₂ z).ncard ≤ (3 * t - 1) + 1)
    (π : V₁ ⊕ V₂ → W) (hπ_surj : Function.Surjective π)
    (B₀ : Set W) (hB₀_fin : B₀.Finite) (hB₀_card : B₀.ncard ≤ 3 * t)
    (hedge : ∀ ⦃u v : W⦄, G.Adj u v →
      (∃ z : Fin n₁, ∃ a ∈ X₁ z, ∃ b ∈ X₁ z, π (.inl a) = u ∧ π (.inl b) = v) ∨
      (∃ z : Fin n₂, ∃ a ∈ X₂ z, ∃ b ∈ X₂ z, π (.inr a) = u ∧ π (.inr b) = v))
    (hroot₁ : ∀ x : V₁, π (.inl x) ∈ B₀ → x ∈ X₁ r₁)
    (hroot₂ : ∀ y : V₂, π (.inr y) ∈ B₀ → y ∈ X₂ r₂)
    (huniq : ∀ a b : V₁ ⊕ V₂, π a = π b → a ≠ b → π a ∈ B₀) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set W) (r : Fin n),
      G.IsTreeDecompositionOfWidthLe T X (3 * t - 1) ∧ X r = B₀ := by
  let Tleft := attachTree (⊥ : SimpleGraph Unit) T₁ () r₁
  have hTleft : Tleft.IsTree := isTree_attachTree IsTree.of_subsingleton hT₁ () r₁
  let S := attachTree Tleft T₂ (.inl ()) r₂
  have hS : S.IsTree := isTree_attachTree hTleft hT₂ (.inl ()) r₂
  let Y : (Unit ⊕ Fin n₁) ⊕ Fin n₂ → Set W
    | .inl (.inl ()) => B₀
    | .inl (.inr z) => (π ∘ Sum.inl) '' X₁ z
    | .inr z => (π ∘ Sum.inr) '' X₂ z
  have hTD_S : G.IsTreeDecomposition S Y := by
    refine ⟨hS, ?_, ?_, ?_⟩
    · ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨a, rfl⟩ := hπ_surj w
      rcases a with x | y
      · obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hcov₁.symm ▸ Set.mem_univ x)
        exact ⟨.inl (.inr z), ⟨x, hz, rfl⟩⟩
      · obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hcov₂.symm ▸ Set.mem_univ y)
        exact ⟨.inr z, ⟨y, hz, rfl⟩⟩
    · intro u v huv
      rcases hedge huv with ⟨z, a, ha, b, hb, rfl, rfl⟩ | ⟨z, a, ha, b, hb, rfl, rfl⟩
      · exact ⟨.inl (.inr z), ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
      · exact ⟨.inr z, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    · intro w
      let F : Set ((Unit ⊕ Fin n₁) ⊕ Fin n₂) := {q | w ∈ Y q}
      rw [preconnected_induce_attachTree_iff (T₁ := Tleft) (T₂ := T₂) (a := .inl ()) (b := r₂) F,
        preconnected_induce_attachTree_iff (T₁ := (⊥ : SimpleGraph Unit)) (T₂ := T₁)
          (a := ()) (b := r₁) (Sum.inl ⁻¹' F)]
      have hbot : ((⊥ : SimpleGraph Unit).induce (Sum.inl ⁻¹' (Sum.inl ⁻¹' F))).Preconnected :=
        Preconnected.of_subsingleton
      by_cases hwB : w ∈ B₀
      · have hB : ∀ {a : V₁ ⊕ V₂}, π a = w → π a ∈ B₀ := fun h ↦ h ▸ hwB
        have hF1 : (T₁.induce (Sum.inr ⁻¹' (Sum.inl ⁻¹' F))).Preconnected :=
          preconnected_fiber_side hfib₁ (π ∘ Sum.inl) w fun _ _ v₁ v₂ _ hw₁ _ hw₂ ↦
            .inr ⟨r₁, hroot₁ v₁ (hB hw₁), hroot₁ v₂ (hB hw₂)⟩
        have hF2 : (T₂.induce (Sum.inr ⁻¹' F)).Preconnected :=
          preconnected_fiber_side hfib₂ (π ∘ Sum.inr) w fun _ _ v₁ v₂ _ hw₁ _ hw₂ ↦
            .inr ⟨r₂, hroot₂ v₁ (hB hw₁), hroot₂ v₂ (hB hw₂)⟩
        refine ⟨⟨hbot, hF1, fun _ hne ↦ ?_⟩, hF2, fun _ hne ↦ ?_⟩
        · rcases hne with ⟨_, x, _, hpx⟩; exact ⟨hwB, x, hroot₁ x (hB hpx), hpx⟩
        · rcases hne with ⟨_, y, _, hpy⟩; exact ⟨hwB, y, hroot₂ y (hB hpy), hpy⟩
      · have huniq_ab : ∀ a b : V₁ ⊕ V₂, π a = w → π b = w → a = b := fun a b ha hb ↦ by
          by_contra hne; exact hwB (ha ▸ huniq a b (ha.trans hb.symm) hne)
        have hF1 : (T₁.induce (Sum.inr ⁻¹' (Sum.inl ⁻¹' F))).Preconnected :=
          preconnected_fiber_side hfib₁ (π ∘ Sum.inl) w fun _ _ v₁ v₂ _ hw₁ _ hw₂ ↦
            .inl (Sum.inl.inj (huniq_ab (.inl v₁) (.inl v₂) hw₁ hw₂))
        have hF2 : (T₂.induce (Sum.inr ⁻¹' F)).Preconnected :=
          preconnected_fiber_side hfib₂ (π ∘ Sum.inr) w fun _ _ v₁ v₂ _ hw₁ _ hw₂ ↦
            .inl (Sum.inr.inj (huniq_ab (.inr v₁) (.inr v₂) hw₁ hw₂))
        refine ⟨⟨hbot, hF1, fun hne _ ↦ let ⟨_, hu⟩ := hne; (hwB hu).elim⟩,
          hF2, fun hne₁ hne₂ ↦ ?_⟩
        rcases hne₁ with ⟨⟨⟩ | _, hmem⟩
        · exact (hwB hmem).elim
        · rcases hmem with ⟨x, _, hpx⟩; rcases hne₂ with ⟨_, y, _, hpy⟩
          exact absurd (huniq_ab (.inl x) (.inr y) hpx hpy) (by simp)
  have hbags_S : ∀ q, (Y q).Finite ∧ (Y q).ncard ≤ (3 * t - 1) + 1 := by
    rintro ((⟨⟩ | z) | z)
    · change B₀.Finite ∧ B₀.ncard ≤ (3 * t - 1) + 1
      rw [show 3 * t - 1 + 1 = 3 * t by omega]; exact ⟨hB₀_fin, hB₀_card⟩
    · exact ⟨(hbags₁ z).1.image _, (Set.ncard_image_le (hbags₁ z).1).trans (hbags₁ z).2⟩
    · exact ⟨(hbags₂ z).1.image _, (Set.ncard_image_le (hbags₂ z).1).trans (hbags₂ z).2⟩
  let n := Fintype.card ((Unit ⊕ Fin n₁) ⊕ Fin n₂)
  let e : Fin n ≃ (Unit ⊕ Fin n₁) ⊕ Fin n₂ := (Fintype.equivFin _).symm
  exact ⟨n, S.comap e, Y ∘ e, e.symm (.inl (.inl ())),
    ⟨hTD_S.comap_treeIso ⟨e, Iff.rfl⟩, fun q ↦ hbags_S (e q)⟩, by simp [Y]⟩

private lemma quotient_sum_adj_bags {k₁ l₁ k₂ l₂ n₁ n₂ : ℕ}
    {F₁ : BilabelledGraph k₁ l₁} {F₂ : BilabelledGraph k₂ l₂}
    {T₁ : SimpleGraph (Fin n₁)} {T₂ : SimpleGraph (Fin n₂)}
    {X₁ : Fin n₁ → Set F₁.Vertex} {X₂ : Fin n₂ → Set F₂.Vertex}
    (hTD₁ : F₁.toSimpleGraph.IsTreeDecomposition T₁ X₁)
    (hTD₂ : F₂.toSimpleGraph.IsTreeDecomposition T₂ X₂)
    {s : Setoid (F₁.Vertex ⊕ F₂.Vertex)} {u v : Quotient s}
    (hne : u ≠ v) (a b : F₁.Vertex ⊕ F₂.Vertex) (ha : ⟦a⟧ = u) (hb : ⟦b⟧ = v)
    (hadj : (∃ x y, a = .inl x ∧ b = .inl y ∧ F₁.graph.adj x y) ∨
      (∃ x y, a = .inr x ∧ b = .inr y ∧ F₂.graph.adj x y)) :
    (∃ z : Fin n₁, ∃ x ∈ X₁ z, ∃ y ∈ X₁ z, ⟦.inl x⟧ = u ∧ ⟦.inl y⟧ = v) ∨
    (∃ z : Fin n₂, ∃ x ∈ X₂ z, ∃ y ∈ X₂ z, ⟦.inr x⟧ = u ∧ ⟦.inr y⟧ = v) := by
  rcases hadj with ⟨x, y, rfl, rfl, hxy⟩ | ⟨x, y, rfl, rfl, hxy⟩
  · obtain ⟨z, hx, hy⟩ := hTD₁.exists_bag_of_adj
      ⟨fun h : x = y ↦ hne (ha.symm.trans (h ▸ hb)), hxy⟩
    exact .inl ⟨z, x, hx, y, hy, ha, hb⟩
  · obtain ⟨z, hx, hy⟩ := hTD₂.exists_bag_of_adj
      ⟨fun h : x = y ↦ hne (ha.symm.trans (h ▸ hb)), hxy⟩
    exact .inr ⟨z, x, hx, y, hy, ha, hb⟩

/-- **Lemma `lem:tw3t` (inductive bilabelled form)**: for `1 ≤ t`, every `(t, t)`-bilabelled graph
`F` in $\mathcal{L}_t^+$ admits a tree decomposition of width at most `3 * t - 1` having a bag that
contains all `inLabel` and `outLabel` vertices of `F`. -/
theorem hasTreewidthLe_of_inLasserrePlus {t : ℕ} (ht : 1 ≤ t) {F : BilabelledGraph t t}
    (hF : InLasserrePlus t F) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set F.Vertex) (r : Fin n),
      F.toSimpleGraph.IsTreeDecompositionOfWidthLe T X (3 * t - 1) ∧
      Set.range F.inLabel ∪ Set.range F.outLabel ⊆ X r := by
  classical
  induction hF with
  | @atomic F hA =>
    have hcard : (Set.univ : Set F.Vertex).ncard ≤ (3 * t - 1) + 1 := by
      have hin := ncard_range_fin_le F.inLabel; have hout := ncard_range_fin_le F.outLabel
      have hle := Set.ncard_le_ncard (s := Set.univ) (fun x _ ↦ hA x) (hin.1.union hout.1)
      have hun := Set.ncard_union_le (Set.range F.inLabel) (Set.range F.outLabel); omega
    exact ⟨1, ⊥, fun _ ↦ Set.univ, 0,
      ⟨F.toSimpleGraph.isTreeDecomposition_trivial, fun _ ↦ ⟨Set.finite_univ, hcard⟩⟩,
      Set.subset_univ _⟩
  | @series F₁ F₂ _ _ ih₁ ih₂ =>
    obtain ⟨n₁, T₁, X₁, r₁, ⟨hTD₁, hbags₁⟩, hlbl₁⟩ := ih₁
    obtain ⟨n₂, T₂, X₂, r₂, ⟨hTD₂, hbags₂⟩, hlbl₂⟩ := ih₂
    let π : F₁.Vertex ⊕ F₂.Vertex → (F₁.series F₂).Vertex :=
      Quotient.mk (BilabelledGraph.seriesSetoid F₁ F₂)
    let B₀ : Set (F₁.series F₂).Vertex :=
      Set.range (F₁.series F₂).inLabel ∪ Set.range (F₁.series F₂).outLabel ∪
        (π ∘ Sum.inl) '' Set.range F₁.outLabel
    have hB₀_fin : B₀.Finite := ((ncard_range_fin_le _).1.union (ncard_range_fin_le _).1).union
      ((ncard_range_fin_le F₁.outLabel).1.image _)
    have hB₀_card : B₀.ncard ≤ 3 * t := by
      have h1 : B₀.ncard ≤ _ := Set.ncard_union_le _ _
      have h2 := Set.ncard_union_le
        (Set.range (F₁.series F₂).inLabel) (Set.range (F₁.series F₂).outLabel)
      have h3 := (Set.ncard_image_le (f := π ∘ Sum.inl) (ncard_range_fin_le _).1).trans
        (ncard_range_fin_le F₁.outLabel).2
      have hin := (ncard_range_fin_le (F₁.series F₂).inLabel).2
      have hout := (ncard_range_fin_le (F₁.series F₂).outLabel).2; omega
    have hroot₁ : ∀ x : F₁.Vertex, π (.inl x) ∈ B₀ → x ∈ X₁ r₁ := fun x hx ↦ by
      have heq_inl : ∀ {x' : F₁.Vertex}, x' ∈ X₁ r₁ → π (.inl x) = π (.inl x') → x ∈ X₁ r₁ :=
        fun {x'} hx' hxx' ↦ if heq : x = x' then heq ▸ hx' else
          match seriesSetoid_ne_imp (Quotient.exact hxx') (fun h ↦ heq (Sum.inl.inj h)) with
          | .inl ⟨_, hu, hxu⟩ => by cases Sum.inl.inj hxu; exact hlbl₁ (.inr hu)
          | .inr ⟨_, _, h⟩ => by cases h
      rcases hx with (⟨i, hi⟩ | ⟨j, hj⟩) | ⟨x', hx', hxx'⟩
      · exact heq_inl (hlbl₁ (.inl ⟨i, rfl⟩)) hi.symm
      · rcases seriesSetoid_ne_imp (Quotient.exact hj.symm) (by simp) with
          ⟨_, hu, hxu⟩ | ⟨_, _, h⟩
        · cases Sum.inl.inj hxu; exact hlbl₁ (.inr hu)
        · cases h
      · exact heq_inl (hlbl₁ (.inr hx')) hxx'.symm
    have hroot₂ : ∀ y : F₂.Vertex, π (.inr y) ∈ B₀ → y ∈ X₂ r₂ := fun y hy ↦ by
      have hne_in : ∀ {a : F₁.Vertex}, π (.inr y) = π (.inl a) → y ∈ X₂ r₂ := fun ha ↦
        match seriesSetoid_ne_imp (Quotient.exact ha) (by simp) with
        | .inl ⟨_, _, h⟩ => by cases h
        | .inr ⟨_, hv, hyv⟩ => by cases Sum.inr.inj hyv; exact hlbl₂ (.inl hv)
      rcases hy with (⟨_, hi⟩ | ⟨j, hj⟩) | ⟨_, _, hyx'⟩
      · exact hne_in hi.symm
      · by_cases heq : y = F₂.outLabel j
        · exact hlbl₂ (.inr ⟨j, heq.symm⟩)
        · rcases seriesSetoid_ne_imp (Quotient.exact hj.symm) (fun h ↦ heq (Sum.inr.inj h)) with
            ⟨_, _, h⟩ | ⟨_, hv, hyv⟩
          · cases h
          · cases Sum.inr.inj hyv; exact hlbl₂ (.inl hv)
      · exact hne_in hyx'.symm
    have huniq : ∀ a b : F₁.Vertex ⊕ F₂.Vertex, π a = π b → a ≠ b → π a ∈ B₀ := fun a b hab hne ↦ by
      rcases seriesSetoid_ne_imp (Quotient.exact hab) hne with ⟨u, hu, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩
      · exact .inr ⟨u, hu, rfl⟩
      · exact .inr ⟨F₁.outLabel i, ⟨i, rfl⟩, Quotient.sound (Relation.EqvGen.rel _ _ ⟨i, rfl, rfl⟩)⟩
    obtain ⟨n, T, X, r, hTDW, hr⟩ := attachTwoTreeDecomps ht hTD₁.isTree hTD₂.isTree
      hTD₁.iUnion_eq_univ hTD₂.iUnion_eq_univ hTD₁.preconnected_fiber hTD₂.preconnected_fiber
      hbags₁ hbags₂ π Quotient.exists_rep B₀ hB₀_fin hB₀_card
      (fun _ _ huv ↦ let ⟨hne, a, b, ha, hb, hadj⟩ :=
        (BilabelledGraph.toSimpleGraph_adj _ _ _).mp huv
        quotient_sum_adj_bags hTD₁ hTD₂ hne a b ha hb hadj)
      hroot₁ hroot₂ huniq
    exact ⟨n, T, X, r, hTDW, hr ▸ Set.subset_union_left⟩
  | @parallel F₁ F₂ _ _ ih₁ ih₂ =>
    obtain ⟨n₁, T₁, X₁, r₁, ⟨hTD₁, hbags₁⟩, hlbl₁⟩ := ih₁
    obtain ⟨n₂, T₂, X₂, r₂, ⟨hTD₂, hbags₂⟩, hlbl₂⟩ := ih₂
    let π : F₁.Vertex ⊕ F₂.Vertex → (F₁.parallel F₂).Vertex :=
      Quotient.mk (BilabelledGraph.parallelSetoid F₁ F₂)
    let B₀ : Set (F₁.parallel F₂).Vertex :=
      Set.range (F₁.parallel F₂).inLabel ∪ Set.range (F₁.parallel F₂).outLabel
    have hB₀_fin : B₀.Finite := (ncard_range_fin_le _).1.union (ncard_range_fin_le _).1
    have hB₀_card : B₀.ncard ≤ 3 * t := by
      have h1 : B₀.ncard ≤ _ := Set.ncard_union_le _ _
      have hin := (ncard_range_fin_le (F₁.parallel F₂).inLabel).2
      have hout := (ncard_range_fin_le (F₁.parallel F₂).outLabel).2; omega
    have hroot₁ : ∀ x : F₁.Vertex, π (.inl x) ∈ B₀ → x ∈ X₁ r₁ := fun x hx ↦ by
      have heq_inl : ∀ {x' : F₁.Vertex}, x' ∈ X₁ r₁ → π (.inl x) = π (.inl x') → x ∈ X₁ r₁ :=
        fun {x'} hx' hxx' ↦ if heq : x = x' then heq ▸ hx' else
          match parallelSetoid_ne_imp (Quotient.exact hxx') (fun h ↦ heq (Sum.inl.inj h)) with
          | .inl ⟨_, hu, hxu⟩ => by cases Sum.inl.inj hxu; exact hlbl₁ hu
          | .inr ⟨_, _, h⟩ => by cases h
      rcases hx with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact heq_inl (hlbl₁ (.inl ⟨i, rfl⟩)) hi.symm
      · exact heq_inl (hlbl₁ (.inr ⟨j, rfl⟩)) hj.symm
    have hroot₂ : ∀ y : F₂.Vertex, π (.inr y) ∈ B₀ → y ∈ X₂ r₂ := fun y hy ↦ by
      have hfrom_inl : ∀ {a : F₁.Vertex}, π (.inr y) = π (.inl a) → y ∈ X₂ r₂ := fun ha ↦
        match parallelSetoid_ne_imp (Quotient.exact ha) (by simp) with
        | .inl ⟨_, _, h⟩ => by cases h
        | .inr ⟨_, hv, hyv⟩ => by cases Sum.inr.inj hyv; exact hlbl₂ hv
      rcases hy with ⟨_, hi⟩ | ⟨_, hj⟩
      · exact hfrom_inl hi.symm
      · exact hfrom_inl hj.symm
    have huniq : ∀ a b : F₁.Vertex ⊕ F₂.Vertex, π a = π b → a ≠ b → π a ∈ B₀ := fun a b hab hne ↦ by
      rcases parallelSetoid_ne_imp (Quotient.exact hab) hne with
        ⟨_, ⟨i, rfl⟩ | ⟨j, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩ | ⟨j, rfl⟩, rfl⟩
      · exact .inl ⟨i, rfl⟩
      · exact .inr ⟨j, rfl⟩
      · exact .inl ⟨i, Quotient.sound (Relation.EqvGen.rel _ _ (.inl ⟨i, rfl, rfl⟩))⟩
      · exact .inr ⟨j, Quotient.sound (Relation.EqvGen.rel _ _ (.inr ⟨j, rfl, rfl⟩))⟩
    obtain ⟨n, T, X, r, hTDW, hr⟩ := attachTwoTreeDecomps ht hTD₁.isTree hTD₂.isTree
      hTD₁.iUnion_eq_univ hTD₂.iUnion_eq_univ hTD₁.preconnected_fiber hTD₂.preconnected_fiber
      hbags₁ hbags₂ π Quotient.exists_rep B₀ hB₀_fin hB₀_card
      (fun _ _ huv ↦ let ⟨hne, a, b, ha, hb, hadj⟩ :=
        (BilabelledGraph.toSimpleGraph_adj _ _ _).mp huv
        quotient_sum_adj_bags hTD₁ hTD₂ hne a b ha hb hadj)
      hroot₁ hroot₂ huniq
    exact ⟨n, T, X, r, hTDW, hr.symm.subset⟩
  | @permAct σ F _ ih =>
    obtain ⟨n, T, X, r, hTDW, hlbl⟩ := ih
    refine ⟨n, T, X, r, hTDW, ?_⟩
    have hmem : ∀ k : Fin (2 * t), concatTuple F.inLabel F.outLabel k ∈ X r := fun k ↦ by
      rcases hk : (joinFin t).symm k with a | b
      · rw [(Equiv.symm_apply_eq (joinFin t)).mp hk, concatTuple_inl]; exact hlbl (.inl ⟨a, rfl⟩)
      · rw [(Equiv.symm_apply_eq (joinFin t)).mp hk, concatTuple_inr]; exact hlbl (.inr ⟨b, rfl⟩)
    rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩) <;> exact hmem _
  | @iso F F' e _ ih =>
    obtain ⟨n, T, X, r, ⟨hTD, hbags⟩, hlbl⟩ := ih
    refine ⟨n, T, fun q ↦ e.toEquiv '' X q, r, ⟨⟨hTD.isTree, ?_, ?_, ?_⟩, fun q ↦ ?_⟩, ?_⟩
    · ext w; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
      obtain ⟨q, hq⟩ := hTD.exists_mem_of_vertex (e.toEquiv.symm w)
      exact ⟨q, e.toEquiv.symm w, hq, e.toEquiv.apply_symm_apply w⟩
    · intro u v hadj
      obtain ⟨q, hu, hv⟩ := hTD.exists_bag_of_adj (e.toSimpleGraphIso.symm.map_adj_iff.mpr hadj)
      exact ⟨q, ⟨_, hu, e.toEquiv.apply_symm_apply u⟩, ⟨_, hv, e.toEquiv.apply_symm_apply v⟩⟩
    · intro w
      have hset : {q : Fin n | w ∈ e.toEquiv '' X q} = {q : Fin n | e.toEquiv.symm w ∈ X q} := by
        ext q; exact ⟨fun ⟨x, hx, hfx⟩ ↦ by
            change e.toEquiv.symm w ∈ X q; rw [← hfx, e.toEquiv.symm_apply_apply]; exact hx,
          fun h ↦ ⟨_, h, e.toEquiv.apply_symm_apply w⟩⟩
      change (T.induce {q : Fin n | w ∈ e.toEquiv '' X q}).Preconnected
      rw [hset]; exact hTD.preconnected_fiber (e.toEquiv.symm w)
    · exact ⟨(hbags q).1.image e.toEquiv,
        (Set.ncard_image_of_injective _ e.toEquiv.injective).symm ▸ (hbags q).2⟩
    · rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨F.inLabel i, hlbl (.inl ⟨i, rfl⟩), e.map_inLabel' i⟩
      · exact ⟨F.outLabel j, hlbl (.inr ⟨j, rfl⟩), e.map_outLabel' j⟩

/-- **Lemma `lem:tw3t`**: for `1 ≤ t`, every simple graph `F` underlying an element of
$\mathcal{L}_t^+$ has treewidth at most `3 * t - 1` (`HasTreewidthLe`). -/
theorem hasTreewidthLe_of_underlyingLasserrePlus {t : ℕ} (ht : 1 ≤ t) {V : Type}
    {F : SimpleGraph V} (hF : UnderlyingSimple (InLasserrePlus t) F) :
    F.HasTreewidthLe (3 * t - 1) := by
  rcases hF with hV | ⟨B, hB, _, ⟨e⟩⟩
  · have : IsEmpty V := hV
    exact ⟨1, ⊥, fun _ ↦ Set.univ, F.isTreeDecomposition_trivial, fun _ ↦
      ⟨Set.finite_univ, by rw [Set.univ_eq_empty_iff.mpr hV, Set.ncard_empty]; exact Nat.zero_le _⟩⟩
  · obtain ⟨n, T, X, r, hTDW, _⟩ := hasTreewidthLe_of_inLasserrePlus ht hB
    exact e.hasTreewidthLe_iff.mpr ⟨n, T, X, hTDW⟩

/-- **Lemma `lem:tw3t` (numeric treewidth form)**: for `1 ≤ t`, every finite simple graph `F`
underlying an element of $\mathcal{L}_t^+$ satisfies `F.treewidth ≤ 3 * t - 1`. -/
theorem treewidth_le_of_underlyingLasserrePlus {t : ℕ} (ht : 1 ≤ t) {V : Type} [Finite V]
    {F : SimpleGraph V} (hF : UnderlyingSimple (InLasserrePlus t) F) :
    F.treewidth ≤ 3 * t - 1 :=
  SimpleGraph.treewidth_le_iff.mpr (hasTreewidthLe_of_underlyingLasserrePlus ht hF)

end BoundedTreewidthLasserrePlus

section LevelInclusion

/-- Lift a `(t, t)`-bilabelled graph (`1 ≤ t`) to a `(t + 1, t + 1)`-bilabelled graph by
repeating its final in-label and final out-label. -/
def liftBilabelled {t : ℕ} (ht : 1 ≤ t) (F : BilabelledGraph t t) :
    BilabelledGraph (t + 1) (t + 1) where
  Vertex := F.Vertex
  finite := F.finite
  graph := F.graph
  inLabel := Fin.snoc F.inLabel (F.inLabel ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩)
  outLabel := Fin.snoc F.outLabel (F.outLabel ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩)

@[simp] lemma liftBilabelled_graph {t : ℕ} (ht : 1 ≤ t) (F : BilabelledGraph t t) :
    (liftBilabelled ht F).graph = F.graph := rfl
@[simp] lemma liftBilabelled_toSimpleGraph {t : ℕ} (ht : 1 ≤ t) (F : BilabelledGraph t t) :
    (liftBilabelled ht F).toSimpleGraph = F.toSimpleGraph := rfl
lemma liftBilabelled_isSimple {t : ℕ} (ht : 1 ≤ t) (F : BilabelledGraph t t) :
    (liftBilabelled ht F).IsSimple ↔ F.IsSimple := Iff.rfl
@[simp] lemma liftBilabelled_inLabel_castSucc {t : ℕ} (ht : 1 ≤ t) (F : BilabelledGraph t t)
    (i : Fin t) : (liftBilabelled ht F).inLabel i.castSucc = F.inLabel i := by simp [liftBilabelled]
@[simp] lemma liftBilabelled_inLabel_last {t : ℕ} (ht : 1 ≤ t) (F : BilabelledGraph t t) :
    (liftBilabelled ht F).inLabel (Fin.last t) =
      F.inLabel ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩ := by simp [liftBilabelled]
@[simp] lemma liftBilabelled_outLabel_castSucc {t : ℕ} (ht : 1 ≤ t) (F : BilabelledGraph t t)
    (j : Fin t) :
    (liftBilabelled ht F).outLabel j.castSucc = F.outLabel j := by simp [liftBilabelled]
@[simp] lemma liftBilabelled_outLabel_last {t : ℕ} (ht : 1 ≤ t) (F : BilabelledGraph t t) :
    (liftBilabelled ht F).outLabel (Fin.last t) =
      F.outLabel ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩ := by simp [liftBilabelled]

private lemma isAtomic_liftBilabelled {t : ℕ} (ht : 1 ≤ t) {F : BilabelledGraph t t}
    (hF : IsAtomic F) : IsAtomic (liftBilabelled ht F) := fun x ↦ by
  rcases hF x with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact .inl ⟨i.castSucc, liftBilabelled_inLabel_castSucc ht F i⟩
  · exact .inr ⟨j.castSucc, liftBilabelled_outLabel_castSucc ht F j⟩

private lemma eqvGen_imp {α : Type*} {r₁ r₂ : α → α → Prop}
    (h : ∀ a b, r₁ a b → r₂ a b) {a b : α} (hab : Relation.EqvGen r₁ a b) :
    Relation.EqvGen r₂ a b := by
  induction hab with
  | rel _ _ hr => exact .rel _ _ (h _ _ hr)
  | refl _ => exact .refl _ | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

private lemma seriesSetoid_lift_eq {k l m : ℕ} (F₁ : BilabelledGraph k l)
    (F₂ : BilabelledGraph l m) {α : Type*} (f : F₁.Vertex → α) (g : F₂.Vertex → α)
    (h : ∀ i, f (F₁.outLabel i) = g (F₂.inLabel i))
    (a b : F₁.Vertex ⊕ F₂.Vertex) (hab : (BilabelledGraph.seriesSetoid F₁ F₂).r a b) :
    Sum.elim f g a = Sum.elim f g b := by
  change Relation.EqvGen _ a b at hab; induction hab with
  | rel _ _ r => rcases r with ⟨i, rfl, rfl⟩; exact h i
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i1 i2 => exact i1.trans i2

private lemma seriesSetoid_map_left {k l m : ℕ} {F₁ F₁' : BilabelledGraph k l}
    (F₂ : BilabelledGraph l m) (e₁ : F₁.Iso F₁') {a b : F₁.Vertex ⊕ F₂.Vertex}
    (h : (BilabelledGraph.seriesSetoid F₁ F₂).r a b) :
    (BilabelledGraph.seriesSetoid F₁' F₂).r
      (Sum.map e₁.toEquiv id a) (Sum.map e₁.toEquiv id b) := by
  change Relation.EqvGen _ a b at h; induction h with
  | rel _ _ r => rcases r with ⟨i, rfl, rfl⟩; exact .rel _ _ ⟨i, by simp [e₁.map_outLabel'], rfl⟩
  | refl _ => exact .refl _ | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

private def isoSeriesLeft {k l m : ℕ} {F₁ F₁' : BilabelledGraph k l} (F₂ : BilabelledGraph l m)
    (e₁ : F₁.Iso F₁') : (F₁.series F₂).Iso (F₁'.series F₂) :=
  let mapFun {A A' : BilabelledGraph k l} (e : A.Iso A') :
      (A.series F₂).Vertex → (A'.series F₂).Vertex :=
    Quotient.lift (fun a ↦ Quotient.mk _ (Sum.map e.toEquiv id a))
      (fun _ _ h ↦ Quotient.sound (seriesSetoid_map_left F₂ e h))
  have hl : ∀ q, mapFun e₁.symm (mapFun e₁ q) = q := fun q ↦ Quotient.inductionOn q fun
    | .inl v => congrArg (Quotient.mk _ ∘ Sum.inl) (e₁.toEquiv.symm_apply_apply v) | .inr _ => rfl
  have hr : ∀ q, mapFun e₁ (mapFun e₁.symm q) = q := fun q ↦ Quotient.inductionOn q fun
    | .inl v => congrArg (Quotient.mk _ ∘ Sum.inl) (e₁.toEquiv.apply_symm_apply v) | .inr _ => rfl
  have madj : ∀ {A A' : BilabelledGraph k l} (e : A.Iso A') {q₁ q₂ : (A.series F₂).Vertex},
      (A.series F₂).graph.adj q₁ q₂ → (A'.series F₂).graph.adj (mapFun e q₁) (mapFun e q₂) := by
    rintro A A' e q₁ q₂ ⟨a, b, rfl, rfl, ⟨u, v, rfl, rfl, h⟩ | ⟨u, v, rfl, rfl, h⟩⟩
    · exact ⟨_, _, rfl, rfl, .inl ⟨_, _, rfl, rfl, e.map_adj_iff'.mpr h⟩⟩
    · exact ⟨_, _, rfl, rfl, .inr ⟨u, v, rfl, rfl, h⟩⟩
  { toEquiv := ⟨mapFun e₁, mapFun e₁.symm, hl, hr⟩
    map_adj_iff' := fun {q₁ q₂} ↦
      ⟨fun h ↦ by
          have h' := madj e₁.symm h
          change (F₁.series F₂).graph.adj (mapFun e₁.symm (mapFun e₁ q₁))
            (mapFun e₁.symm (mapFun e₁ q₂)) at h'
          rwa [hl, hl] at h',
        madj e₁⟩
    map_inLabel' := fun i ↦ congrArg (Quotient.mk _) (congrArg Sum.inl (e₁.map_inLabel' i))
    map_outLabel' := fun _ ↦ rfl }

private def isoLift {t : ℕ} (ht : 1 ≤ t) {F F' : BilabelledGraph t t} (e : F.Iso F') :
    (liftBilabelled ht F).Iso (liftBilabelled ht F') where
  toEquiv := e.toEquiv
  map_adj_iff' := e.map_adj_iff'
  map_inLabel' i := by
    induction i using Fin.lastCases
    · simp only [liftBilabelled_inLabel_last]; exact e.map_inLabel' _
    · simp only [liftBilabelled_inLabel_castSucc]; exact e.map_inLabel' _
  map_outLabel' j := by
    induction j using Fin.lastCases
    · simp only [liftBilabelled_outLabel_last]; exact e.map_outLabel' _
    · simp only [liftBilabelled_outLabel_castSucc]; exact e.map_outLabel' _

private def liftQuotEquiv {α : Type*} {s₁ s₂ : Setoid α}
    (h12 : ∀ a b, s₁.r a b → s₂.r a b) (h21 : ∀ a b, s₂.r a b → s₁.r a b) :
    Quotient s₁ ≃ Quotient s₂ where
  toFun := Quotient.lift (Quotient.mk s₂) fun _ _ h ↦ Quotient.sound (h12 _ _ h)
  invFun := Quotient.lift (Quotient.mk s₁) fun _ _ h ↦ Quotient.sound (h21 _ _ h)
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl

private lemma liftQuot_map_adj_iff {α : Type*} {s₁ s₂ : Setoid α}
    (h12 : ∀ a b, s₁.r a b → s₂.r a b) (h21 : ∀ a b, s₂.r a b → s₁.r a b)
    (R : α → α → Prop) {q₁ q₂ : Quotient s₁} :
    (∃ a b : α, Quotient.mk s₂ a = liftQuotEquiv h12 h21 q₁ ∧
      Quotient.mk s₂ b = liftQuotEquiv h12 h21 q₂ ∧ R a b) ↔
      (∃ a b : α, Quotient.mk s₁ a = q₁ ∧ Quotient.mk s₁ b = q₂ ∧ R a b) :=
  Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦
    ⟨fun ⟨a', b', ha, hb, h⟩ ↦ ⟨a', b', Quotient.sound (h21 _ _ (Quotient.exact ha)),
        Quotient.sound (h21 _ _ (Quotient.exact hb)), h⟩,
      fun ⟨a', b', ha, hb, h⟩ ↦ ⟨a', b', Quotient.sound (h12 _ _ (Quotient.exact ha)),
        Quotient.sound (h12 _ _ (Quotient.exact hb)), h⟩⟩

private def liftSeriesIso {t : ℕ} (ht : 1 ≤ t) (F₁ F₂ : BilabelledGraph t t) :
    (liftBilabelled ht (F₁.series F₂)).Iso ((liftBilabelled ht F₁).series (liftBilabelled ht F₂)) :=
  let h12 : ∀ a b, (BilabelledGraph.seriesSetoid F₁ F₂).r a b →
      (BilabelledGraph.seriesSetoid (liftBilabelled ht F₁) (liftBilabelled ht F₂)).r a b :=
    fun _ _ hab ↦ eqvGen_imp (fun _ _ r ↦ by rcases r with ⟨i, rfl, rfl⟩; exact ⟨i.castSucc,
      congrArg Sum.inl (liftBilabelled_outLabel_castSucc ht F₁ i).symm,
      congrArg Sum.inr (liftBilabelled_inLabel_castSucc ht F₂ i).symm⟩) hab
  let h21 : ∀ a b,
      (BilabelledGraph.seriesSetoid (liftBilabelled ht F₁) (liftBilabelled ht F₂)).r a b →
      (BilabelledGraph.seriesSetoid F₁ F₂).r a b :=
    fun _ _ hab ↦ eqvGen_imp (fun _ _ r ↦ by
      rcases r with ⟨i, rfl, rfl⟩; induction i using Fin.lastCases with
      | last => exact ⟨⟨t - 1, Nat.sub_lt ht zero_lt_one⟩,
          congrArg Sum.inl (liftBilabelled_outLabel_last ht F₁),
          congrArg Sum.inr (liftBilabelled_inLabel_last ht F₂)⟩
      | cast i₀ => exact ⟨i₀, congrArg Sum.inl (liftBilabelled_outLabel_castSucc ht F₁ i₀),
          congrArg Sum.inr (liftBilabelled_inLabel_castSucc ht F₂ i₀)⟩) hab
  { toEquiv := liftQuotEquiv h12 h21
    map_adj_iff' := liftQuot_map_adj_iff h12 h21 _
    map_inLabel' := fun i ↦ by induction i using Fin.lastCases <;> simp <;> rfl
    map_outLabel' := fun j ↦ by induction j using Fin.lastCases <;> simp <;> rfl }

private def liftParallelIso {t : ℕ} (ht : 1 ≤ t) (F₁ F₂ : BilabelledGraph t t) :
    (liftBilabelled ht (F₁.parallel F₂)).Iso
      ((liftBilabelled ht F₁).parallel (liftBilabelled ht F₂)) :=
  let h12 : ∀ a b, (BilabelledGraph.parallelSetoid F₁ F₂).r a b →
      (BilabelledGraph.parallelSetoid (liftBilabelled ht F₁) (liftBilabelled ht F₂)).r a b :=
    fun _ _ hab ↦ eqvGen_imp (fun _ _ r ↦ by
      rcases r with ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
      · exact .inl ⟨i.castSucc, congrArg Sum.inl (liftBilabelled_inLabel_castSucc ht F₁ i).symm,
          congrArg Sum.inr (liftBilabelled_inLabel_castSucc ht F₂ i).symm⟩
      · exact .inr ⟨j.castSucc, congrArg Sum.inl (liftBilabelled_outLabel_castSucc ht F₁ j).symm,
          congrArg Sum.inr (liftBilabelled_outLabel_castSucc ht F₂ j).symm⟩) hab
  let h21 : ∀ a b,
      (BilabelledGraph.parallelSetoid (liftBilabelled ht F₁) (liftBilabelled ht F₂)).r a b →
      (BilabelledGraph.parallelSetoid F₁ F₂).r a b :=
    fun _ _ hab ↦ eqvGen_imp (fun _ _ r ↦ by
      rcases r with ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
      · induction i using Fin.lastCases with
        | last => exact .inl ⟨⟨t - 1, Nat.sub_lt ht zero_lt_one⟩,
            congrArg Sum.inl (liftBilabelled_inLabel_last ht F₁),
            congrArg Sum.inr (liftBilabelled_inLabel_last ht F₂)⟩
        | cast i₀ => exact .inl ⟨i₀, congrArg Sum.inl (liftBilabelled_inLabel_castSucc ht F₁ i₀),
            congrArg Sum.inr (liftBilabelled_inLabel_castSucc ht F₂ i₀)⟩
      · induction j using Fin.lastCases with
        | last => exact .inr ⟨⟨t - 1, Nat.sub_lt ht zero_lt_one⟩,
            congrArg Sum.inl (liftBilabelled_outLabel_last ht F₁),
            congrArg Sum.inr (liftBilabelled_outLabel_last ht F₂)⟩
        | cast j₀ => exact .inr ⟨j₀, congrArg Sum.inl (liftBilabelled_outLabel_castSucc ht F₁ j₀),
            congrArg Sum.inr (liftBilabelled_outLabel_castSucc ht F₂ j₀)⟩) hab
  { toEquiv := liftQuotEquiv h12 h21
    map_adj_iff' := liftQuot_map_adj_iff h12 h21 _
    map_inLabel' := fun i ↦ by induction i using Fin.lastCases <;> simp <;> rfl
    map_outLabel' := fun j ↦ by induction j using Fin.lastCases <;> simp <;> rfl }

/-- Slot-splitting equivalence `Fin (2 * t) ⊕ Bool ≃ Fin (2 * (t + 1))` placing `Bool.false` at the
appended `(t + 1)`-st in-label slot and `Bool.true` at the appended `(t + 1)`-st out-label slot. -/
def slotSumEquiv (t : ℕ) : Fin (2 * t) ⊕ Bool ≃ Fin (2 * (t + 1)) :=
  let finSucc : (Fin t ⊕ Fin t) ⊕ Bool ≃ Fin (t + 1) ⊕ Fin (t + 1) :=
    { toFun := fun
        | .inl (.inl i) => .inl i.castSucc | .inl (.inr j) => .inr j.castSucc
        | .inr false => .inl (Fin.last t) | .inr true => .inr (Fin.last t)
      invFun := fun
        | .inl p => Fin.lastCases (.inr false) (fun i ↦ .inl (.inl i)) p
        | .inr q => Fin.lastCases (.inr true) (fun j ↦ .inl (.inr j)) q
      left_inv := by rintro ((i | j) | (_ | _)) <;> simp
      right_inv := by rintro (p | q) <;> induction ‹Fin (t + 1)› using Fin.lastCases <;> simp }
  ((Equiv.sumCongr (joinFin t).symm (Equiv.refl Bool)).trans finSucc).trans (joinFin (t + 1))

/-- Canonical embedding `s : Fin (2 * t) → Fin (2 * (t + 1))` skipping the appended in-label
(`Fin.last t`) and appended out-label (`Fin.last t`). -/
def embedSlot (t : ℕ) (k : Fin (2 * t)) : Fin (2 * (t + 1)) := slotSumEquiv t (.inl k)

@[simp] lemma embedSlot_inl (t : ℕ) (i : Fin t) :
    embedSlot t (joinFin t (.inl i)) = joinFin (t + 1) (.inl i.castSucc) := by
  simp [embedSlot, slotSumEquiv]
@[simp] lemma embedSlot_inr (t : ℕ) (j : Fin t) :
    embedSlot t (joinFin t (.inr j)) = joinFin (t + 1) (.inr j.castSucc) := by
  simp [embedSlot, slotSumEquiv]

/-- Extension $\widehat{\sigma} \in \mathfrak{S}_{2(t+1)}$ of a label permutation
$\sigma \in \mathfrak{S}_{2t}$ acting via `embedSlot t` on the original `2 * t` slots and fixing
both newly appended slots. -/
def liftPerm {t : ℕ} (σ : Equiv.Perm (Fin (2 * t))) : Equiv.Perm (Fin (2 * (t + 1))) :=
  (slotSumEquiv t).symm.trans ((Equiv.sumCongr σ (Equiv.refl Bool)).trans (slotSumEquiv t))

@[simp] lemma liftPerm_embedSlot {t : ℕ} (σ : Equiv.Perm (Fin (2 * t))) (k : Fin (2 * t)) :
    liftPerm σ (embedSlot t k) = embedSlot t (σ k) := by simp [liftPerm, embedSlot]

private lemma concatTuple_liftBilabelled_embedSlot {t : ℕ} (ht : 1 ≤ t) (F : BilabelledGraph t t)
    (k : Fin (2 * t)) :
    concatTuple (liftBilabelled ht F).inLabel (liftBilabelled ht F).outLabel (embedSlot t k) =
      concatTuple F.inLabel F.outLabel k := by
  rcases hk : (joinFin t).symm k with i | j
  · rw [(Equiv.symm_apply_eq (joinFin t)).mp hk, embedSlot_inl, concatTuple_inl,
      concatTuple_inl, liftBilabelled_inLabel_castSucc]
  · rw [(Equiv.symm_apply_eq (joinFin t)).mp hk, embedSlot_inr, concatTuple_inr,
      concatTuple_inr, liftBilabelled_outLabel_castSucc]

/-- Left outer atomic diagonal graph $\bigodot_{i=1}^t \boldsymbol{I}^{i, t+1+i} \odot
\boldsymbol{I}^{t+1, t}$ duplicating the `t`-th in-label at slot `t + 1` in `Fin (t + 1)`. -/
def diagLeft (t : ℕ) (ht : 1 ≤ t) : BilabelledGraph (t + 1) (t + 1) where
  Vertex := Fin (t + 1)
  finite := inferInstance
  graph := LoopGraph.bot (Fin (t + 1))
  inLabel := Fin.snoc Fin.castSucc (Fin.castSucc ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩)
  outLabel := id

/-- Right outer atomic diagonal graph $\bigodot_{i=1}^t \boldsymbol{I}^{i, t+1+i} \odot
\boldsymbol{I}^{2t+2, 2t+1}$ duplicating the `t`-th out-label at slot `2t + 2` in `Fin (t + 1)`. -/
def diagRight (t : ℕ) (ht : 1 ≤ t) : BilabelledGraph (t + 1) (t + 1) where
  Vertex := Fin (t + 1)
  finite := inferInstance
  graph := LoopGraph.bot (Fin (t + 1))
  inLabel := id
  outLabel := Fin.snoc Fin.castSucc (Fin.castSucc ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩)

lemma isAtomic_diagLeft (t : ℕ) (ht : 1 ≤ t) : IsAtomic (diagLeft t ht) := fun x ↦ .inr ⟨x, rfl⟩

lemma isAtomic_diagRight (t : ℕ) (ht : 1 ≤ t) : IsAtomic (diagRight t ht) := fun x ↦ .inl ⟨x, rfl⟩

/-- Repaired permutation-lifting identity for `lem:inclusion-plus`: composing
`(liftBilabelled ht F).permAct (liftPerm σ)` on the left with `diagLeft t ht` and on the right
with `diagRight t ht` is bilabelled-isomorphic to `liftBilabelled ht (F.permAct σ)`. -/
theorem liftBilabelled_permAct_iso {t : ℕ} (ht : 1 ≤ t) (σ : Equiv.Perm (Fin (2 * t)))
    (F : BilabelledGraph t t) :
    Nonempty
      ((((diagLeft t ht).series ((liftBilabelled ht F).permAct (liftPerm σ))).series
          (diagRight t ht)).Iso
        (liftBilabelled ht (F.permAct σ))) := by
  let M := (liftBilabelled ht F).permAct (liftPerm σ)
  have hM_in : ∀ i : Fin t, M.inLabel i.castSucc = (F.permAct σ).inLabel i := fun i ↦ by
    change concatTuple (liftBilabelled ht F).inLabel (liftBilabelled ht F).outLabel
        (liftPerm σ (joinFin (t + 1) (.inl i.castSucc))) =
      concatTuple F.inLabel F.outLabel (σ (joinFin t (.inl i)))
    rw [← embedSlot_inl, liftPerm_embedSlot, concatTuple_liftBilabelled_embedSlot]
  have hM_out : ∀ j : Fin t, M.outLabel j.castSucc = (F.permAct σ).outLabel j := fun j ↦ by
    change concatTuple (liftBilabelled ht F).inLabel (liftBilabelled ht F).outLabel
        (liftPerm σ (joinFin (t + 1) (.inr j.castSucc))) =
      concatTuple F.inLabel F.outLabel (σ (joinFin t (.inr j)))
    rw [← embedSlot_inr, liftPerm_embedSlot, concatTuple_liftBilabelled_embedSlot]
  let F' : BilabelledGraph (t + 1) (t + 1) :=
    { Vertex := F.Vertex, finite := F.finite, graph := F.graph,
      inLabel := (liftBilabelled ht (F.permAct σ)).inLabel, outLabel := M.outLabel }
  let fwdL : ((diagLeft t ht).series M).Vertex → F'.Vertex :=
    Quotient.lift (Sum.elim M.inLabel id)
      (seriesSetoid_lift_eq (diagLeft t ht) M M.inLabel id fun _ ↦ rfl)
  let bwdL : F'.Vertex → ((diagLeft t ht).series M).Vertex := fun v ↦ Quotient.mk _ (.inr v)
  have hL_left : ∀ q, bwdL (fwdL q) = q := fun q ↦ Quotient.inductionOn q fun
    | .inl k => (Quotient.sound (Relation.EqvGen.rel _ _ ⟨k, rfl, rfl⟩)).symm | .inr _ => rfl
  let eL : ((diagLeft t ht).series M).Iso F' :=
    { toEquiv := ⟨fwdL, bwdL, hL_left, fun _ ↦ rfl⟩
      map_adj_iff' := fun {q₁ q₂} ↦
        ⟨fun h ↦ ⟨.inr (fwdL q₁), .inr (fwdL q₂), hL_left q₁, hL_left q₂,
            .inr ⟨fwdL q₁, fwdL q₂, rfl, rfl, h⟩⟩,
          by rintro ⟨a, b, ha, hb, ⟨_, _, _, _, hbot⟩ | ⟨_, _, rfl, rfl, huv⟩⟩
             · exact hbot.elim
             · exact ha ▸ hb ▸ huv⟩
      map_inLabel' := fun k ↦ by
        induction k using Fin.lastCases with
        | last => change M.inLabel ((diagLeft t ht).inLabel (Fin.last t)) = _
                  simp only [diagLeft, Fin.snoc_last, hM_in, F', liftBilabelled_inLabel_last]; rfl
        | cast i => change M.inLabel ((diagLeft t ht).inLabel i.castSucc) = _
                    simp only [diagLeft, Fin.snoc_castSucc, hM_in, F',
                      liftBilabelled_inLabel_castSucc]; rfl
      map_outLabel' := fun _ ↦ rfl }
  let fwdR : (F'.series (diagRight t ht)).Vertex → F.Vertex :=
    Quotient.lift (Sum.elim id F'.outLabel)
      (seriesSetoid_lift_eq F' (diagRight t ht) id F'.outLabel fun _ ↦ rfl)
  let bwdR : F.Vertex → (F'.series (diagRight t ht)).Vertex := fun v ↦ Quotient.mk _ (.inl v)
  have hR_left : ∀ q, bwdR (fwdR q) = q := fun q ↦ Quotient.inductionOn q fun
    | .inl _ => rfl | .inr k => Quotient.sound (Relation.EqvGen.rel _ _ ⟨k, rfl, rfl⟩)
  let eR : (F'.series (diagRight t ht)).Iso (liftBilabelled ht (F.permAct σ)) :=
    { toEquiv := ⟨fwdR, bwdR, hR_left, fun _ ↦ rfl⟩
      map_adj_iff' := fun {q₁ q₂} ↦
        ⟨fun h ↦ ⟨.inl (fwdR q₁), .inl (fwdR q₂), hR_left q₁, hR_left q₂,
            .inl ⟨fwdR q₁, fwdR q₂, rfl, rfl, h⟩⟩,
          by rintro ⟨a, b, ha, hb, ⟨_, _, rfl, rfl, huv⟩ | ⟨_, _, _, _, hbot⟩⟩
             · exact ha ▸ hb ▸ huv
             · exact hbot.elim⟩
      map_inLabel' := fun _ ↦ rfl
      map_outLabel' := fun k ↦ by
        induction k using Fin.lastCases with
        | last => change M.outLabel ((diagRight t ht).outLabel (Fin.last t)) = _
                  simp only [diagRight, Fin.snoc_last, hM_out, liftBilabelled_outLabel_last]; rfl
        | cast j => change M.outLabel ((diagRight t ht).outLabel j.castSucc) = _
                    simp only [diagRight, Fin.snoc_castSucc, hM_out,
                      liftBilabelled_outLabel_castSucc]; rfl }
  exact ⟨(isoSeriesLeft (diagRight t ht) eL).trans eR⟩

/-- Counterexample witnessing that the literal outer factors $\boldsymbol{I}^{t+1, s(\sigma(t))}$
and $\boldsymbol{I}^{2t+2, s(\sigma(2t))}$ written in `lasserre-arxiv.tex` (lines 1524–1529) fail
when $\sigma(t) \neq t$ (e.g., `t = 2`, `F = atomicJ 2`, `σ = Equiv.swap (0) (1)`). -/
theorem not_literal_liftBilabelled_permAct_iso :
    let ht : 1 ≤ 2 := by decide
    let σ : Equiv.Perm (Fin (2 * 2)) := Equiv.swap (joinFin 2 (.inl 0)) (joinFin 2 (.inl 1))
    let F := atomicJ 2
    let diag2 : BilabelledGraph 3 3 :=
      (atomicI 3 (joinFin 3 (.inl 0)) (joinFin 3 (.inr 0))).parallel
        (atomicI 3 (joinFin 3 (.inl 1)) (joinFin 3 (.inr 1)))
    let litL := diag2.parallel
      (atomicI 3 (joinFin 3 (.inl (Fin.last 2))) (embedSlot 2 (σ (joinFin 2 (.inl 1)))))
    let litR := diag2.parallel
      (atomicI 3 (joinFin 3 (.inr (Fin.last 2))) (embedSlot 2 (σ (joinFin 2 (.inr 1)))))
    IsEmpty
      ((((litL.series ((liftBilabelled ht F).permAct (liftPerm σ))).series litR).Iso
        (liftBilabelled ht (F.permAct σ)))) := by
  intro ht σ F diag2 litL litR; refine ⟨fun e ↦ ?_⟩
  let A := atomicI 3 (joinFin 3 (.inl (Fin.last 2))) (embedSlot 2 (σ (joinFin 2 (.inl 1))))
  have h1 : litL.inLabel (Fin.last 2) = Quotient.mk _ (.inr (A.inLabel _)) :=
    Quotient.sound (Relation.EqvGen.rel _ _ (.inl ⟨Fin.last 2, rfl, rfl⟩))
  have h2 : litL.inLabel 0 = Quotient.mk _ (.inr (A.inLabel 0)) :=
    Quotient.sound (Relation.EqvGen.rel _ _ (.inl ⟨0, rfl, rfl⟩))
  have h3 : A.inLabel (Fin.last 2) = A.inLabel 0 := by
    simp only [A, atomicI_inLabel]; exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)
  have hlit_in : litL.inLabel (Fin.last 2) = litL.inLabel 0 :=
    h1.trans ((congrArg (Quotient.mk _ ∘ Sum.inr) h3).trans h2.symm)
  have hG_eq :
      ((litL.series ((liftBilabelled ht F).permAct (liftPerm σ))).series litR).inLabel
        (Fin.last 2) =
      ((litL.series ((liftBilabelled ht F).permAct (liftPerm σ))).series litR).inLabel 0 := by
    simp only [BilabelledGraph.series_inLabel]
    exact congrArg (Quotient.mk _ ∘ Sum.inl ∘ Quotient.mk _ ∘ Sum.inl) hlit_in
  have hR_eq := (e.map_inLabel' (Fin.last 2)).symm.trans
    ((congrArg e.toEquiv hG_eq).trans (e.map_inLabel' 0))
  have hv1 : (liftBilabelled ht (F.permAct σ)).inLabel (Fin.last 2) = joinFin 2 (.inl 0) := by
    rw [liftBilabelled_inLabel_last]
    change concatTuple (atomicJ 2).inLabel (atomicJ 2).outLabel (σ (joinFin 2 (.inl 1))) = _
    rw [Equiv.swap_apply_right, concatTuple_inl]; rfl
  have hv0 : (liftBilabelled ht (F.permAct σ)).inLabel 0 = joinFin 2 (.inl 1) := by
    rw [← Fin.castSucc_zero, liftBilabelled_inLabel_castSucc]
    change concatTuple (atomicJ 2).inLabel (atomicJ 2).outLabel (σ (joinFin 2 (.inl 0))) = _
    rw [Equiv.swap_apply_left, concatTuple_inl]; rfl
  rw [hv1, hv0] at hR_eq; exact absurd ((joinFin 2).injective hR_eq) (by decide)

/-- **Lemma `lem:inclusion-plus` (bilabelled form)**: for `1 ≤ t`, lifting any
`F ∈ InLasserrePlus t` by repeating its final in- and out-labels yields an element of
`InLasserrePlus (t + 1)` with identical underlying graph. -/
theorem inLasserrePlus_liftBilabelled {t : ℕ} (ht : 1 ≤ t) {F : BilabelledGraph t t}
    (hF : InLasserrePlus t F) : InLasserrePlus (t + 1) (liftBilabelled ht F) := by
  induction hF with
  | @atomic F hA => exact .atomic (isAtomic_liftBilabelled ht hA)
  | @series F₁ F₂ _ _ ih₁ ih₂ => exact .iso (liftSeriesIso ht F₁ F₂).symm (.series ih₁ ih₂)
  | @parallel F₁ F₂ _ _ ih₁ ih₂ => exact .iso (liftParallelIso ht F₁ F₂).symm (.parallel ih₁ ih₂)
  | @permAct σ F _ ih =>
    obtain ⟨e⟩ := liftBilabelled_permAct_iso ht σ F
    exact .iso e (.series (.series (.atomic (isAtomic_diagLeft t ht)) (.permAct (liftPerm σ) ih))
      (.atomic (isAtomic_diagRight t ht)))
  | @iso F F' e _ ih => exact .iso (isoLift ht e) ih

/-- **Lemma `lem:inclusion` (bilabelled form)**: for `1 ≤ t`, lifting any
`F ∈ InLasserre t` by repeating its final in- and out-labels yields an element of
`InLasserre (t + 1)` with identical underlying graph. -/
theorem inLasserre_liftBilabelled {t : ℕ} (ht : 1 ≤ t) {F : BilabelledGraph t t}
    (hF : InLasserre t F) : InLasserre (t + 1) (liftBilabelled ht F) := by
  induction hF with
  | @atomic F hA => exact .atomic (isAtomic_liftBilabelled ht hA)
  | @series F₁ F₂ _ _ ih₁ ih₂ => exact .iso (liftSeriesIso ht F₁ F₂).symm (.series ih₁ ih₂)
  | @parallelAtomic A F hA _ ih =>
    exact .iso (liftParallelIso ht A F).symm (.parallelAtomic (isAtomic_liftBilabelled ht hA) ih)
  | @permAct σ F _ ih =>
    obtain ⟨e⟩ := liftBilabelled_permAct_iso ht σ F
    exact .iso e (.series (.series (.atomic (isAtomic_diagLeft t ht)) (.permAct (liftPerm σ) ih))
      (.atomic (isAtomic_diagRight t ht)))
  | @iso F F' e _ ih => exact .iso (isoLift ht e) ih

private lemma underlyingSimple_mono_of_lift (C : ∀ t : ℕ, BilabelledGraph t t → Prop)
    (hlift : ∀ (r : ℕ) (hr : 1 ≤ r) {B : BilabelledGraph r r},
      C r B → C (r + 1) (liftBilabelled hr B))
    {t s : ℕ} (ht : 1 ≤ t) (hts : t ≤ s) {U : Type} {F : SimpleGraph U}
    (hF : UnderlyingSimple (C t) F) : UnderlyingSimple (C s) F := by
  have hsucc : ∀ {r : ℕ}, 1 ≤ r → UnderlyingSimple (C r) F → UnderlyingSimple (C (r + 1)) F := by
    rintro r hr (hU | ⟨B, hB, hsimp, ⟨e⟩⟩)
    · exact .inl hU
    · exact .inr ⟨liftBilabelled hr B, hlift r hr hB, hsimp, ⟨e⟩⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts; clear hts
  induction d with
  | zero => simpa using hF
  | succ d ih => exact hsucc (Nat.le_trans ht (Nat.le_add_right t d)) ih

/-- **Lemma `lem:inclusion-plus` (monotonicity in `t`)**: for `1 ≤ t ≤ s`, every simple graph
underlying an element of $\mathcal{L}_t^+$ also underlies an element of $\mathcal{L}_s^+$. -/
theorem underlyingLasserrePlus_mono {t s : ℕ} (ht : 1 ≤ t) (hts : t ≤ s)
    {U : Type} {F : SimpleGraph U} (hF : UnderlyingSimple (InLasserrePlus t) F) :
    UnderlyingSimple (InLasserrePlus s) F :=
  underlyingSimple_mono_of_lift InLasserrePlus (fun _ hr _ ↦ inLasserrePlus_liftBilabelled hr)
    ht hts hF

/-- **Lemma `lem:inclusion` (monotonicity in `t`)**: for `1 ≤ t ≤ s`, every simple graph
underlying an element of $\mathcal{L}_t$ also underlies an element of $\mathcal{L}_s$. -/
theorem underlyingLasserre_mono {t s : ℕ} (ht : 1 ≤ t) (hts : t ≤ s)
    {U : Type} {F : SimpleGraph U} (hF : UnderlyingSimple (InLasserre t) F) :
    UnderlyingSimple (InLasserre s) F :=
  underlyingSimple_mono_of_lift InLasserre (fun _ hr _ ↦ inLasserre_liftBilabelled hr) ht hts hF

end LevelInclusion

end Papers.arxiv_2302_10538
