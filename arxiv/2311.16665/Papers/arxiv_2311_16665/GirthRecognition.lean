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

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2311_16665.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adversary Recognition of Girth and Forest-vs-Non-Forest Card Overlap

This module formalizes the multi-cycle card-overlap bound from Section 3.1, the large-girth
unicyclic lemma, and the Appendix A.2 forest-vs-non-forest card
overlap theorem of Gabriëlle Zwaneveld, *"Recognizing Trees From
Incomplete Decks"*, `arXiv:2311.16665`, under standard Lean axioms. Theorem `\label{thm girth}`
is completed in `Papers/arxiv_2311_16665/GirthMain.lean`.

## Main declarations

* `Papers.arxiv_2311_16665.acard_le_two_of_hasAtLeastTwoCycles`
* `Papers.arxiv_2311_16665.not_hasAtLeastTwoCycles_of_three_mul_girth_ge`
* `Papers.arxiv_2311_16665.not_hasAtLeastTwoCycles_of_egirth_ge`
* `Papers.arxiv_2311_16665.forestCounterexample4`,
  `Papers.arxiv_2311_16665.nonForestCounterexample4`,
  `Papers.arxiv_2311_16665.hasCommonCards_forest_nonForest_fin4`
* `Papers.arxiv_2311_16665.not_hasCommonCards_of_isAcyclic_not_isAcyclic`
* `Papers.arxiv_2311_16665.not_hasCommonCards_of_isAcyclic_not_isAcyclic_ceil`
* `Papers.arxiv_2311_16665.not_hasCommonCards_of_isAcyclic_not_isAcyclic_dvd_three`

## Source correspondence

* `main.tex` (`arXiv:2311.16665`):
  * Lines 184–189: `acard_le_two_of_hasAtLeastTwoCycles`.
  * Lines 518–523: `not_hasAtLeastTwoCycles_of_three_mul_girth_ge`,
    `not_hasAtLeastTwoCycles_of_egirth_ge`.
  * Lines 528–530 & Appendix A.2 lines 760–776:
    `not_hasCommonCards_of_isAcyclic_not_isAcyclic`,
    `not_hasCommonCards_of_isAcyclic_not_isAcyclic_ceil`,
    `not_hasCommonCards_of_isAcyclic_not_isAcyclic_dvd_three`,
    `hasCommonCards_forest_nonForest_fin4`.

## Formalization notes

See `Papers/arxiv_2311_16665/README.md` (`## Formalization Notes`) for the `n = 4` rounding
discrepancy in the prose statement of `\label{forest vs cycle}` (`2 K_2` vs. `K_3 ⊔ K_1`,
sharing `3 > 8 / 3` common cards while satisfying `< 2n / 3 + 1`, formalized in
`hasCommonCards_forest_nonForest_fin4`).
-/

public section

namespace Papers.arxiv_2311_16665

open SimpleGraph

/-! ### 1. Theta Decomposition and Multi-Cycle Card Overlap -/

private lemma isAcyclic_fromEdgeSet_edges_of_isPath {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    (fromEdgeSet {e | e ∈ p.edges}).IsAcyclic := by
  induction p with
  | nil => convert isAcyclic_bot; ext x y; simp
  | @cons a b c hadj q ih =>
    obtain ⟨hq, ha⟩ := (Walk.cons_isPath_iff hadj q).mp hp
    have hsup : fromEdgeSet {e | e ∈ (Walk.cons hadj q).edges} =
        fromEdgeSet {e | e ∈ q.edges} ⊔ edge a b := by
      ext x y
      simp only [fromEdgeSet_adj, Set.mem_ofPred_eq, Walk.edges_cons, List.mem_cons, sup_adj,
        edge_adj, Sym2.eq_iff]; tauto
    rw [hsup]
    refine (ih hq).sup_edge_of_not_reachable fun ⟨w⟩ ↦ ?_
    cases w with
    | nil => exact G.ne_of_adj hadj rfl
    | @cons _ z _ hadj_az _ =>
      exact ha (q.fst_mem_support_of_mem_edges ((fromEdgeSet_adj ..).mp hadj_az).1)

private lemma exists_cycle_cons_of_mem_edges {V : Type*} {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) {e₀ : Sym2 V} (he₀ : e₀ ∈ c.edges) :
    ∃ (x y : V) (hadj : G.Adj x y) (r : G.Walk y x),
      s(x, y) = e₀ ∧ (Walk.cons hadj r).IsCycle ∧
      {e | e ∈ (Walk.cons hadj r).edges} = {e | e ∈ c.edges} := by
  classical
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (c.edges_eq_map_darts ▸ he₀)
  have hx_mem : d.fst ∈ c.support := c.dart_fst_mem_support_of_mem_darts hd
  let c' : G.Walk d.fst d.fst := c.rotate d.fst hx_mem; have hc' : c'.IsCycle := hc.rotate hx_mem
  have hedges' : {e | e ∈ c'.edges} = {e | e ∈ c.edges} :=
    Set.ext fun _ ↦ (c.rotate_edges d.fst hx_mem).perm.mem_iff
  have hd_edge : s(d.fst, d.snd) ∈ c'.edges := (c.rotate_edges d.fst hx_mem).perm.mem_iff.mpr he₀
  rcases hc'.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges hd_edge with hsnd | hpen
  · cases hcons : c' with
    | nil => exact (hc'.ne_nil hcons).elim
    | @cons _ y _ hadj r =>
      cases (by simpa [hcons] using hsnd : d.snd = y)
      exact ⟨d.fst, d.snd, hadj, r, rfl, hcons ▸ hc', hcons ▸ hedges'⟩
  · let cr := c'.reverse; have hcr : cr.IsCycle := hc'.reverse
    have hcr_snd : cr.snd = d.snd := Walk.snd_reverse c' ▸ hpen.symm
    cases hcons : cr with
    | nil => exact (hcr.ne_nil hcons).elim
    | @cons _ y _ hadj r =>
      cases (by simpa [hcons] using hcr_snd : y = d.snd)
      exact ⟨d.fst, d.snd, hadj, r, rfl, hcons ▸ hcr, hcons ▸ Set.ext fun e ↦
        (by simp [cr] : e ∈ cr.edges ↔ e ∈ c'.edges).trans (Set.ext_iff.mp hedges' e)⟩

private lemma exists_edge_diff_of_isCycle_ne {V : Type*} {G : SimpleGraph V}
    {u₁ u₂ : V} {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) (hne : {e | e ∈ c₁.edges} ≠ {e | e ∈ c₂.edges}) :
    ∃ e ∈ c₂.edges, e ∉ c₁.edges := by
  by_contra! hsub
  have ⟨e₀, he₀₁, he₀₂⟩ : ∃ e₀ ∈ c₁.edges, e₀ ∉ c₂.edges := by
    by_contra! hsub'; exact hne (Set.ext fun e ↦ ⟨hsub' e, hsub e⟩)
  obtain ⟨_, _, hadj, r, rfl, hcr, hedges_cr⟩ := exists_cycle_cons_of_mem_edges hc₁ he₀₁
  have hc₂_sub : ∀ e ∈ c₂.edges, e ∈ (fromEdgeSet {e' | e' ∈ r.edges}).edgeSet := fun e he ↦ by
    rw [edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq]
    rcases List.mem_cons.mp ((Set.ext_iff.mp hedges_cr e).mpr (hsub e he)) with rfl | her
    · exact (he₀₂ he).elim
    · exact ⟨her, G.not_isDiag_of_mem_edgeSet (c₂.edges_subset_edgeSet he)⟩
  exact isAcyclic_fromEdgeSet_edges_of_isPath ((Walk.cons_isCycle_iff r hadj).mp hcr).1
    (c₂.transfer _ hc₂_sub) (hc₂.transfer hc₂_sub)

private lemma firstHitPath {V : Type*} {G : SimpleGraph V} {C : Set V}
    {z y : V} (q : G.Walk z y) (hq : q.IsPath) (hz : z ∉ C) (hy : y ∈ C) :
    ∃ (b : V) (q₀ : G.Walk z b), b ∈ C ∧ q₀.IsPath ∧
      (∀ u ∈ q₀.support, u ∈ q.support) ∧ (∀ u ∈ q₀.support, u ∈ C → u = b) := by
  induction q with
  | nil => exact (hz hy).elim
  | @cons z z' y hadj q' ih =>
    obtain ⟨hq', hz_not⟩ := (Walk.cons_isPath_iff hadj q').mp hq
    by_cases hz' : z' ∈ C
    · refine ⟨z', hadj.toWalk, hz', hadj.isPath_toWalk, fun u hu ↦ ?_, fun u hu huC ↦ ?_⟩ <;>
        rcases (by simpa [Adj.toWalk] using hu : u = z ∨ u = z') with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ q'.start_mem_support
      · exact (hz huC).elim
      · rfl
    · obtain ⟨b, q₀, hbC, hq₀_path, hq₀_sub, hq₀_hit⟩ := ih hq' hz' hy
      exact ⟨b, Walk.cons hadj q₀, hbC, hq₀_path.cons (fun h ↦ hz_not (hq₀_sub z h)),
        fun u hu ↦ (List.mem_cons.mp hu).elim (· ▸ List.mem_cons_self)
          fun h ↦ List.mem_cons_of_mem _ (hq₀_sub u h),
        fun u hu huC ↦ (List.mem_cons.mp hu).elim (fun h ↦ (hz (h ▸ huC)).elim)
          fun h ↦ hq₀_hit u h huC⟩

private lemma extractEarFromPath {V : Type*} {G : SimpleGraph V}
    {u₁ : V} {c₁ : G.Walk u₁ u₁} {x y : V} (R : G.Walk x y) (hR : R.IsPath)
    (hx : x ∈ c₁.support) (hy : y ∈ c₁.support) (he : ∃ e ∈ R.edges, e ∉ c₁.edges) :
    ∃ (a b : V) (P₃ : G.Walk a b), a ≠ b ∧ a ∈ c₁.support ∧ b ∈ c₁.support ∧ P₃.IsPath ∧
      (∀ z ∈ P₃.support, z ∈ c₁.support → z = a ∨ z = b) ∧ (∀ e ∈ P₃.edges, e ∉ c₁.edges) := by
  induction R with
  | nil => obtain ⟨_, h, _⟩ := he; simp at h
  | @cons x z y hadj R' ih =>
    obtain ⟨hR', hx_not⟩ := (Walk.cons_isPath_iff hadj R').mp hR
    by_cases hz : z ∈ c₁.support
    · by_cases hxz_edge : s(x, z) ∈ c₁.edges
      · obtain ⟨e, he_mem, he_not⟩ := he
        exact ih hR' hz hy
          ⟨e, (List.mem_cons.mp he_mem).resolve_left fun h ↦ he_not (h ▸ hxz_edge), he_not⟩
      · exact ⟨x, z, hadj.toWalk, G.ne_of_adj hadj, hx, hz, hadj.isPath_toWalk,
          fun w hw _ ↦ by simpa [Adj.toWalk] using hw, fun e he_mem ↦ by
            obtain rfl : e = s(x, z) := by simpa [Adj.toWalk] using he_mem
            exact hxz_edge⟩
    · obtain ⟨b, q₀, hbC, hq₀_path, hq₀_sub, hq₀_hit⟩ :=
        firstHitPath (C := {v | v ∈ c₁.support}) R' hR' hz hy
      have hx_not_q₀ : x ∉ q₀.support := fun h ↦ hx_not (hq₀_sub x h)
      let P₃ : G.Walk x b := Walk.cons hadj q₀
      have hP₃_path : P₃.IsPath := hq₀_path.cons hx_not_q₀
      have hint : ∀ w ∈ P₃.support, w ∈ c₁.support → w = x ∨ w = b := fun w hw hwC ↦
        (List.mem_cons.mp hw).elim Or.inl fun hw' ↦ Or.inr (hq₀_hit w hw' hwC)
      refine ⟨x, b, P₃, fun h ↦ hx_not_q₀ (h ▸ q₀.end_mem_support), hx, hbC, hP₃_path, hint, ?_⟩
      rintro ⟨u, v⟩ he_P₃ he_c₁
      have huv_ne : u ≠ v := G.ne_of_adj (P₃.adj_of_mem_edges he_P₃)
      have hxb_eq : s(u, v) = s(x, b) := by
        rcases hint u (P₃.fst_mem_support_of_mem_edges he_P₃)
            (c₁.fst_mem_support_of_mem_edges he_c₁) with rfl | rfl <;>
          rcases hint v (P₃.snd_mem_support_of_mem_edges he_P₃)
            (c₁.snd_mem_support_of_mem_edges he_c₁) with rfl | rfl
        · exact (huv_ne rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (huv_ne rfl).elim
      have hlen1 := hP₃_path.length_eq_one_of_mem_edges (hxb_eq ▸ he_P₃)
      have hzb : z = b := Walk.eq_of_length_eq_zero
        (by dsimp only [P₃] at hlen1; simp only [Walk.length_cons] at hlen1; omega : q₀.length = 0)
      exact hz (hzb ▸ hbC)

private lemma mem_edges_of_length_eq_one {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hlen : p.length = 1) : s(a, b) ∈ p.edges := by
  cases p with
  | nil => simp at hlen
  | @cons _ _ _ _ q =>
    cases Walk.eq_of_length_eq_zero (by simp only [Walk.length_cons] at hlen; omega : q.length = 0)
    simp

private lemma isCycle_append_ear {V : Type*} {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    {P R : G.Walk a b} (hP : P.IsPath) (hR : R.IsPath)
    (hdisj : ∀ i ∈ P.support, ∀ j ∈ R.support, i = j → i = a ∨ i = b)
    (hno_common_edge : ¬ (s(a, b) ∈ P.edges ∧ s(a, b) ∈ R.edges)) :
    (P.append R.reverse).IsCycle := by
  refine hP.isCycle_append hR.reverse (List.disjoint_left.mpr fun z hzP hzR ↦ ?_) ?_
  · have hza : z ≠ a := fun h ↦
      ((List.nodup_cons.mp (P.cons_tail_support ▸ hP.support_nodup)).1 (h ▸ hzP))
    have hzb : z ≠ b := fun h ↦
      ((List.nodup_cons.mp (R.reverse.cons_tail_support ▸ hR.reverse.support_nodup)).1 (h ▸ hzR))
    have hzR_mem : z ∈ R.support := by
      have hm := List.mem_of_mem_tail hzR; rwa [Walk.support_reverse, List.mem_reverse] at hm
    exact (hdisj z (List.mem_of_mem_tail hzP) z hzR_mem rfl).elim hza hzb
  · by_contra! hle
    have hP_pos : 0 < P.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hab)
    have hR_pos : 0 < R.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hab)
    rw [Walk.length_reverse] at hle
    exact hno_common_edge ⟨mem_edges_of_length_eq_one P (by omega),
      mem_edges_of_length_eq_one R (by omega)⟩

private lemma exists_theta_of_two_cycles_inter_two {V : Type*} {G : SimpleGraph V}
    {u₁ u₂ : V} {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂} (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    (hne : {e | e ∈ c₁.edges} ≠ {e | e ∈ c₂.edges}) {v₁ v₂ : V} (hv_ne : v₁ ≠ v₂)
    (hv₁₁ : v₁ ∈ c₁.support) (hv₁₂ : v₁ ∈ c₂.support)
    (hv₂₁ : v₂ ∈ c₁.support) (hv₂₂ : v₂ ∈ c₂.support) :
    ∃ (a b : V) (P₁ P₂ P₃ : G.Walk a b), a ≠ b ∧ P₁.IsPath ∧ P₂.IsPath ∧ P₃.IsPath ∧
      (P₁.append P₂.reverse).IsCycle ∧ (P₁.append P₃.reverse).IsCycle ∧
      (P₂.append P₃.reverse).IsCycle ∧
      (∀ i ∈ P₁.support, ∀ j ∈ P₂.support, i = j → i = a ∨ i = b) ∧
      (∀ i ∈ P₁.support, ∀ j ∈ P₃.support, i = j → i = a ∨ i = b) ∧
      (∀ i ∈ P₂.support, ∀ j ∈ P₃.support, i = j → i = a ∨ i = b) := by
  classical
  obtain ⟨e₂, he₂_c₂, he₂_not_c₁⟩ := exists_edge_diff_of_isCycle_ne hc₁ hc₂ hne
  let c₂' : G.Walk v₁ v₁ := c₂.rotate v₁ hv₁₂; have hc₂' : c₂'.IsCycle := hc₂.rotate hv₁₂
  have hv₂_c₂' : v₂ ∈ c₂'.support := (c₂.mem_support_rotate_iff v₁ hv₁₂).mpr hv₂₂
  let R₁ := c₂'.takeUntil v₂ hv₂_c₂'; let R₂ := c₂'.dropUntil v₂ hv₂_c₂'
  have he₂_split : e₂ ∈ R₁.edges ∨ e₂ ∈ R₂.edges := by
    have he₂_c₂' : e₂ ∈ c₂'.edges := (c₂.rotate_edges v₁ hv₁₂).perm.mem_iff.mpr he₂_c₂
    rwa [← c₂'.take_spec hv₂_c₂', Walk.edges_append, List.mem_append] at he₂_c₂'
  obtain ⟨a, b, P₃, hab, ha, hb, hP₃, hint₃, hedges₃⟩ := he₂_split.elim
    (fun h ↦ extractEarFromPath R₁ (hc₂'.isPath_takeUntil hv₂_c₂') hv₁₁ hv₂₁ ⟨e₂, h, he₂_not_c₁⟩)
    fun h ↦ extractEarFromPath R₂
      (((c₂'.take_spec hv₂_c₂').symm ▸ hc₂').isPath_of_append_right (Walk.not_nil_of_ne hv_ne))
      hv₂₁ hv₁₁ ⟨e₂, h, he₂_not_c₁⟩
  let c₁' : G.Walk a a := c₁.rotate a ha; have hc₁' : c₁'.IsCycle := hc₁.rotate ha
  have hb_c₁' : b ∈ c₁'.support := (c₁.mem_support_rotate_iff a ha).mpr hb
  let P₁ : G.Walk a b := c₁'.takeUntil b hb_c₁'
  let Q₂ : G.Walk b a := c₁'.dropUntil b hb_c₁'
  let P₂ : G.Walk a b := Q₂.reverse
  have hcat₁ : P₁.append Q₂ = c₁' := c₁'.take_spec hb_c₁'
  have hP₁ : P₁.IsPath := hc₁'.isPath_takeUntil hb_c₁'
  have hP₂ : P₂.IsPath :=
    ((hcat₁.symm ▸ hc₁').isPath_of_append_right (Walk.not_nil_of_ne hab)).reverse
  have hdisj₁₂ : ∀ i ∈ P₁.support, ∀ j ∈ P₂.support, i = j → i = a ∨ i = b := by
    rintro i hi₁ _ hi₂ rfl; by_contra! hne_ab
    have hi₁_t := (List.mem_cons.mp (P₁.cons_tail_support ▸ hi₁)).resolve_left hne_ab.1
    simp only [P₂, Walk.support_reverse, List.mem_reverse] at hi₂
    have hi₂_t := (List.mem_cons.mp (Q₂.cons_tail_support ▸ hi₂)).resolve_left hne_ab.2
    exact List.disjoint_of_nodup_append
      (by rw [← Walk.tail_support_append, hcat₁]; exact hc₁'.support_nodup) hi₁_t hi₂_t
  have hdisj₁₃ : ∀ i ∈ P₁.support, ∀ j ∈ P₃.support, i = j → i = a ∨ i = b :=
    fun i hi₁ _ hi₃ heq ↦ hint₃ i (heq ▸ hi₃)
      ((c₁.mem_support_rotate_iff a ha).mp (c₁'.support_takeUntil_subset_support hb_c₁' hi₁))
  have hdisj₂₃ : ∀ i ∈ P₂.support, ∀ j ∈ P₃.support, i = j → i = a ∨ i = b :=
    fun i hi₂ _ hi₃ heq ↦ hint₃ i (heq ▸ hi₃) ((c₁.mem_support_rotate_iff a ha).mp
      (c₁'.support_dropUntil_subset_support hb_c₁' (by simpa [P₂] using hi₂)))
  exact ⟨a, b, P₁, P₂, P₃, hab, hP₁, hP₂, hP₃,
    by simpa [P₂, Walk.reverse_reverse, hcat₁] using hc₁',
    isCycle_append_ear hab hP₁ hP₃ hdisj₁₃ (fun ⟨h1, h3⟩ ↦ hedges₃ _ h3
      ((c₁.rotate_edges a ha).perm.mem_iff.mp (c₁'.edges_takeUntil_subset_edges hb_c₁' h1))),
    isCycle_append_ear hab hP₂ hP₃ hdisj₂₃ (fun ⟨h2, h3⟩ ↦ hedges₃ _ h3
      ((c₁.rotate_edges a ha).perm.mem_iff.mp (c₁'.edges_dropUntil_subset_edges hb_c₁'
        (by simpa [P₂] using h2)))),
    hdisj₁₂, hdisj₁₃, hdisj₂₃⟩

private lemma liftWalkDeleteVertex_isCycle {V : Type*} {G : SimpleGraph V} {w u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hu : u ≠ w) (hw : w ∉ c.support) :
    (liftWalkDeleteVertex c hu hu hw).IsCycle := by
  let c' := liftWalkDeleteVertex c hu hu hw
  have h3 : 3 ≤ c'.length := (liftWalkDeleteVertex_length c hu hu hw) ▸ hc.three_le_length
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, h3⟩
  rw [Walk.isPath_def, c'.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega))]
  exact List.Nodup.of_map Subtype.val
    ((by rw [List.map_tail, liftWalkDeleteVertex_support_map] :
      c'.support.tail.map Subtype.val = c.support.tail) ▸ hc.support_nodup)

/-- Deleting a vertex leaves a graph acyclic only if that vertex lies on every cycle. -/
theorem mem_cycle_support_of_isAcyclic_deleteVertex {V : Type*} {G : SimpleGraph V}
    {u w : V} {c : G.Walk u u} (hc : c.IsCycle) (hacyc : (G.deleteVertex w).IsAcyclic) :
    w ∈ c.support := by
  by_contra hw
  exact hacyc _ (liftWalkDeleteVertex_isCycle hc
    (fun h ↦ hw (by subst h; exact c.start_mem_support)) hw)

/-- Any graph containing at least two distinct cycles has at most `2` vertices whose
vertex-deleted cards are acyclic. -/
theorem acard_le_two_of_hasAtLeastTwoCycles {V : Type*} {G : SimpleGraph V}
    (h2 : HasAtLeastTwoCycles G) :
    {w : V | (G.deleteVertex w).IsAcyclic}.ncard ≤ 2 := by
  classical
  obtain ⟨E₁, E₂, hne, hE₁, hE₂⟩ := hasAtLeastTwoCycles_iff.mp h2
  obtain ⟨u₁, c₁, hc₁, rfl⟩ := isCycleEdgeSet_iff.mp hE₁
  obtain ⟨u₂, c₂, hc₂, rfl⟩ := isCycleEdgeSet_iff.mp hE₂
  set A : Set V := {w : V | (G.deleteVertex w).IsAcyclic}
  have hA_fin : A.Finite :=
    c₁.support.finite_toSet.subset fun _ hw ↦ mem_cycle_support_of_isAcyclic_deleteVertex hc₁ hw
  by_contra! hgt
  obtain ⟨B, hBA, hBcard⟩ := Set.exists_subset_card_eq (s := A) (by omega : 3 ≤ A.ncard)
  have hBfin : B.Finite := hA_fin.subset hBA
  obtain ⟨w₁, w₂, w₃, hw₁₂, hw₁₃, hw₂₃, hB_eq⟩ :=
    Finset.card_eq_three.mp (by rw [← Set.ncard_coe_finset, hBfin.coe_toFinset]; exact hBcard)
  have hmemB : ∀ x ∈ ({w₁, w₂, w₃} : Finset V), x ∈ A := fun x hx ↦
    hBA ((hBfin.mem_toFinset).mp (hB_eq ▸ hx))
  have hw₁A := hmemB w₁ (by simp); have hw₂A := hmemB w₂ (by simp); have hw₃A := hmemB w₃ (by simp)
  obtain ⟨a, b, P₁, P₂, P₃, _, _, _, _, hC₁₂, hC₁₃, hC₂₃, hd₁₂, hd₁₃, hd₂₃⟩ :=
    exists_theta_of_two_cycles_inter_two hc₁ hc₂ hne hw₁₂
      (mem_cycle_support_of_isAcyclic_deleteVertex hc₁ hw₁A)
      (mem_cycle_support_of_isAcyclic_deleteVertex hc₂ hw₁A)
      (mem_cycle_support_of_isAcyclic_deleteVertex hc₁ hw₂A)
      (mem_cycle_support_of_isAcyclic_deleteVertex hc₂ hw₂A)
  have hin_ab : ∀ w : V, (G.deleteVertex w).IsAcyclic → w = a ∨ w = b := fun w hwA ↦ by
    have h12 : w ∈ P₁.support ∨ w ∈ P₂.support := by
      simpa [Walk.mem_support_append_iff, Walk.support_reverse] using
        mem_cycle_support_of_isAcyclic_deleteVertex hC₁₂ hwA
    have h13 : w ∈ P₁.support ∨ w ∈ P₃.support := by
      simpa [Walk.mem_support_append_iff, Walk.support_reverse] using
        mem_cycle_support_of_isAcyclic_deleteVertex hC₁₃ hwA
    have h23 : w ∈ P₂.support ∨ w ∈ P₃.support := by
      simpa [Walk.mem_support_append_iff, Walk.support_reverse] using
        mem_cycle_support_of_isAcyclic_deleteVertex hC₂₃ hwA
    exact h12.elim
      (fun h1 ↦ h23.elim (fun h2 ↦ hd₁₂ w h1 w h2 rfl) (fun h3 ↦ hd₁₃ w h1 w h3 rfl))
      (fun h2 ↦ h13.elim (fun h1 ↦ hd₁₂ w h1 w h2 rfl) (fun h3 ↦ hd₂₃ w h2 w h3 rfl))
  rcases hin_ab w₁ hw₁A with rfl | rfl <;> rcases hin_ab w₂ hw₂A with rfl | rfl <;>
    rcases hin_ab w₃ hw₃A with rfl | rfl <;> simp_all

/-! ### 2. Large Girth Implies At Most One Cycle -/

/-- Every `n`-vertex graph whose girth satisfies `2 * n + 3 ≤ 3 * G.girth` (i.e. girth at least
`2n / 3 + 1`) contains at most one cycle. -/
theorem not_hasAtLeastTwoCycles_of_three_mul_girth_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hg : 2 * Fintype.card V + 3 ≤ 3 * G.girth) :
    ¬ HasAtLeastTwoCycles G := by
  classical
  intro h2
  obtain ⟨E₁, E₂, hne, hE₁, hE₂⟩ := hasAtLeastTwoCycles_iff.mp h2
  obtain ⟨u₁, c₁, hc₁, rfl⟩ := isCycleEdgeSet_iff.mp hE₁
  obtain ⟨u₂, c₂, hc₂, rfl⟩ := isCycleEdgeSet_iff.mp hE₂
  have hg₁ := hc₁.girth_le_length; have hg₂ := hc₂.girth_le_length
  by_cases hinter : (c₁.support.toFinset ∩ c₂.support.toFinset).card ≤ 1
  · have hunion := Finset.card_le_univ (c₁.support.toFinset ∪ c₂.support.toFinset)
    have hinc := Finset.card_union_add_card_inter c₁.support.toFinset c₂.support.toFinset
    rw [support_toFinset_card_of_isCycle hc₁, support_toFinset_card_of_isCycle hc₂] at hinc; omega
  · obtain ⟨v₁, hv₁, v₂, hv₂, hv_ne⟩ := Finset.one_lt_card.mp
      (by omega : 1 < (c₁.support.toFinset ∩ c₂.support.toFinset).card)
    rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hv₁ hv₂
    obtain ⟨a, b, P₁, P₂, P₃, hab, hP₁, hP₂, hP₃, hC₁₂, hC₁₃, hC₂₃, hd₁₂, hd₁₃, hd₂₃⟩ :=
      exists_theta_of_two_cycles_inter_two hc₁ hc₂ hne hv_ne hv₁.1 hv₁.2 hv₂.1 hv₂.2
    have hI_card : ∀ (P : G.Walk a b), P.IsPath →
        (P.support.toFinset \ {a, b}).card + 1 = P.length := fun P hP ↦ by
      have hsdiff := Finset.card_sdiff_add_card_eq_card (s := {a, b}) (t := P.support.toFinset)
        fun x hx ↦ List.mem_toFinset.mpr ((Finset.mem_insert.mp hx).elim (· ▸ P.start_mem_support)
          fun hxb ↦ Finset.mem_singleton.mp hxb ▸ P.end_mem_support)
      rw [List.toFinset_card_of_nodup hP.support_nodup, Walk.length_support,
        Finset.card_pair hab] at hsdiff; omega
    have hdisj_I : ∀ {P Q : G.Walk a b},
        (∀ i ∈ P.support, ∀ j ∈ Q.support, i = j → i = a ∨ i = b) →
        Disjoint (P.support.toFinset \ {a, b}) (Q.support.toFinset \ {a, b}) :=
      fun hd ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        rw [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
        exact hx₁.2 (hd x hx₁.1 x hx₂.1 rfl)
    have hcI₁ := hI_card P₁ hP₁; have hcI₂ := hI_card P₂ hP₂; have hcI₃ := hI_card P₃ hP₃
    have htot := Finset.card_le_univ
      (({a, b} ∪ (P₁.support.toFinset \ {a, b})) ∪
        ((P₂.support.toFinset \ {a, b}) ∪ (P₃.support.toFinset \ {a, b})))
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, Finset.disjoint_sdiff⟩,
         Finset.disjoint_union_right.mpr ⟨hdisj_I hd₁₂, hdisj_I hd₁₃⟩⟩),
      Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.card_union_of_disjoint (hdisj_I hd₂₃), Finset.card_pair hab] at htot
    have hL₁₂ : G.girth ≤ P₁.length + P₂.length := by
      simpa [Walk.length_append, Walk.length_reverse] using hC₁₂.girth_le_length
    have hL₁₃ : G.girth ≤ P₁.length + P₃.length := by
      simpa [Walk.length_append, Walk.length_reverse] using hC₁₃.girth_le_length
    have hL₂₃ : G.girth ≤ P₂.length + P₃.length := by
      simpa [Walk.length_append, Walk.length_reverse] using hC₂₃.girth_le_length
    omega

/-- Extended-girth (`egirth`) formulation: any `n`-vertex graph with
`(2 * n + 2) / 3 + 1 ≤ G.egirth` contains at most one cycle. -/
theorem not_hasAtLeastTwoCycles_of_egirth_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hg : (((2 * Fintype.card V + 2) / 3 + 1 : ℕ) : ℕ∞) ≤ G.egirth) :
    ¬ HasAtLeastTwoCycles G := by
  by_cases hacyc : G.IsAcyclic
  · rw [hasAtLeastTwoCycles_iff]; rintro ⟨E₁, _, _, hE₁, _⟩
    obtain ⟨_, c₁, hc₁, _⟩ := isCycleEdgeSet_iff.mp hE₁; exact hacyc c₁ hc₁
  · apply not_hasAtLeastTwoCycles_of_three_mul_girth_ge
    have hcast : (G.girth : ℕ∞) = G.egirth := ENat.natCast_toNat (egirth_eq_top.not.mpr hacyc)
    rw [← hcast, Nat.cast_le] at hg; omega

/-! ### 3. Single-Cycle Graph Structure and Cycle Branches -/

/-- In a graph with at most one cycle, any two simple cycles have the same edge set. -/
theorem edges_eq_of_isCycle_of_not_hasAtLeastTwoCycles {V : Type*} {G : SimpleGraph V}
    (h1 : ¬ HasAtLeastTwoCycles G) {u₁ u₂ : V}
    {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂} (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) :
    {e | e ∈ c₁.edges} = {e | e ∈ c₂.edges} := by
  by_contra hne
  exact h1 (hasAtLeastTwoCycles_iff.mpr ⟨_, _, hne,
    isCycleEdgeSet_iff.mpr ⟨u₁, c₁, hc₁, rfl⟩, isCycleEdgeSet_iff.mpr ⟨u₂, c₂, hc₂, rfl⟩⟩)

private lemma mem_support_iff_exists_mem_edges_of_isCycle {V : Type*} {G : SimpleGraph V}
    {u x : V} {c : G.Walk u u} (hc : c.IsCycle) :
    x ∈ c.support ↔ ∃ y : V, s(x, y) ∈ c.edges := by
  classical
  exact ⟨fun hx ↦ ⟨(c.rotate x hx).snd, (c.rotate_edges x hx).perm.mem_iff.mp
    (Walk.mk_start_snd_mem_edges (hc.rotate hx).not_nil)⟩,
    fun ⟨_, hxy⟩ ↦ c.fst_mem_support_of_mem_edges hxy⟩

/-- In a graph with at most one cycle, any two simple cycles have the same vertex support. -/
theorem mem_support_iff_of_isCycle_of_not_hasAtLeastTwoCycles {V : Type*} {G : SimpleGraph V}
    (h1 : ¬ HasAtLeastTwoCycles G) {u₁ u₂ x : V}
    {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂} (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) :
    x ∈ c₁.support ↔ x ∈ c₂.support := by
  have he := edges_eq_of_isCycle_of_not_hasAtLeastTwoCycles h1 hc₁ hc₂
  rw [mem_support_iff_exists_mem_edges_of_isCycle hc₁,
    mem_support_iff_exists_mem_edges_of_isCycle hc₂]
  exact exists_congr fun y ↦ Set.ext_iff.mp he s(x, y)

private lemma length_eq_girth_of_isCycle_of_not_hasAtLeastTwoCycles {V : Type*} {G : SimpleGraph V}
    (h1 : ¬ HasAtLeastTwoCycles G) {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    c.length = G.girth := by
  classical
  obtain ⟨_, c₀, hc₀, hg₀⟩ := exists_girth_eq_length.mpr (fun h ↦ h c hc)
  have hfin : c.support.toFinset = c₀.support.toFinset := Finset.ext fun x ↦ by
    simp only [List.mem_toFinset]
    exact mem_support_iff_of_isCycle_of_not_hasAtLeastTwoCycles h1 hc hc₀
  have hcard := congrArg Finset.card hfin
  rwa [support_toFinset_card_of_isCycle hc, support_toFinset_card_of_isCycle hc₀, ← hg₀] at hcard

private lemma isAcyclic_deleteVertex_iff_mem_cycle {V : Type*} {G : SimpleGraph V}
    (h1 : ¬ HasAtLeastTwoCycles G) {u : V} {c : G.Walk u u} (hc : c.IsCycle) (w : V) :
    (G.deleteVertex w).IsAcyclic ↔ w ∈ c.support := by
  refine ⟨mem_cycle_support_of_isAcyclic_deleteVertex hc, fun hw v c_del hc_del ↦ ?_⟩
  have hc' : (c_del.map (deleteVertexHom G w)).IsCycle := hc_del.map Subtype.val_injective
  have hw_c' := (mem_support_iff_of_isCycle_of_not_hasAtLeastTwoCycles h1 hc hc').mp hw
  rw [Walk.support_map, List.mem_map] at hw_c'
  obtain ⟨⟨_, hx_ne⟩, _, hxw⟩ := hw_c'; exact hx_ne hxw

private lemma girth_deleteVertex_eq_of_not_isAcyclic {V : Type*} {G : SimpleGraph V}
    (h1 : ¬ HasAtLeastTwoCycles G) {u : V} {c : G.Walk u u} (hc : c.IsCycle) {w : V}
    (hnot_acyc : ¬ (G.deleteVertex w).IsAcyclic) :
    (G.deleteVertex w).girth = G.girth := by
  have hw_not := (isAcyclic_deleteVertex_iff_mem_cycle h1 hc w).not.mp hnot_acyc
  have hu : u ≠ w := fun h ↦ hw_not (h ▸ c.start_mem_support)
  have hle₁ : (G.deleteVertex w).girth ≤ G.girth :=
    (liftWalkDeleteVertex_isCycle hc hu hw_not).girth_le_length.trans_eq
      ((liftWalkDeleteVertex_length c hu hu hw_not).trans
        (length_eq_girth_of_isCycle_of_not_hasAtLeastTwoCycles h1 hc))
  obtain ⟨_, c_del, hc_del, hg_del⟩ := exists_girth_eq_length.mpr hnot_acyc
  have hle₂ : G.girth ≤ (G.deleteVertex w).girth := by
    have h := (hc_del.map (f := deleteVertexHom G w) Subtype.val_injective).girth_le_length
    rwa [Walk.length_map, ← hg_del] at h
  omega

/-- In a finite graph with at most one cycle containing a cycle, `e(G) + κ_G = |V| + 1`. -/
theorem card_edgeFinset_add_card_connectedComponent_of_single_cycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h1 : ¬ HasAtLeastTwoCycles G) {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    G.edgeFinset.card + Nat.card G.ConnectedComponent = Fintype.card V + 1 := by
  classical
  cases hcons : c with
  | nil => exact (hc.ne_nil hcons).elim
  | @cons _ b _ hadj p =>
    rw [hcons] at hc; obtain ⟨_, hub_not⟩ := (Walk.cons_isCycle_iff p hadj).mp hc
    let G' : SimpleGraph V := G.deleteEdges {s(u, b)}
    have hG'_le : G' ≤ G := G.deleteEdges_le _
    have hG'_acyc : G'.IsAcyclic := fun x c' hc' ↦ by
      have he := edges_eq_of_isCycle_of_not_hasAtLeastTwoCycles h1 hc (hc'.mapLe hG'_le)
      have hub_mem : s(u, b) ∈ (c'.mapLe hG'_le).edges := (Set.ext_iff.mp he _).mp (by simp)
      rw [Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id] at hub_mem
      have hedge := c'.edges_subset_edgeSet hub_mem; simp [G', edgeSet_deleteEdges] at hedge
    have hbu_G' : G'.Reachable b u := ⟨p.transfer G' fun e he ↦ by
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨p.edges_subset_edgeSet he, fun h ↦ hub_not (h ▸ he)⟩⟩
    have walk_G' : ∀ {x y : V}, G.Walk x y → G'.Reachable x y := by
      intro x y w; induction w with
      | nil => exact Reachable.refl _
      | @cons x₁ y₁ _ hadj₁ _ ih =>
        refine Reachable.trans ?_ ih
        by_cases heq : s(x₁, y₁) = s(u, b)
        · exact (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hbu_G'.symm)
            (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hbu_G')
        · exact Adj.reachable (by rw [deleteEdges_adj, Set.mem_singleton_iff]; exact ⟨hadj₁, heq⟩)
    have hcomp_eq := Nat.card_congr (Equiv.ofBijective (ConnectedComponent.map (Hom.ofLE hG'_le))
      ⟨fun c₁ c₂ h ↦ ConnectedComponent.ind₂
        (fun _ _ h ↦ ConnectedComponent.sound (walk_G' (ConnectedComponent.eq.mp h).some)) c₁ c₂ h,
       ConnectedComponent.ind fun x ↦ ⟨G'.connectedComponentMk x, rfl⟩⟩)
    have hedge_eq : G'.edgeSet.ncard + 1 = G.edgeFinset.card := by
      rw [← (by rw [← Set.ncard_coe_finset G.edgeFinset, G.coe_edgeFinset] :
        G.edgeSet.ncard = G.edgeFinset.card),
        show G'.edgeSet = G.edgeSet \ {s(u, b)} from edgeSet_deleteEdges _]
      exact Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.mpr hadj)
    have hacyc_eq := hG'_acyc.ncard_edgeSet_add_card_connectedComponent
    rw [hcomp_eq, Nat.card_eq_fintype_card (α := V)] at hacyc_eq; omega

/-- A degree-`2` cycle vertex has exactly its two cycle neighbors in its neighbor finset. -/
theorem neighborFinset_eq_of_mem_cycle_degree_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hw : w ∈ c.support) (hdeg : G.degree w = 2) :
    G.neighborFinset w = {(c.rotate w hw).snd, (c.rotate w hw).penultimate} := by
  let c' := c.rotate w hw; have hc' : c'.IsCycle := hc.rotate hw
  refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
  · rw [G.mem_neighborFinset]
    exact (Finset.mem_insert.mp hz).elim (· ▸ c'.adj_snd hc'.not_nil) fun hz₂ ↦
      Finset.mem_singleton.mp hz₂ ▸ (c'.adj_penultimate hc'.not_nil).symm
  · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hc'.snd_ne_penultimate]

private lemma adj_neighbors_reachable_of_mem_cycle_degree_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hw : w ∈ c.support) (hdeg : G.degree w = 2)
    (a b : {z : V // z ≠ w}) (ha : G.Adj w a.1) (hb : G.Adj w b.1) :
    (G.deleteVertex w).Reachable a b := by
  classical
  let c' : G.Walk w w := c.rotate w hw; have hc' : c'.IsCycle := hc.rotate hw
  have hlen3 := hc'.three_le_length
  have hnbhd := neighborFinset_eq_of_mem_cycle_degree_two hc hw hdeg
  cases hcons : c' with
  | nil => exact (hc'.ne_nil hcons).elim
  | @cons _ x₁ _ hadj₁ p =>
    have hp_path : p.IsPath := ((Walk.cons_isCycle_iff p hadj₁).mp (hcons ▸ hc')).1
    cases hrev : p.reverse with
    | nil =>
      have hp0 : p.length = 0 := by simpa using congrArg Walk.length hrev
      have : c'.length = 1 := by simp [hcons, hp0]
      omega
    | @cons _ x₂ _ hadj₂ r =>
      have hx₁_ne : x₁ ≠ w := (G.ne_of_adj hadj₁).symm
      have hx₂_ne : x₂ ≠ w := (G.ne_of_adj hadj₂).symm
      rw [show (c.rotate w hw).snd = x₁ by simp [c', hcons], show (c.rotate w hw).penultimate = x₂
        by rw [← Walk.snd_reverse]; change c'.reverse.snd = x₂; simp [hcons, hrev]] at hnbhd
      have hw_not_r : w ∉ r.reverse.support := by
        have hrev_path := hp_path.reverse; rw [hrev, Walk.cons_isPath_iff] at hrev_path
        rw [Walk.support_reverse, List.mem_reverse]; exact hrev_path.2
      have hr_reach : (G.deleteVertex w).Reachable ⟨x₁, hx₁_ne⟩ ⟨x₂, hx₂_ne⟩ :=
        ⟨liftWalkDeleteVertex r.reverse hx₁_ne hx₂_ne hw_not_r⟩
      have ha_mem : a.1 ∈ ({x₁, x₂} : Finset V) := hnbhd ▸ (G.mem_neighborFinset w a.1).mpr ha
      have hb_mem : b.1 ∈ ({x₁, x₂} : Finset V) := hnbhd ▸ (G.mem_neighborFinset w b.1).mpr hb
      rcases Finset.mem_insert.mp ha_mem with ha₁ | ha₂ <;>
        rcases Finset.mem_insert.mp hb_mem with hb₁ | hb₂
      · exact Subtype.ext (ha₁.trans hb₁.symm) ▸ Reachable.refl _
      · exact (Subtype.ext ha₁ : a = ⟨x₁, hx₁_ne⟩) ▸
          (Subtype.ext (Finset.mem_singleton.mp hb₂) : b = ⟨x₂, hx₂_ne⟩) ▸ hr_reach
      · exact (Subtype.ext (Finset.mem_singleton.mp ha₂) : a = ⟨x₂, hx₂_ne⟩) ▸
          (Subtype.ext hb₁ : b = ⟨x₁, hx₁_ne⟩) ▸ hr_reach.symm
      · exact Subtype.ext ((Finset.mem_singleton.mp ha₂).trans
          (Finset.mem_singleton.mp hb₂).symm) ▸ Reachable.refl _

/-- Deleting a degree-`2` cycle vertex preserves reachability between remaining vertices. -/
theorem reachable_deleteVertex_iff_of_mem_cycle_degree_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hw : w ∈ c.support) (hdeg : G.degree w = 2) (a b : {z : V // z ≠ w}) :
    (G.deleteVertex w).Reachable a b ↔ G.Reachable a.1 b.1 := by
  obtain ⟨b_val, hb_ne⟩ := b
  refine ⟨fun h ↦ h.map (deleteVertexHom G w), fun ⟨p⟩ ↦ ?_⟩
  have aux : ∀ (n : ℕ) {x : V} (q : G.Walk x b_val), q.length = n → (hx : x ≠ w) →
      (G.deleteVertex w).Reachable ⟨x, hx⟩ ⟨b_val, hb_ne⟩ := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro x q rfl hx; cases q with
      | nil => exact Reachable.refl _
      | @cons _ z _ hadj₁ r =>
        by_cases hzw : z = w
        · subst z; cases r with
          | nil => exact (hb_ne rfl).elim
          | @cons _ z₂ _ hadj₂ r' =>
            have hz₂ : z₂ ≠ w := (G.ne_of_adj hadj₂).symm
            exact (adj_neighbors_reachable_of_mem_cycle_degree_two hc hw hdeg
              ⟨x, hx⟩ ⟨z₂, hz₂⟩ hadj₁.symm hadj₂).trans (ih r'.length (by simp) r' rfl hz₂)
        · have hadj_del : (G.deleteVertex w).Adj ⟨x, hx⟩ ⟨z, hzw⟩ := hadj₁
          exact hadj_del.reachable.trans (ih r.length (by simp) r rfl hzw)
  exact aux p.length p rfl a.2

/-- Deleting a degree-`2` cycle vertex preserves the number of connected components. -/
theorem card_connectedComponent_deleteVertex_eq_of_mem_cycle_degree_two {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w : V} {c : G.Walk u u} (hc : c.IsCycle) (hw : w ∈ c.support) (hdeg : G.degree w = 2) :
    Nat.card (G.deleteVertex w).ConnectedComponent = Nat.card G.ConnectedComponent := by
  classical
  exact card_connectedComponent_deleteVertex_eq_of_adj_reachable G
    ⟨(c.rotate w hw).snd, (c.rotate w hw).adj_snd (hc.rotate hw).not_nil⟩
    (adj_neighbors_reachable_of_mem_cycle_degree_two hc hw hdeg)

private lemma not_exists_ear_of_not_hasAtLeastTwoCycles {V : Type*} {G : SimpleGraph V}
    (h1 : ¬ HasAtLeastTwoCycles G) {u₀ u₁ u₂ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    (hu₁ : u₁ ∈ c.support) (hu₂ : u₂ ∈ c.support) (hne : u₁ ≠ u₂) (R : G.Walk u₁ u₂) (hR : R.IsPath)
    (hint : ∀ z ∈ R.support, z ∈ c.support → z = u₁ ∨ z = u₂)
    {e₀ : Sym2 V} (he₀_R : e₀ ∈ R.edges) (he₀_not : e₀ ∉ c.edges) : False := by
  classical
  let c' := c.rotate u₁ hu₁; have hc' : c'.IsCycle := hc.rotate hu₁
  have hu₂_c' : u₂ ∈ c'.support := (c.mem_support_rotate_iff u₁ hu₁).mpr hu₂
  let P₁ : G.Walk u₁ u₂ := c'.takeUntil u₂ hu₂_c'
  have hdisj : ∀ i ∈ P₁.support, ∀ j ∈ R.support, i = j → i = u₁ ∨ i = u₂ := fun i hi _ hj hij ↦
    hint i (hij ▸ hj) ((c.mem_support_rotate_iff u₁ hu₁).mp
      (c'.support_takeUntil_subset_support hu₂_c' hi))
  have hno_common : ¬ (s(u₁, u₂) ∈ P₁.edges ∧ s(u₁, u₂) ∈ R.edges) := fun ⟨hP₁_e, hR_e⟩ ↦ by
    have hR1 := hR.length_eq_one_of_mem_edges hR_e
    have he_eq : e₀ = s(u₁, u₂) := by
      cases R with
      | nil => simp at hR1
      | @cons _ _ _ _ q => cases q with
        | nil => simpa using he₀_R
        | cons _ _ => simp at hR1
    exact he₀_not (he_eq ▸ (c.rotate_edges u₁ hu₁).perm.mem_iff.mp
      (c'.edges_takeUntil_subset_edges hu₂_c' hP₁_e))
  have he_eq := edges_eq_of_isCycle_of_not_hasAtLeastTwoCycles h1 hc
    (isCycle_append_ear hne (hc'.isPath_takeUntil hu₂_c') hR hdisj hno_common)
  exact he₀_not ((Set.ext_iff.mp he_eq _).mpr (by
    rw [Set.mem_ofPred_eq, Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse]
    exact Or.inr he₀_R))

/-- Vertices outside `C` reachable from `u` by a simple path meeting `C` only at `u`. -/
noncomputable def cycleBranch {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Finset V) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun x ↦
    x ∉ C ∧ ∃ p : G.Walk u x, p.IsPath ∧ ∀ z ∈ p.support, z ∈ C → z = u

/-- Characterization of membership in `cycleBranch G C u`. -/
@[simp, grind =]
theorem mem_cycleBranch_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {C : Finset V} {u x : V} :
    x ∈ cycleBranch G C u ↔
      x ∉ C ∧ ∃ p : G.Walk u x, p.IsPath ∧ ∀ z ∈ p.support, z ∈ C → z = u := by
  classical simp [cycleBranch]

/-- Distinct vertices on a unique simple cycle have disjoint `cycleBranch` sets. -/
theorem disjoint_cycleBranch {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h1 : ¬ HasAtLeastTwoCycles G) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ c.support.toFinset) (hu₂ : u₂ ∈ c.support.toFinset) (hne : u₁ ≠ u₂) :
    Disjoint (cycleBranch G c.support.toFinset u₁) (cycleBranch G c.support.toFinset u₂) := by
  classical
  set C := c.support.toFinset; rw [Finset.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨_, p₁, _, hp₁_hit⟩ := mem_cycleBranch_iff.mp hx₁
  obtain ⟨_, p₂, _, hp₂_hit⟩ := mem_cycleBranch_iff.mp hx₂
  let R : G.Walk u₁ u₂ := (p₁.append p₂.reverse).bypass; have hR : R.IsPath := Walk.bypass_isPath _
  have hR_sub : ∀ z ∈ R.support, z ∈ c.support → z = u₁ ∨ z = u₂ := fun z hz hz_supp ↦ by
    have hzC : z ∈ C := List.mem_toFinset.mpr hz_supp
    have hz' := Walk.support_bypass_subset_support _ hz
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz'
    exact hz'.elim (fun h ↦ Or.inl (hp₁_hit z h hzC)) (fun h ↦ Or.inr (hp₂_hit z h hzC))
  have hnot_edge : s(u₁, u₂) ∉ R.edges := fun he ↦ by
    have he' := Walk.edges_bypass_subset_edges _ he
    rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at he'
    exact he'.elim (fun h ↦ hne.symm (hp₁_hit u₂ (p₁.snd_mem_support_of_mem_edges h) hu₂))
      (fun h ↦ hne (hp₂_hit u₁ (p₂.fst_mem_support_of_mem_edges h) hu₁))
  have hR_gt1 : 1 < R.length := by
    have hpos : 0 < R.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hne)
    by_contra hle; exact hnot_edge (mem_edges_of_length_eq_one R (by omega))
  have hsnd_not : R.snd ∉ c.support := fun hsnd_c ↦ by
    rcases hR_sub R.snd (R.getVert_mem_support 1) hsnd_c with hs₁ | hs₂
    · have := (hR.getVert_eq_start_iff (by omega : 1 ≤ R.length)).mp hs₁; omega
    · have := (hR.getVert_eq_end_iff (by omega : 1 ≤ R.length)).mp hs₂; omega
  exact not_exists_ear_of_not_hasAtLeastTwoCycles h1 hc (List.mem_toFinset.mp hu₁)
    (List.mem_toFinset.mp hu₂) hne R hR hR_sub
    (Walk.mk_start_snd_mem_edges (Walk.not_nil_of_ne hne))
    (fun he ↦ hsnd_not (c.snd_mem_support_of_mem_edges he))

private lemma sum_card_cycleBranch_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h1 : ¬ HasAtLeastTwoCycles G) {u₀ : V} {c : G.Walk u₀ u₀}
    (hc : c.IsCycle) : ∑ u ∈ c.support.toFinset, (cycleBranch G c.support.toFinset u).card ≤
      Fintype.card V - c.length := by
  set C := c.support.toFinset
  have hbi : (C.biUnion (cycleBranch G C)).card = ∑ u ∈ C, (cycleBranch G C u).card :=
    Finset.card_biUnion fun _ hu₁ _ hu₂ hne ↦ disjoint_cycleBranch h1 hc hu₁ hu₂ hne
  have hle := Finset.card_le_card (s := C.biUnion (cycleBranch G C)) (t := Finset.univ \ C)
    fun x hx ↦ by
      obtain ⟨_, _, hxu⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (mem_cycleBranch_iff.mp hxu).1⟩
  have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
  have hCcard : C.card = c.length := support_toFinset_card_of_isCycle hc
  rw [Finset.card_univ] at hsdiff; omega

/-- Any vertex on a unique simple cycle of degree at least `3` has a nonempty `cycleBranch`. -/
theorem cycleBranch_nonempty_of_three_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h1 : ¬ HasAtLeastTwoCycles G)
    {u₀ u : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) (hu : u ∈ c.support.toFinset)
    (hdeg : 3 ≤ G.degree u) : (cycleBranch G c.support.toFinset u).Nonempty := by
  classical
  set C := c.support.toFinset; have hu_supp : u ∈ c.support := List.mem_toFinset.mp hu
  let c' := c.rotate u hu_supp; have hc' : c'.IsCycle := hc.rotate hu_supp
  have hcard_pair : ({c'.snd, c'.penultimate} : Finset V).card < (G.neighborFinset u).card := by
    rw [G.card_neighborFinset_eq_degree, Finset.card_pair hc'.snd_ne_penultimate]; omega
  obtain ⟨x, hx_nbhd, hx_not_pair⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_pair
  have hadj_ux : G.Adj u x := (G.mem_neighborFinset u x).mp hx_nbhd
  have hux_not_edges : s(u, x) ∉ c.edges := fun he ↦ by
    have he' : s(u, x) ∈ c'.edges := (c.rotate_edges u hu_supp).perm.mem_iff.mpr he
    rcases hc'.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges he' with rfl | rfl <;>
      simp at hx_not_pair
  have hx_notC : x ∉ C := fun hxC ↦
    not_exists_ear_of_not_hasAtLeastTwoCycles h1 hc hu_supp (List.mem_toFinset.mp hxC)
      (G.ne_of_adj hadj_ux) hadj_ux.toWalk hadj_ux.isPath_toWalk
      (fun z hz _ ↦ by simpa [Adj.toWalk] using hz) (by simp [Adj.toWalk]) hux_not_edges
  refine ⟨x, mem_cycleBranch_iff.mpr ⟨hx_notC, hadj_ux.toWalk, hadj_ux.isPath_toWalk, ?_⟩⟩
  intro z hz hzC
  exact (by simpa [Adj.toWalk] using hz : z = u ∨ z = x).elim id fun h ↦ (hx_notC (h ▸ hzC)).elim

/-- Every vertex in a `cycleBranch` anchored at `u ∈ C` has degree at least `1`. -/
theorem pos_degree_of_mem_cycleBranch {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {u x : V}
    (hu : u ∈ C) (hx : x ∈ cycleBranch G C u) : 1 ≤ G.degree x := by
  obtain ⟨hx_notC, p, _, _⟩ := mem_cycleBranch_iff.mp hx
  have hadj := (p.adj_penultimate (Walk.not_nil_of_ne fun h ↦ hx_notC (h ▸ hu))).symm
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨p.penultimate, (G.mem_neighborFinset x _).mpr hadj⟩

/-- In a graph with at most one cycle `c`, `2 * c.length ≤ |C₂| + |V|`. -/
theorem two_mul_length_le_card_deg_two_add_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h1 : ¬ HasAtLeastTwoCycles G)
    {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) :
    2 * c.length ≤ (c.support.toFinset.filter fun u ↦ G.degree u = 2).card + Fintype.card V := by
  set C := c.support.toFinset
  set C₂ := C.filter fun u ↦ G.degree u = 2; set C₃ := C.filter fun u ↦ 3 ≤ G.degree u
  have hpart : C = C₂ ∪ C₃ := Finset.ext fun u ↦ by
    simp only [C₂, C₃, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hu ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have h2 := two_le_degree_of_mem_cycle_support hc (List.mem_toFinset.mp hu)
    exact if heq : G.degree u = 2 then Or.inl ⟨hu, heq⟩ else Or.inr ⟨hu, by omega⟩
  have hdisj : Disjoint C₂ C₃ := Finset.disjoint_left.mpr fun _ hu₂ hu₃ ↦ by
    simp only [C₂, C₃, Finset.mem_filter] at hu₂ hu₃; omega
  have hC_card : c.length = C₂.card + C₃.card := by
    rw [← support_toFinset_card_of_isCycle hc, show c.support.toFinset = C from rfl,
      hpart, Finset.card_union_of_disjoint hdisj]
  have hC₃_le : C₃.card ≤ Fintype.card V - c.length :=
    calc C₃.card = ∑ _ ∈ C₃, 1 := by simp
      _ ≤ ∑ u ∈ C₃, (cycleBranch G C u).card := Finset.sum_le_sum fun u hu ↦
          Finset.card_pos.mpr (cycleBranch_nonempty_of_three_le_degree h1 hc
            (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2)
      _ ≤ ∑ u ∈ C, (cycleBranch G C u).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ Fintype.card V - c.length := sum_card_cycleBranch_le h1 hc
  have hL_le : c.length ≤ Fintype.card V :=
    support_toFinset_card_of_isCycle hc ▸ Finset.card_le_univ _
  omega

/-! ### 4. Forest vs. Non-Forest Card Overlap (`\label{forest vs cycle}` and Appendix A.2) -/

/-- The `4`-vertex forest `2 K_2` on `Fin 4` with edges `{0, 1}` and `{2, 3}`. -/
def forestCounterexample4 : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨by rintro i j h; omega⟩
  loopless := ⟨by rintro i h; omega⟩

/-- Decidable adjacency for `forestCounterexample4`. -/
local instance instDecidableRelForestCounterexample4 :
    DecidableRel forestCounterexample4.Adj := fun i j ↦
  inferInstanceAs
    (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)))

/-- The `4`-vertex cyclic graph `K_3 ⊔ K_1` on `Fin 4` (triangle `{0, 1, 2}` and isolated `3`). -/
def nonForestCounterexample4 : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ i.1 < 3 ∧ j.1 < 3
  symm := ⟨fun _ _ ⟨hne, hi, hj⟩ ↦ ⟨hne.symm, hj, hi⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩

/-- Decidable adjacency for `nonForestCounterexample4`. -/
local instance instDecidableRelNonForestCounterexample4 :
    DecidableRel nonForestCounterexample4.Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧ i.1 < 3 ∧ j.1 < 3))

/-- On `n = 4` vertices, the forest `2 K_2` (`forestCounterexample4`) and the cyclic graph
`K_3 ⊔ K_1` (`nonForestCounterexample4`) share `3` common cards (`K_2 ⊔ K_1`), exceeding the
unrounded ratio `2 * 4 / 3 = 8 / 3` while remaining strictly below `2 * 4 / 3 + 1 = 11 / 3`. -/
theorem hasCommonCards_forest_nonForest_fin4 :
    forestCounterexample4.IsAcyclic ∧ ¬ nonForestCounterexample4.IsAcyclic ∧
    forestCounterexample4.HasCommonCards nonForestCounterexample4 3 ∧
    (2 * (Fintype.card (Fin 4) : ℚ) / 3 < 3) := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · have huniq : ∀ i j k : Fin 4,
        forestCounterexample4.Adj i j → forestCounterexample4.Adj i k → j = k := by decide
    exact fun u c hc ↦ hc.snd_ne_penultimate
      (huniq u c.snd c.penultimate (c.adj_snd hc.not_nil) (c.adj_penultimate hc.not_nil).symm)
  · intro hacyc
    let c : nonForestCounterexample4.Walk 0 0 :=
      .cons (by decide : nonForestCounterexample4.Adj 0 1)
        (.cons (by decide : nonForestCounterexample4.Adj 1 2)
          (.cons (by decide : nonForestCounterexample4.Adj 2 0) .nil))
    exact hacyc c ((Walk.isCycle_def c).mpr ⟨(Walk.isTrail_def c).mpr (by decide), by decide,
      by decide⟩)
  · let S : Finset (Fin 4) := {0, 1, 2}
    refine ⟨S, S, Equiv.refl S, by decide, fun ⟨v, hv⟩ ↦ ?_⟩
    change Nonempty (forestCounterexample4.deleteVertex v ≃g
      nonForestCounterexample4.deleteVertex v)
    match v with
    | 0 => exact ⟨⟨Equiv.swap (⟨1, by decide⟩ : {x : Fin 4 // x ≠ 0}) ⟨3, by decide⟩,
        fun {a b} ↦ by revert a b; decide⟩⟩
    | 1 => exact ⟨⟨Equiv.swap (⟨0, by decide⟩ : {x : Fin 4 // x ≠ 1}) ⟨3, by decide⟩,
        fun {a b} ↦ by revert a b; decide⟩⟩
    | 2 => exact ⟨⟨Equiv.refl _, fun {a b} ↦ by revert a b; decide⟩⟩
    | 3 => simp [S] at hv

private lemma degree_eq_deleteVertex_add_ite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (x : {z : V // z ≠ w}) :
    G.degree x.1 = (G.deleteVertex w).degree x + if G.Adj w x.1 then 1 else 0 := by
  rw [← G.card_neighborFinset_eq_degree, ← (G.deleteVertex w).card_neighborFinset_eq_degree]
  let emb : {z : V // z ≠ w} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  by_cases hadj : G.Adj w x.1
  · have hset :
        G.neighborFinset x.1 = insert w (((G.deleteVertex w).neighborFinset x).map emb) := by
      ext z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_map, emb,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hxz ↦ if hzw : z = w then Or.inl hzw else Or.inr ⟨⟨z, hzw⟩, hxz, rfl⟩,
        fun h ↦ h.elim (· ▸ hadj.symm) fun ⟨⟨_, _⟩, hxz, hz⟩ ↦ hz ▸ hxz⟩
    have hnot : w ∉ ((G.deleteVertex w).neighborFinset x).map emb := by
      simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, not_exists, not_and]
      exact fun z _ ↦ z.2
    rw [ite_eq_left_iff.mpr fun h ↦ (h hadj).elim, hset, Finset.card_insert_of_notMem hnot,
      Finset.card_map]
  · have hset : G.neighborFinset x.1 = ((G.deleteVertex w).neighborFinset x).map emb := by
      ext z; simp only [mem_neighborFinset, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
      exact ⟨fun hxz ↦ ⟨⟨z, fun hzw ↦ hadj (hzw ▸ hxz.symm)⟩, hxz, rfl⟩,
        fun ⟨⟨_, _⟩, hxz, hz⟩ ↦ hz ▸ hxz⟩
    rw [ite_eq_right_iff.mpr fun h ↦ (hadj h).elim, hset, Finset.card_map, add_zero]

/-- Degree-bounded vertex count transfer across an edge-deleted-card isomorphism `G - w ≃g T - v`.
-/
theorem card_degLe_le_of_deleteVertex_iso {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel T.Adj] [DecidableRel G.Adj]
    {v : V} {w : W} (e : G.deleteVertex w ≃g T.deleteVertex v) (d : ℕ) :
    (Finset.univ.filter fun x : V ↦ T.degree x ≤ d).card ≤
      (Finset.univ.filter fun y : W ↦ G.degree y ≤ d).card +
      ((G.neighborFinset w).filter fun y ↦ G.degree y = d + 1).card + 1 := by
  classical
  let embT : {z : V // z ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let embG : {z : W // z ≠ w} ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
  have hT_le : (Finset.univ.filter fun x : V ↦ T.degree x ≤ d).card ≤
      (Finset.univ.filter fun x : {z : V // z ≠ v} ↦ (T.deleteVertex v).degree x ≤ d).card + 1 := by
    let S := (Finset.univ.filter fun x : V ↦ T.degree x ≤ d).erase v
    have hle : S.card ≤ (Finset.univ.filter
        fun x : {z : V // z ≠ v} ↦ (T.deleteVertex v).degree x ≤ d).card :=
      (Finset.card_le_card fun x hx ↦ by
        obtain ⟨hxv, hx_d⟩ := Finset.mem_erase.mp hx
        have hd := (Finset.mem_filter.mp hx_d).2
        have h := degree_eq_deleteVertex_add_ite T v ⟨x, hxv⟩; dsimp only at h
        exact Finset.mem_map.mpr ⟨⟨x, hxv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
          rfl⟩).trans (Finset.card_map embT).le
    by_cases hv : v ∈ Finset.univ.filter fun x : V ↦ T.degree x ≤ d
    · have her := Finset.card_erase_add_one hv; dsimp only [S] at hle; omega
    · rw [show S = _ from Finset.erase_eq_of_notMem hv] at hle; omega
  have hiso_eq : (Finset.univ.filter fun x : {z : W // z ≠ w} ↦
      (G.deleteVertex w).degree x ≤ d).card =
      (Finset.univ.filter fun x : {z : V // z ≠ v} ↦ (T.deleteVertex v).degree x ≤ d).card :=
    Finset.card_bij (fun x _ ↦ e x)
      (fun x hx ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                     exact e.degree_eq x ▸ hx)
      (fun _ _ _ _ h ↦ e.injective h)
      fun y hy ↦ ⟨e.symm y, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
                               exact e.symm.degree_eq y ▸ hy, e.apply_symm_apply y⟩
  let A := Finset.univ.filter fun y : W ↦ G.degree y ≤ d
  let B := (G.neighborFinset w).filter fun y ↦ G.degree y = d + 1
  have hG_le : (Finset.univ.filter fun x : {z : W // z ≠ w} ↦
      (G.deleteVertex w).degree x ≤ d).card ≤ A.card + B.card := by
    rw [← Finset.card_map embG]
    refine (Finset.card_le_card fun y hy ↦ ?_).trans (Finset.card_union_le A B)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    have hx_le := (Finset.mem_filter.mp hx).2
    have h := degree_eq_deleteVertex_add_ite G w x; change x.1 ∈ A ∪ B; rw [Finset.mem_union]
    by_cases hadj : G.Adj w x.1
    · rw [ite_eq_left_iff.mpr fun hna ↦ (hna hadj).elim] at h
      exact if hle : G.degree x.1 ≤ d then Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        else Or.inr (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset w x.1).mpr hadj, by omega⟩)
    · rw [ite_eq_right_iff.mpr fun ha ↦ (hadj ha).elim] at h
      exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  dsimp only [A, B] at hG_le; omega

/-- Deleting a degree-`2` cycle vertex from a majority component yields a unique largest component
of size `|C₀| - 1` on any isomorphic card `H`. -/
theorem exists_comp_ncard_eq_and_forall_le_of_mem_cycle_degree_two {V U : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph U}
    {u₀ w : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) (hw : w ∈ c.support) (hdeg : G.degree w = 2)
    (h2M : Fintype.card V < 2 * ((G.connectedComponentMk u₀).supp.ncard - 1))
    (e : G.deleteVertex w ≃g H) :
    (∃ A : H.ConnectedComponent, A.supp.ncard = (G.connectedComponentMk u₀).supp.ncard - 1) ∧
    (∀ A : H.ConnectedComponent, A.supp.ncard ≤ (G.connectedComponentMk u₀).supp.ncard - 1) := by
  classical
  set C₀ : Finset V := Finset.univ.filter (G.Reachable u₀)
  have hC₀_ncard : (G.connectedComponentMk u₀).supp.ncard = C₀.card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext z; simp [C₀, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, eq_comm]
  rw [hC₀_ncard] at h2M ⊢
  let emb : {z : V // z ≠ w} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hw_C₀ : w ∈ C₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ w, (c.takeUntil w hw).reachable⟩
  have hncard_mk : ∀ a : {z : V // z ≠ w},
      ((G.deleteVertex w).connectedComponentMk a).supp.ncard =
        ((Finset.univ.filter (G.Reachable a.1)).erase w).card := fun a ↦ by
    let S₀ := ((G.deleteVertex w).connectedComponentMk a).supp.toFinset
    have hmap : S₀.map emb = (Finset.univ.filter (G.Reachable a.1)).erase w := by
      ext z; simp only [S₀, Finset.mem_map, Set.mem_toFinset, ConnectedComponent.mem_supp_iff,
        ConnectedComponent.eq, emb, Function.Embedding.coeFn_mk, Finset.mem_erase,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨x, hx⟩, hr, hxz⟩ ↦ hxz ▸ ⟨hx,
          (reachable_deleteVertex_iff_of_mem_cycle_degree_two hc hw hdeg _ _).mp hr.symm⟩,
        fun ⟨hzw, hr⟩ ↦ ⟨⟨z, hzw⟩,
          ((reachable_deleteVertex_iff_of_mem_cycle_degree_two hc hw hdeg _ _).mpr hr).symm, rfl⟩⟩
    rw [Set.ncard_eq_toFinset_card', ← Finset.card_map emb, hmap]
  let c' := c.rotate w hw; have hadj_snd := c'.adj_snd (hc.rotate hw).not_nil
  have hsnd_ne : c'.snd ≠ w := (G.ne_of_adj hadj_snd).symm
  have hsnd_C₀ : G.Reachable u₀ c'.snd := (c.takeUntil w hw).reachable.trans hadj_snd.reachable
  have hfilter_eq : ∀ x : V, G.Reachable u₀ x → Finset.univ.filter (G.Reachable x) = C₀ :=
    fun x hux ↦ Finset.ext fun z ↦ by
      simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hux.trans, hux.symm.trans⟩
  let A₀ := (G.deleteVertex w).connectedComponentMk ⟨c'.snd, hsnd_ne⟩
  have hA₀ : A₀.supp.ncard = C₀.card - 1 := by
    rw [hncard_mk, hfilter_eq c'.snd hsnd_C₀, Finset.card_erase_of_mem hw_C₀]
  have hall_G : ∀ A : (G.deleteVertex w).ConnectedComponent, A.supp.ncard ≤ C₀.card - 1 :=
    ConnectedComponent.ind fun a ↦ by
      rw [hncard_mk]
      by_cases hua : G.Reachable u₀ a.1
      · rw [hfilter_eq a.1 hua, Finset.card_erase_of_mem hw_C₀]
      · have hle := Finset.card_le_card (s := (Finset.univ.filter (G.Reachable a.1)).erase w)
          (t := Finset.univ \ C₀) fun z hz ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzC₀ ↦
            hua ((Finset.mem_filter.mp hzC₀).2.trans
              (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2.symm)⟩
        have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C₀)
        rw [Finset.card_univ] at hsdiff; omega
  refine ⟨⟨e.connectedComponentEquiv A₀, ?_⟩, fun A ↦ ?_⟩
  · rw [ConnectedComponent.ncard_supp] at hA₀ ⊢
    exact (Nat.card_congr (A₀.isoEquivSupp e)).symm.trans hA₀
  · have hle := hall_G (e.symm.connectedComponentEquiv A)
    rw [ConnectedComponent.ncard_supp] at hle ⊢
    exact (Nat.card_congr (A.isoEquivSupp e.symm)).trans_le hle

private lemma card_le_degLe_one_of_deleteVertex_comp_eq {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic)
    {D : Finset V} {M : ℕ} (h2M : Fintype.card V < 2 * M)
    (hD_gt : Fintype.card V - M < D.card) (hdeg : ∀ v ∈ D, 2 ≤ T.degree v)
    (hcomp_ex : ∀ v ∈ D, ∃ A : (T.deleteVertex v).ConnectedComponent, A.supp.ncard = M)
    (hcomp_le : ∀ v ∈ D, ∀ A : (T.deleteVertex v).ConnectedComponent, A.supp.ncard ≤ M) :
    D.card ≤ (Finset.univ.filter fun x : V ↦ T.degree x ≤ 1).card := by
  classical
  let Av (v : D) : (T.deleteVertex v.1).ConnectedComponent := (hcomp_ex v.1 v.2).choose
  have hAv_ncard (v : D) : (Av v).supp.ncard = M := (hcomp_ex v.1 v.2).choose_spec
  let Af (v : D) : Finset V := (Av v).supp.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
  have hAf_card (v : D) : (Af v).card = M := by
    rw [Finset.card_map, ← Set.ncard_eq_toFinset_card', hAv_ncard]
  have hmem_Af (v : D) (z : V) : z ∈ Af v ↔ ∃ hz : z ≠ v.1, ⟨z, hz⟩ ∈ (Av v).supp := by simp [Af]
  have hv_not_Af (v : D) : v.1 ∉ Af v := fun h ↦ ((hmem_Af v v.1).mp h).1 rfl
  have hAf_closed (v : D) {x y : V} (hx : x ∈ Af v) (hy : y ≠ v.1)
      (hr : (T.deleteVertex v.1).Reachable ⟨x, ((hmem_Af v x).mp hx).1⟩ ⟨y, hy⟩) : y ∈ Af v := by
    obtain ⟨_, hx_supp⟩ := (hmem_Af v x).mp hx
    rw [ConnectedComponent.mem_supp_iff] at hx_supp
    exact (hmem_Af v y).mpr ⟨hy, by
      rw [ConnectedComponent.mem_supp_iff]; exact (ConnectedComponent.eq.mpr hr.symm).trans hx_supp⟩
  have hAf_del_reach (v : D) {x y : V} (hx : x ∈ Af v) (hy : y ∈ Af v) :
      (T.deleteVertex v.1).Reachable ⟨x, ((hmem_Af v x).mp hx).1⟩
        ⟨y, ((hmem_Af v y).mp hy).1⟩ := by
    obtain ⟨_, hx_s⟩ := (hmem_Af v x).mp hx; obtain ⟨_, hy_s⟩ := (hmem_Af v y).mp hy
    rw [ConnectedComponent.mem_supp_iff] at hx_s hy_s
    exact ConnectedComponent.exact (hx_s.trans hy_s.symm)
  have hcard_le_M (v : D) (S : Finset V) (hvS : v.1 ∉ S)
      (hconn : ∀ (x y : V) (hx : x ∈ S) (hy : y ∈ S),
        (T.deleteVertex v.1).Reachable ⟨x, fun h ↦ hvS (h ▸ hx)⟩ ⟨y, fun h ↦ hvS (h ▸ hy)⟩) :
      S.card ≤ M := by
    by_cases hS : S.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hS
      let A' := (T.deleteVertex v.1).connectedComponentMk ⟨x₀, fun h ↦ hvS (h ▸ hx₀)⟩
      have hsub : S ⊆ A'.supp.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩ := fun x hx ↦ by
        simp only [Finset.mem_map, Set.mem_toFinset, ConnectedComponent.mem_supp_iff,
          Function.Embedding.coeFn_mk]
        exact ⟨⟨x, fun h ↦ hvS (h ▸ hx)⟩, ConnectedComponent.eq.mpr (hconn x x₀ hx hx₀), rfl⟩
      have hle := (Finset.card_le_card hsub).trans (Finset.card_map _).le
      rw [← Set.ncard_eq_toFinset_card'] at hle
      exact hle.trans (hcomp_le v.1 v.2 A')
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp
  have hex_adj_Af (v : D) : ∃ x ∈ Af v, T.Adj x v.1 := by
    by_contra! hno_adj
    have hclosed_T : ∀ {x y : V}, x ∈ Af v → T.Reachable x y → y ∈ Af v := by
      intro x y hx ⟨p⟩; induction p with
      | nil => exact hx
      | @cons a b _ hadj _ ih =>
        have hb_ne : b ≠ v.1 := fun h ↦ hno_adj a hx (h ▸ hadj)
        have hadj_del : (T.deleteVertex v.1).Adj ⟨a, ((hmem_Af v a).mp hx).1⟩ ⟨b, hb_ne⟩ := hadj
        exact ih (hAf_closed v hx hb_ne hadj_del.reachable)
    have hc := Finset.card_le_card (s := D) (t := Finset.univ \ Af v) fun u hu ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hu_Afv ↦ by
        have hinter_pos : 0 < (Af ⟨u, hu⟩ ∩ Af v).card := by
          have hun := Finset.card_le_univ (Af ⟨u, hu⟩ ∪ Af v)
          have hinc := Finset.card_union_add_card_inter (Af ⟨u, hu⟩) (Af v)
          rw [hAf_card, hAf_card] at hinc; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hinter_pos
        rw [Finset.mem_inter] at hw
        have heq_uv := Finset.eq_of_subset_of_card_le (fun z hz ↦ hclosed_T hw.2
          ((hAf_del_reach ⟨u, hu⟩ hw.1 hz).map (deleteVertexHom T u))) (by rw [hAf_card, hAf_card])
        exact hv_not_Af ⟨u, hu⟩ (heq_uv ▸ hu_Afv)⟩
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Af v))
    rw [Finset.card_univ, hAf_card] at hsdiff; omega
  have hu_in_Af (a b : D) (hab : a.1 ≠ b.1) : a.1 ∈ Af b := by
    by_contra ha_not
    obtain ⟨xb, hxb_Af, hadj_xb⟩ := hex_adj_Af b
    let S := insert b.1 (Af b)
    have ha_not_S : a.1 ∉ S := fun h ↦ (Finset.mem_insert.mp h).elim hab ha_not
    have hreach_b : ∀ (z : V) (hz : z ∈ S),
        (T.deleteVertex a.1).Reachable ⟨z, fun h ↦ ha_not_S (h ▸ hz)⟩ ⟨b.1, hab.symm⟩ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz_Af
      · exact Reachable.refl _
      · obtain ⟨q₀⟩ := hAf_del_reach b hz_Af hxb_Af
        let q₁ := q₀.bypass
        let q := q₁.map (deleteVertexHom T b.1)
        have ha_not_q : a.1 ∉ q.support := by
          rw [Walk.support_map, List.mem_map]; rintro ⟨w, hw_supp, hwa⟩
          exact ha_not (hwa ▸ hAf_closed b hz_Af w.2 ⟨q₁.takeUntil w hw_supp⟩)
        have hxb_ne_a : xb ≠ a.1 := fun h ↦ ha_not (h ▸ hxb_Af)
        have hadj_del : (T.deleteVertex a.1).Adj ⟨xb, hxb_ne_a⟩ ⟨b.1, hab.symm⟩ := hadj_xb
        exact ⟨(liftWalkDeleteVertex q _ hxb_ne_a ha_not_q).concat hadj_del⟩
    have hS_le := hcard_le_M a S ha_not_S fun x y hx hy ↦
      (hreach_b x hx).trans (hreach_b y hy).symm
    rw [Finset.card_insert_of_notMem (hv_not_Af b), hAf_card b] at hS_le; omega
  have hex_ray (v : D) : ∃ (ℓ : V) (p : T.Walk v.1 ℓ),
      p.IsPath ∧ T.degree ℓ ≤ 1 ∧ ∀ w ∈ p.support, w ∉ Af v := by
    have hinter_le : ((T.neighborFinset v.1) ∩ Af v).card ≤ 1 := by
      by_contra! hgt
      obtain ⟨y₁, hy₁, y₂, hy₂, hy₁₂⟩ := Finset.one_lt_card.mp hgt
      rw [Finset.mem_inter, T.mem_neighborFinset] at hy₁ hy₂
      obtain ⟨q₀⟩ := hAf_del_reach v hy₁.2 hy₂.2
      let q := q₀.bypass.map (deleteVertexHom T v.1)
      have hq : q.IsPath := (Walk.bypass_isPath q₀).map Subtype.val_injective
      let P₂ : T.Walk y₁ y₂ := Walk.cons hy₁.1.symm hy₂.1.toWalk
      have hP₂ : P₂.IsPath := hy₂.1.isPath_toWalk.cons
        (by simp [Adj.toWalk, hy₁₂, (T.ne_of_adj hy₁.1).symm])
      have heq := (isAcyclic_iff_subsingleton_path.mp hT y₁ y₂).elim ⟨q, hq⟩ ⟨P₂, hP₂⟩
      have hv_in_q : v.1 ∈ q.support := by
        have hv_P₂ : v.1 ∈ P₂.support := by simp [P₂, Adj.toWalk]
        rwa [Subtype.mk.inj heq]
      rw [Walk.support_map, List.mem_map] at hv_in_q
      obtain ⟨⟨z, hz⟩, _, hzv⟩ := hv_in_q; exact hz hzv
    have hlt : ((T.neighborFinset v.1) ∩ Af v).card < (T.neighborFinset v.1).card := by
      rw [T.card_neighborFinset_eq_degree]; have := hdeg v.1 v.2; omega
    obtain ⟨y, hy_nb, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hadj_vy : T.Adj v.1 y := (T.mem_neighborFinset v.1 y).mp hy_nb
    have hy_not_Af : y ∉ Af v := fun h ↦ hy_not (Finset.mem_inter.mpr ⟨hy_nb, h⟩)
    let Lset : Set ℕ := {k | ∃ (z : V) (q : T.Walk y z),
      q.IsPath ∧ v.1 ∉ q.support ∧ q.length = k}
    have hne_L : Lset.Nonempty := ⟨0, y, .nil, Walk.IsPath.nil,
      by simp only [Walk.support_nil, List.mem_singleton]; exact T.ne_of_adj hadj_vy, rfl⟩
    have hbdd_L : BddAbove Lset :=
      ⟨Fintype.card V, by rintro k ⟨z, q, hq, _, rfl⟩; exact hq.length_lt.le⟩
    obtain ⟨z, q, hq, hv_not_q, hq_max⟩ := Nat.sSup_mem hne_L hbdd_L
    let p : T.Walk v.1 z := Walk.cons hadj_vy q
    have hp : p.IsPath := hq.cons hv_not_q
    refine ⟨z, p, hp, ?_, fun w hw hw_Af ↦ ?_⟩
    · by_contra! hdeg2
      have hzv : z ≠ v.1 := fun h ↦ hv_not_q (h ▸ q.end_mem_support)
      cases hrev : p.reverse with
      | nil => exact hzv (Walk.eq_of_length_eq_zero (by simpa using congrArg Walk.length hrev))
      | @cons _ x _ hadj_zx r =>
        have hcard_lt : ({x} : Finset V).card < (T.neighborFinset z).card := by
          rw [T.card_neighborFinset_eq_degree, Finset.card_singleton]; omega
        obtain ⟨w, hw_nb, hw_ne_x⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
        rw [Finset.mem_singleton] at hw_ne_x
        have hadj_zw : T.Adj z w := (T.mem_neighborFinset z w).mp hw_nb
        have hw_not_p : w ∉ p.support := fun hwp ↦ by
          have hwp_rev : w ∈ (Walk.cons hadj_zx r).support := by
            rw [← hrev, Walk.support_reverse, List.mem_reverse]; exact hwp
          obtain ⟨_, hz_not_r⟩ := (Walk.cons_isPath_iff hadj_zx r).mp (hrev ▸ hp.reverse)
          have hwr : w ∈ r.support :=
            (List.mem_cons.mp hwp_rev).resolve_left (T.ne_of_adj hadj_zw).symm
          let rb := (r.takeUntil w hwr).bypass
          let Q₁ : T.Walk z w := Walk.cons hadj_zx rb
          have hQ₁ : Q₁.IsPath := (Walk.bypass_isPath _).cons fun h ↦ hz_not_r
            (r.support_takeUntil_subset_support hwr (Walk.support_bypass_subset_support _ h))
          have heq := (isAcyclic_iff_subsingleton_path.mp hT z w).elim
            ⟨Q₁, hQ₁⟩ ⟨hadj_zw.toWalk, hadj_zw.isPath_toWalk⟩
          exact hw_ne_x
            (by simpa [Q₁, Adj.toWalk] using (congrArg Walk.snd (Subtype.mk.inj heq)).symm)
        have hw_not_q : w ∉ q.support := fun h ↦ hw_not_p (List.mem_cons_of_mem _ h)
        have hv_not_q' : v.1 ∉ (q.concat hadj_zw).support := by
          rw [Walk.support_concat, List.mem_append, List.mem_singleton]
          rintro (hqv | rfl); exacts [hv_not_q hqv, hw_not_p List.mem_cons_self]
        have hle_max := le_csSup hbdd_L
          ⟨w, q.concat hadj_zw, hq.concat hw_not_q hadj_zw, hv_not_q', Walk.length_concat q hadj_zw⟩
        omega
    · rcases List.mem_cons.mp hw with rfl | hw_q
      · exact hv_not_Af v hw_Af
      · let hqw := q.takeUntil w hw_q
        have hv_not_qw : v.1 ∉ hqw.support := fun h ↦
          hv_not_q (q.support_takeUntil_subset_support hw_q h)
        exact hy_not_Af (hAf_closed v hw_Af (T.ne_of_adj hadj_vy).symm
          ⟨(liftWalkDeleteVertex hqw (T.ne_of_adj hadj_vy).symm
            ((hmem_Af v w).mp hw_Af).1 hv_not_qw).reverse⟩)
  let leafOf (v : D) : V := (hex_ray v).choose
  have hleaf_spec (v : D) := (hex_ray v).choose_spec
  rw [← D.card_attach]
  refine Finset.card_le_card_of_injOn leafOf
    (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hleaf_spec v).choose_spec.2.1⟩)
    fun u _ v _ huv_leaf ↦ ?_
  by_contra huv
  have huv_val : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
  obtain ⟨pu, _, _, hpu_not⟩ := hleaf_spec u
  obtain ⟨pv, _, _, hpv_not⟩ := hleaf_spec v
  have hv_not_pu : v.1 ∉ pu.support := fun hvp ↦ hpu_not v.1 hvp (hu_in_Af v u huv_val.symm)
  have hleaf_ne_v : leafOf u ≠ v.1 := fun h ↦ hv_not_pu (h ▸ pu.end_mem_support)
  exact hpv_not (leafOf v) pv.end_mem_support (huv_leaf ▸ hAf_closed v (hu_in_Af u v huv_val)
    hleaf_ne_v ⟨liftWalkDeleteVertex pu huv_val hleaf_ne_v hv_not_pu⟩)

/-- An `n`-vertex forest (acyclic graph) and an `n`-vertex cyclic graph cannot share `k` common
cards whenever `2 * n + 3 ≤ 3 * k` (i.e. `k ≥ 2n / 3 + 1`). -/
theorem not_hasCommonCards_of_isAcyclic_not_isAcyclic {V W : Type*} [Fintype V] [Fintype W]
    {n k : ℕ} (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    {T : SimpleGraph V} {G : SimpleGraph W}
    (hT : T.IsAcyclic) (hG : ¬ G.IsAcyclic) (hk : 2 * n + 3 ≤ 3 * k) :
    ¬ T.HasCommonCards G k := by
  classical
  subst hW
  intro hcards
  obtain ⟨S, _, φ, hScard, hiso⟩ := hcards.symm
  have hcard_acyc : ∀ w : S, (G.deleteVertex w.1).IsAcyclic := fun w ↦
    (hiso w).some.isAcyclic_iff.mpr (hT.comap (deleteVertexHom T (φ w).1) Subtype.val_injective)
  obtain ⟨u₀, c, hc, hg_eq⟩ := exists_girth_eq_length.mpr hG
  set C := c.support.toFinset
  set L := c.length
  have hS_sub_C : S ⊆ C := fun w hw ↦
    List.mem_toFinset.mpr (mem_cycle_support_of_isAcyclic_deleteVertex hc (hcard_acyc ⟨w, hw⟩))
  have hC_card : C.card = L := support_toFinset_card_of_isCycle hc
  have hk_le_L : k ≤ L := hScard ▸ hC_card ▸ Finset.card_le_card hS_sub_C
  have hL_le_n : L ≤ Fintype.card W := hC_card ▸ Finset.card_le_univ C
  have h3_le_L : 3 ≤ L := hc.three_le_length
  have h1 : ¬ HasAtLeastTwoCycles G := not_hasAtLeastTwoCycles_of_three_mul_girth_ge (by omega)
  set C₂ := C.filter fun w ↦ G.degree w = 2
  set S₂ := S.filter fun w ↦ G.degree w = 2
  have h2L : 2 * L ≤ C₂.card + Fintype.card W := two_mul_length_le_card_deg_two_add_card h1 hc
  have hS₂_ge : L + k ≤ S₂.card + Fintype.card W := by
    have hS_inter : S ∩ C₂ = S₂ := Finset.ext fun w ↦ by
      simp only [S₂, C₂, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨hwS, _, hd⟩ ↦ ⟨hwS, hd⟩, fun ⟨hwS, hd⟩ ↦ ⟨hwS, hS_sub_C hwS, hd⟩⟩
    have hSC₂_union : (S ∪ C₂).card ≤ L :=
      hC_card ▸ Finset.card_le_card (Finset.union_subset hS_sub_C (Finset.filter_subset _ _))
    have hinc := Finset.card_union_add_card_inter S C₂
    rw [hS_inter, hScard] at hinc; omega
  obtain ⟨w₀, hw₀_S₂⟩ := Finset.card_pos.mp (by omega : 0 < S₂.card)
  have hw₀S : w₀ ∈ S := (Finset.mem_filter.mp hw₀_S₂).1
  have hw₀_deg : G.degree w₀ = 2 := (Finset.mem_filter.mp hw₀_S₂).2
  have hw₀C : w₀ ∈ c.support := List.mem_toFinset.mp (hS_sub_C hw₀S)
  have hT_edges : T.edgeFinset.card + Nat.card T.ConnectedComponent = Fintype.card W := by
    have hT_eq := hT.ncard_edgeSet_add_card_connectedComponent
    rw [← T.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card (α := V), hV] at hT_eq
    exact hT_eq
  have hG_edges : G.edgeFinset.card + Nat.card G.ConnectedComponent = Fintype.card W + 1 :=
    card_edgeFinset_add_card_connectedComponent_of_single_cycle h1 hc
  have hKT_le : Nat.card T.ConnectedComponent ≤ Nat.card G.ConnectedComponent + 1 := by
    have hcomp_iso := Nat.card_congr (hiso ⟨w₀, hw₀S⟩).some.connectedComponentEquiv
    dsimp only at hcomp_iso
    have hcomp_G := card_connectedComponent_deleteVertex_eq_of_mem_cycle_degree_two hc hw₀C hw₀_deg
    have hle := card_connectedComponent_le_deleteVertex_add_one T (φ ⟨w₀, hw₀S⟩).1
    omega
  let imgS₂ : Finset V := S₂.attach.image fun w ↦ (φ ⟨w.1, (Finset.mem_filter.mp w.2).1⟩).1
  have himgS₂_card : imgS₂.card = S₂.card := by
    rw [Finset.card_image_of_injOn (fun a _ b _ hab ↦ Subtype.ext (Subtype.mk.inj
      (φ.injective (Subtype.ext hab)))), Finset.card_attach]
  have mapS₂_le : ∀ d : ℕ, T.edgeFinset.card + 2 ≤ G.edgeFinset.card + d →
      S₂.card ≤ (Finset.univ.filter fun v : V ↦ T.degree v ≤ d).card := fun d hdiff ↦ by
    refine himgS₂_card ▸ Finset.card_le_card fun v hv ↦ ?_
    obtain ⟨⟨w, hw₂⟩, _, rfl⟩ := Finset.mem_image.mp hv
    have hwS := (Finset.mem_filter.mp hw₂).1; have hw_deg := (Finset.mem_filter.mp hw₂).2
    have hbal := degree_add_card_edgeFinset_eq_of_deleteVertex (hiso ⟨w, hwS⟩)
    dsimp only at hbal ⊢; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hKT_ne : Nat.card T.ConnectedComponent ≠ Nat.card G.ConnectedComponent + 1 := fun hKT_eq ↦ by
    let Z₀ := Finset.univ.filter fun x : W ↦ G.degree x ≤ 0
    have hnbhd_0 : ((G.neighborFinset w₀).filter fun z ↦ G.degree z = 0 + 1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro z hz
      rw [neighborFinset_eq_of_mem_cycle_degree_two hc hw₀C hw₀_deg] at hz
      have hz_supp : z ∈ c.support := (Finset.mem_insert.mp hz).elim
        (fun h ↦ h ▸ (c.mem_support_rotate_iff w₀ hw₀C).mp
          ((c.rotate w₀ hw₀C).getVert_mem_support 1))
        fun h ↦ Finset.mem_singleton.mp h ▸ (c.mem_support_rotate_iff w₀ hw₀C).mp
          ((c.rotate w₀ hw₀C).getVert_mem_support ((c.rotate w₀ hw₀C).length - 1))
      have h2 := two_le_degree_of_mem_cycle_support hc hz_supp; omega
    have hS₂_Z₀ : S₂.card ≤ Z₀.card + 1 := by
      have hle := (mapS₂_le 0 (by omega)).trans
        (card_degLe_le_of_deleteVertex_iso (hiso ⟨w₀, hw₀S⟩).some 0)
      rw [hnbhd_0, add_zero] at hle; exact hle
    let B_rem := (S \ S₂).biUnion (cycleBranch G C)
    have hB_card : k - S₂.card ≤ B_rem.card := by
      have hsdiff : (S \ S₂).card + S₂.card = S.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S)
      have hsum : (S \ S₂).card ≤ B_rem.card :=
        calc (S \ S₂).card = ∑ _ ∈ S \ S₂, 1 := by simp
          _ ≤ ∑ u ∈ S \ S₂, (cycleBranch G C u).card := Finset.sum_le_sum fun u hu ↦ by
              rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at hu
              have huC := hS_sub_C hu.1; have hne2 := hu.2 hu.1
              have h2 := two_le_degree_of_mem_cycle_support hc (List.mem_toFinset.mp huC)
              exact Finset.card_pos.mpr
                (cycleBranch_nonempty_of_three_le_degree h1 hc huC (by omega))
          _ = B_rem.card := (Finset.card_biUnion fun _ hu₁ _ hu₂ hne ↦
              disjoint_cycleBranch h1 hc (hS_sub_C (Finset.mem_sdiff.mp hu₁).1)
                (hS_sub_C (Finset.mem_sdiff.mp hu₂).1) hne).symm
      omega
    have hd_CB : Disjoint C B_rem := Finset.disjoint_left.mpr fun _ hxC hxB ↦ by
      obtain ⟨_, _, hxu⟩ := Finset.mem_biUnion.mp hxB; exact (mem_cycleBranch_iff.mp hxu).1 hxC
    have hd_CZ : Disjoint C Z₀ := Finset.disjoint_left.mpr fun x hxC hxZ ↦ by
      have h2 := two_le_degree_of_mem_cycle_support hc (List.mem_toFinset.mp hxC)
      have h0 := (Finset.mem_filter.mp hxZ).2; omega
    have hd_BZ : Disjoint B_rem Z₀ := Finset.disjoint_left.mpr fun x hxB hxZ ↦ by
      obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hxB
      have h1_d := pos_degree_of_mem_cycleBranch (hS_sub_C (Finset.mem_sdiff.mp hu).1) hxu
      have h0 := (Finset.mem_filter.mp hxZ).2; omega
    have htot := Finset.card_le_univ ((C ∪ B_rem) ∪ Z₀)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_CZ, hd_BZ⟩),
      Finset.card_union_of_disjoint hd_CB, hC_card] at htot; omega
  have hKT_le_KG : Nat.card T.ConnectedComponent ≤ Nat.card G.ConnectedComponent := by omega
  have hS₂_T1 : S₂.card ≤ (Finset.univ.filter fun v : V ↦ T.degree v ≤ 1).card := by
    by_cases hKT_eq_KG : Nat.card T.ConnectedComponent = Nat.card G.ConnectedComponent
    · exact mapS₂_le 1 (by omega)
    · let M := (G.connectedComponentMk u₀).supp.ncard - 1
      have hL_le_supp : L ≤ (G.connectedComponentMk u₀).supp.ncard := by
        have hle := Set.ncard_le_ncard (s := (C : Set W)) (t := (G.connectedComponentMk u₀).supp)
          (fun z hz ↦ by
            rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
            exact (c.takeUntil z (List.mem_toFinset.mp hz)).reachable.symm) (Set.toFinite _)
        rwa [Set.ncard_coe_finset, hC_card] at hle
      have hsupp_le_n : (G.connectedComponentMk u₀).supp.ncard ≤ Fintype.card W := by
        have hle := Set.ncard_le_ncard (Set.subset_univ (G.connectedComponentMk u₀).supp)
          Set.finite_univ
        rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at hle
      have h2M_W : Fintype.card W < 2 * M := by omega
      rw [← himgS₂_card]
      refine card_le_degLe_one_of_deleteVertex_comp_eq hT (hV ▸ h2M_W)
        (by rw [himgS₂_card, hV]; omega) (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun v hv A ↦ ?_)
      · obtain ⟨⟨w, hw₂⟩, _, rfl⟩ := Finset.mem_image.mp hv
        have hwS := (Finset.mem_filter.mp hw₂).1; have hw_deg := (Finset.mem_filter.mp hw₂).2
        have hbal := degree_add_card_edgeFinset_eq_of_deleteVertex (hiso ⟨w, hwS⟩)
        dsimp only at hbal ⊢; omega
      · obtain ⟨⟨w, hw₂⟩, _, rfl⟩ := Finset.mem_image.mp hv
        exact (exists_comp_ncard_eq_and_forall_le_of_mem_cycle_degree_two hc
          (List.mem_toFinset.mp (hS_sub_C (Finset.mem_filter.mp hw₂).1))
          (Finset.mem_filter.mp hw₂).2 h2M_W (hiso ⟨w, (Finset.mem_filter.mp hw₂).1⟩).some).1
      · obtain ⟨⟨w, hw₂⟩, _, rfl⟩ := Finset.mem_image.mp hv
        exact (exists_comp_ncard_eq_and_forall_le_of_mem_cycle_degree_two hc
          (List.mem_toFinset.mp (hS_sub_C (Finset.mem_filter.mp hw₂).1))
          (Finset.mem_filter.mp hw₂).2 h2M_W (hiso ⟨w, (Finset.mem_filter.mp hw₂).1⟩).some).2 A
  let Z₁ := Finset.univ.filter fun x : W ↦ G.degree x ≤ 1
  have hLZ₁_le : L + Z₁.card ≤ Fintype.card W := by
    have hd_CZ₁ : Disjoint C Z₁ := Finset.disjoint_left.mpr fun x hxC hxZ ↦ by
      have h2 := two_le_degree_of_mem_cycle_support hc (List.mem_toFinset.mp hxC)
      have h1_le := (Finset.mem_filter.mp hxZ).2; omega
    have h := Finset.card_le_univ (C ∪ Z₁)
    rwa [Finset.card_union_of_disjoint hd_CZ₁, hC_card] at h
  have h_card_N₂ : ∀ w ∈ S₂,
      S₂.card ≤ Z₁.card + ((G.neighborFinset w).filter fun z ↦ G.degree z = 2).card + 1 ∧
      ((G.neighborFinset w).filter fun z ↦ G.degree z = 2).card ≤ 2 := fun w hw₂ ↦
    ⟨hS₂_T1.trans
      (card_degLe_le_of_deleteVertex_iso (hiso ⟨w, (Finset.mem_filter.mp hw₂).1⟩).some 1),
     (Finset.card_filter_le _ _).trans
       ((G.card_neighborFinset_eq_degree w).trans (Finset.mem_filter.mp hw₂).2).le⟩
  obtain ⟨hS₂_w₀, hnb_w₀⟩ := h_card_N₂ w₀ hw₀_S₂
  have hS_eq_C : S = C := Finset.eq_of_subset_of_card_le hS_sub_C (by omega)
  have hS₂_eq_C₂ : S₂ = C₂ := by simp only [S₂, C₂, hS_eq_C]
  have h_prop_deg2 : ∀ w ∈ C₂, ∀ z ∈ G.neighborFinset w, G.degree z = 2 := fun w hwC₂ z hz ↦ by
    have hw_deg := (Finset.mem_filter.mp hwC₂).2
    obtain ⟨h_lo, _⟩ := h_card_N₂ w (hS₂_eq_C₂ ▸ hwC₂)
    have hfeq := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset (fun x ↦ G.degree x = 2) (G.neighborFinset w))
      (by rw [G.card_neighborFinset_eq_degree, hw_deg]; omega)
    have hz' : z ∈ (G.neighborFinset w).filter fun x ↦ G.degree x = 2 := by rwa [hfeq]
    exact (Finset.mem_filter.mp hz').2
  have hall_C_deg2 : ∀ u ∈ C, G.degree u = 2 := by
    let c' := c.rotate w₀ hw₀C
    have hstep : ∀ i ≤ c'.length, G.degree (c'.getVert i) = 2 := fun i hi ↦ by
      induction i with
      | zero => rw [Walk.getVert_zero]; exact hw₀_deg
      | succ i ih =>
        have hi_C : c'.getVert i ∈ C := List.mem_toFinset.mpr
          ((c.mem_support_rotate_iff w₀ hw₀C).mp (c'.getVert_mem_support i))
        exact h_prop_deg2 (c'.getVert i) (Finset.mem_filter.mpr ⟨hi_C, ih (by omega)⟩) _
          ((G.mem_neighborFinset _ _).mpr (c'.adj_getVert_succ (by omega)))
    intro u huC
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp
      ((c.mem_support_rotate_iff w₀ hw₀C).mpr (List.mem_toFinset.mp huC))
    exact hstep i hi
  have hC₂_eq_C : C₂ = C := Finset.ext fun u ↦ by
    simp only [C₂, Finset.mem_filter, and_iff_left_iff_imp]; exact hall_C_deg2 u
  have hS₂_card_eq_L : S₂.card = L := by rw [hS₂_eq_C₂, hC₂_eq_C, hC_card]
  have hn_eq_3 : Fintype.card W = 3 := by omega
  have hC_univ : C = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ C) (by rw [Finset.card_univ]; omega)
  have : Nonempty W := ⟨w₀⟩
  have hG_conn : G.Connected := ⟨fun x y ↦ by
    have hx : x ∈ C := by rw [hC_univ]; exact Finset.mem_univ x
    have hy : y ∈ C := by rw [hC_univ]; exact Finset.mem_univ y
    exact (c.takeUntil x (List.mem_toFinset.mp hx)).reachable.symm.trans
      (c.takeUntil y (List.mem_toFinset.mp hy)).reachable⟩
  have hKG_one : Nat.card G.ConnectedComponent = 1 :=
    card_connectedComponent_eq_one_iff.mpr hG_conn
  have hT_deg_le1 : ∀ v : V, T.degree v ≤ 1 := fun v ↦ by
    have hfull := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset (fun x : V ↦ T.degree x ≤ 1) Finset.univ)
      (by rw [Finset.card_univ, hV, hn_eq_3]; omega)
    have hv' : v ∈ Finset.univ.filter fun x : V ↦ T.degree x ≤ 1 := by
      rw [hfull]; exact Finset.mem_univ v
    exact (Finset.mem_filter.mp hv').2
  have hsum_T := T.sum_degrees_eq_twice_card_edges
  have hle_T : ∑ v : V, T.degree v ≤ 3 :=
    (Finset.sum_le_sum fun v _ ↦ hT_deg_le1 v).trans (by simp [hV, hn_eq_3])
  omega

/-- Ceiling integer formulation of forest-vs-non-forest card overlap: for every `n`, an `n`-vertex
forest and an `n`-vertex cyclic graph share strictly fewer than `(2 * n + 2) / 3 + 1` common
cards. -/
theorem not_hasCommonCards_of_isAcyclic_not_isAcyclic_ceil {V W : Type*} [Fintype V] [Fintype W]
    {n : ℕ} (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    {T : SimpleGraph V} {G : SimpleGraph W}
    (hT : T.IsAcyclic) (hG : ¬ G.IsAcyclic) :
    ¬ T.HasCommonCards G ((2 * n + 2) / 3 + 1) :=
  not_hasCommonCards_of_isAcyclic_not_isAcyclic hV hW hT hG (by omega)

/-- When `3 ∣ n`, `2 * n / 3` is an exact integer and an `n`-vertex forest and `n`-vertex cyclic
graph have at most `2 * n / 3` common cards. -/
theorem not_hasCommonCards_of_isAcyclic_not_isAcyclic_dvd_three {V W : Type*}
    [Fintype V] [Fintype W] {n : ℕ} (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hdvd : 3 ∣ n) {T : SimpleGraph V} {G : SimpleGraph W}
    (hT : T.IsAcyclic) (hG : ¬ G.IsAcyclic) :
    ¬ T.HasCommonCards G (2 * n / 3 + 1) :=
  not_hasCommonCards_of_isAcyclic_not_isAcyclic hV hW hT hG (by omega)

end Papers.arxiv_2311_16665
