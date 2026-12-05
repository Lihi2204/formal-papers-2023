module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2301_01696.TreeStructure

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong and Closed Strong `hal`-Gadgets (`lem:theprevone`, `cor:strongHgadget`)

This module proves Lemma `lem:theprevone` and Corollary `cor:strongHgadget` from Section 4 of
Goldberg and Roth (`arXiv:2301.01696`, `main.tex:959–1008`).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 4. Strong and Closed Strong `hal`-Gadgets (`lem:theprevone`, `cor:strongHgadget`) -/

section StrongHalGadget

variable {V : Type*}

/-- Sub-path restriction of a `hal`-gadget: for `s ≤ e ≤ L`, restricting `x` to `[s, e]` yields a
`hal`-gadget of order `d` and length `e - s`. -/
theorem isHalGadget_subpath {G : SimpleGraph V} [G.LocallyFinite] {d L : ℕ}
    {x : Fin (L + 1) → V} (hx : IsHalGadget G d L x) {s e : ℕ} (hse : s ≤ e) (heL : e ≤ L) :
    IsHalGadget G d (e - s) (fun t : Fin (e - s + 1) => x ⟨s + t.1, by omega⟩) := by
  refine ⟨fun t₁ t₂ h => Fin.ext (by have := congrArg Fin.val (hx.1 h); dsimp only at this; omega),
    fun t => ?_, fun t ht0 htL => ?_⟩
  · dsimp only
    have h := hx.2.1 ⟨s + t.1, by omega⟩
    have h1 : x ⟨s + t.castSucc.1, by omega⟩ = x (⟨s + t.1, by omega⟩ : Fin L).castSucc := by
      congr 1
    have h2 : x ⟨s + t.succ.1, by omega⟩ = x (⟨s + t.1, by omega⟩ : Fin L).succ := by
      congr 1
    rw [h1, h2]; exact h
  · have h := hx.2.2 ⟨s + t.1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    rcases h with hd2 | ⟨hsrc, hoff⟩
    · exact Or.inl hd2
    · refine Or.inr ⟨hsrc, fun w hadj hprev hnext => hoff w hadj ?_ ?_⟩
      · have heq : x ⟨s + t.1 - 1, by omega⟩ = x ⟨s + (t.1 - 1), by omega⟩ := by
          congr 1; exact Fin.ext (by dsimp only; omega)
        rw [heq]; exact hprev
      · have heq : x ⟨s + t.1 + 1, by omega⟩ = x ⟨s + (t.1 + 1), by omega⟩ := by
          congr 1
        rw [heq]; exact hnext

/-- Auxiliary bound function for `lem:theprevone`: `halLenBound d k 0 = d + 1` and
`halLenBound d k (r + 1) = (k + 1) * (halLenBound d k r + 2 * d + 2)`. -/
@[expose]
def halLenBound (d k : ℕ) : ℕ → ℕ
  | 0 => d + 1
  | r + 1 => (k + 1) * (halLenBound d k r + 2 * d + 2)

theorem halLenBound_zero (d k : ℕ) : halLenBound d k 0 = d + 1 := rfl

theorem halLenBound_succ (d k r : ℕ) :
    halLenBound d k (r + 1) = (k + 1) * (halLenBound d k r + 2 * d + 2) := rfl

/-- Inductive core of Lemma `lem:theprevone`: a `hal`-gadget of order `d'` and length
`≥ halLenBound d k d'` in a tree with `2`-paths bounded by `d ≥ 1` contains a strong `hal`-gadget
of some order `1 ≤ d'' ≤ d'` with `k` junctions. -/
private theorem exists_strongHal_of_halLenBound [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (h2p : ∀ {u v : V} (a : ℕ) (p : T.Walk u v), IsTwoPath T a p → a ≤ d) :
    ∀ (d' : ℕ), d' ≤ d → ∀ {L : ℕ}, halLenBound d k d' ≤ L →
      ∀ (x : Fin (L + 1) → V), IsHalGadget T d' L x →
      ∃ d'' L' : ℕ, 1 ≤ d'' ∧ d'' ≤ d' ∧
        ∃ (y : Fin (L' + 1) → V) (idx : Fin (k + 2) → ℕ), IsStrongHalGadget T d'' L' k y idx := by
  classical
  let _ := Fintype.ofFinite V
  intro d'
  induction d' with
  | zero =>
    intro _ L hL x hx
    exfalso
    have hL_ge : d + 1 ≤ L := hL
    have hall2 : ∀ (i : ℕ), 0 < i → (hiL : i < L) → T.degree (x ⟨i, by omega⟩) = 2 :=
      fun i hi0 hiL => by
        rcases hx.2.2 ⟨i, by omega⟩ hi0 hiL with hd2 | ⟨hsrc, hoff⟩
        · exact hd2
        · have hcard : 3 ≤ (T.neighborFinset (x ⟨i, by omega⟩)).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hsrc
          have hsub : ((T.neighborFinset (x ⟨i, by omega⟩)) \
              {x ⟨i - 1, by omega⟩, x ⟨i + 1, by omega⟩}).Nonempty := by
            rw [← Finset.card_pos]
            have := Finset.card_sdiff_add_card_inter (T.neighborFinset (x ⟨i, by omega⟩))
              {x ⟨i - 1, by omega⟩, x ⟨i + 1, by omega⟩}
            have h2 : (T.neighborFinset (x ⟨i, by omega⟩) ∩
                {x ⟨i - 1, by omega⟩, x ⟨i + 1, by omega⟩}).card ≤ 2 :=
              (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_le_two)
            omega
          obtain ⟨w, hw⟩ := hsub
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hw
          obtain ⟨a, ha0, hray⟩ := hoff w hw.1 hw.2.1 hw.2.2
          have hpos := isRayNbrLen_pos hray
          omega
    have h1_lt : 1 < L := by omega
    have hdeg_x1 : T.degree (x ⟨1, by omega⟩) = 2 := hall2 1 (by omega) h1_lt
    have hfind_end : ∀ (r w : V), T.Adj r w →
        ∃ (e : V), e ∈ hT.sector r w ∧ T.degree e ≠ 2 ∧
          ∀ u ∈ (hT.uniquePath r e).support, u ≠ r → u ≠ e → T.degree u = 2 := by
      intro r w hrw
      let non2 := Finset.univ.filter fun z => z ∈ hT.sector r w ∧ T.degree z ≠ 2
      have hne : non2.Nonempty := by
        obtain ⟨ℓ, hℓm, hℓmax⟩ := Finset.exists_max_image
          (Finset.univ.filter (· ∈ hT.sector r w)) (fun z => T.dist r z)
          ⟨w, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓm
        have hℓ_ne : ℓ ≠ r := fun h =>
          hT.notMem_sector_of_isChild ⟨hrw, hT.isAncestor_root r w⟩ (h ▸ hℓm)
        have hdc := degree_eq_card_children_add_one hT r hℓ_ne
        have h0 : (hT.childrenFinset r ℓ).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro c hc
          rw [SimpleGraph.IsTree.mem_childrenFinset_iff] at hc
          have hle := hℓmax c (by simp [hT.isAncestor_trans hℓm hc.isAncestor])
          have hcd : T.dist r c = T.dist r ℓ + 1 := hc.vertexLength_eq
          omega
        exact ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hℓm, by omega⟩⟩
      obtain ⟨e, hem, hemin⟩ := Finset.exists_min_image non2 (fun z => T.dist r z) hne
      simp only [non2, Finset.mem_filter, Finset.mem_univ, true_and] at hem
      refine ⟨e, hem.1, hem.2, fun u hu hur hue => ?_⟩
      by_contra hne2
      have hu_sec : u ∈ hT.sector r w := by
        have hr_child : hT.IsChild r r w := ⟨hrw, hT.isAncestor_root r w⟩
        obtain ⟨c, ⟨hrc, huc⟩, _⟩ := (hT.mem_sector_ne_iff_existsUnique_child
          (o := r) (u := r) (v := u)).mp ⟨hT.isAncestor_root r u, hur⟩
        have hcw : c = w := by
          by_contra hne
          exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hrc hr_child hne)
            (hT.isAncestor_trans huc hu) hem.1
        rwa [← hcw]
      have hle := hemin u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_sec, hne2⟩)
      have hlt : T.dist r u < T.dist r e := hT.vertexLength_lt_of_isAncestor_ne hu hue
      omega
    set r := x ⟨1, by omega⟩
    have hrw0 : T.Adj r (x 0) := (hx.2.1 ⟨0, by omega⟩).symm
    have hrw2 : T.Adj r (x ⟨2, by omega⟩) := by
      have := hx.2.1 ⟨1, by omega⟩; exact this
    have hw0_ne_w2 : x 0 ≠ x ⟨2, by omega⟩ := fun h => by
      have := congrArg Fin.val (hx.1 h); simp only [Fin.val_zero] at this; omega
    obtain ⟨e₀, he₀_sec, he₀_deg, he₀_in⟩ := hfind_end r (x 0) hrw0
    obtain ⟨e₂, he₂_sec, he₂_deg, he₂_in⟩ := hfind_end r (x ⟨2, by omega⟩) hrw2
    have hdisj := hT.disjoint_sector_of_isChild_ne
      ⟨hrw0, hT.isAncestor_root r _⟩ ⟨hrw2, hT.isAncestor_root r _⟩ hw0_ne_w2
    let q : T.Walk e₀ e₂ := (hT.uniquePath r e₀).reverse.append (hT.uniquePath r e₂)
    have hqp : q.IsPath := by
      have hp1 := (hT.uniquePath_isPath r e₀).reverse
      have hp2 := hT.uniquePath_isPath r e₂
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      refine List.Nodup.append hp1.support_nodup hp2.support_nodup.tail ?_
      intro u hu1 hu2
      have hu1' : u ∈ (hT.uniquePath r e₀).support := by
        simpa [SimpleGraph.Walk.support_reverse] using hu1
      have hu2' : u ∈ (hT.uniquePath r e₂).support := List.mem_of_mem_tail hu2
      have hur : u ≠ r := by
        intro h
        have hnd := hp2.support_nodup
        have hcons : (hT.uniquePath r e₂).support = r :: (hT.uniquePath r e₂).support.tail := by
          cases hT.uniquePath r e₂ <;> rfl
        rw [hcons] at hnd
        rw [h] at hu2
        exact (List.nodup_cons.mp hnd).1 hu2
      have hu_sec0 : u ∈ hT.sector r (x 0) := by
        obtain ⟨c, ⟨hrc, huc⟩, _⟩ := (hT.mem_sector_ne_iff_existsUnique_child
          (o := r) (u := r) (v := u)).mp ⟨hT.isAncestor_root r u, hur⟩
        have hcw : c = x 0 := by
          by_contra hne
          exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hrc
            ⟨hrw0, hT.isAncestor_root r _⟩ hne) (hT.isAncestor_trans huc hu1') he₀_sec
        rwa [← hcw]
      have hu_sec2 : u ∈ hT.sector r (x ⟨2, by omega⟩) := by
        obtain ⟨c, ⟨hrc, huc⟩, _⟩ := (hT.mem_sector_ne_iff_existsUnique_child
          (o := r) (u := r) (v := u)).mp ⟨hT.isAncestor_root r u, hur⟩
        have hcw : c = x ⟨2, by omega⟩ := by
          by_contra hne
          exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hrc
            ⟨hrw2, hT.isAncestor_root r _⟩ hne) (hT.isAncestor_trans huc hu2') he₂_sec
        rwa [← hcw]
      exact Set.disjoint_left.mp hdisj hu_sec0 hu_sec2
    have hre0_ne : r ≠ e₀ := fun h =>
      hT.notMem_sector_of_isChild ⟨hrw0, hT.isAncestor_root r _⟩
        (Eq.mp (congrArg (· ∈ hT.sector r (x 0)) h.symm) he₀_sec)
    have hq_2p : IsTwoPath T q.length q := by
      refine ⟨hqp, rfl, ?_, he₀_deg, he₂_deg, fun i hi0 hiL => ?_⟩
      · rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
          hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist]
        have h1 : 1 ≤ T.dist r e₀ := hT.connected.pos_dist_of_ne hre0_ne
        omega
      · have hv_mem : q.getVert i ∈ q.support := q.getVert_mem_support i
        have hv_ne0 : q.getVert i ≠ e₀ := fun heq => by
          have hnd := hqp.support_nodup
          have hi' : i < q.support.length := by rw [SimpleGraph.Walk.length_support]; omega
          have h0' : 0 < q.support.length := by rw [SimpleGraph.Walk.length_support]; omega
          have h1 := SimpleGraph.Walk.getVert_eq_support_getElem q (le_of_lt hiL)
          have h2 := SimpleGraph.Walk.getVert_eq_support_getElem q (Nat.zero_le _)
          rw [SimpleGraph.Walk.getVert_zero] at h2
          have helem : q.support[i]'hi' = q.support[0]'h0' := by rw [← h1, ← h2, heq]
          have := hnd.getElem_inj_iff.mp helem; omega
        have hv_ne2 : q.getVert i ≠ e₂ := fun heq => by
          have hnd := hqp.support_nodup
          have hi' : i < q.support.length := by rw [SimpleGraph.Walk.length_support]; omega
          have hL' : q.length < q.support.length := by rw [SimpleGraph.Walk.length_support]; omega
          have h1 := SimpleGraph.Walk.getVert_eq_support_getElem q (le_of_lt hiL)
          have h2 := SimpleGraph.Walk.getVert_eq_support_getElem q le_rfl
          rw [SimpleGraph.Walk.getVert_length] at h2
          have helem : q.support[i]'hi' = q.support[q.length]'hL' := by rw [← h1, ← h2, heq]
          have := hnd.getElem_inj_iff.mp helem; omega
        by_cases hvr : q.getVert i = r
        · exact hvr ▸ hdeg_x1
        · rw [SimpleGraph.Walk.mem_support_append_iff] at hv_mem
          rcases hv_mem with h1 | h2
          · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
            exact he₀_in _ h1 hvr hv_ne0
          · exact he₂_in _ h2 hvr hv_ne2
    have hdist_e2 : L - 1 ≤ T.dist r e₂ := by
      have hdist_x : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hjL : j ≤ L) →
          T.dist r (x ⟨j, by omega⟩) = j - 1 := fun j hj1 hjL => by
        let subx : Fin (j - 1 + 1) → V := fun t => x ⟨1 + t.1, by omega⟩
        have hsub_inj : Function.Injective subx := fun a b h =>
          Fin.ext (by have := congrArg Fin.val (hx.1 h); dsimp only at this; omega)
        have hsub_adj : ∀ t : Fin (j - 1), T.Adj (subx t.castSucc) (subx t.succ) := fun t => by
          have h := hx.2.1 ⟨1 + t.1, by omega⟩
          have h1 : subx t.castSucc = x (⟨1 + t.1, by omega⟩ : Fin L).castSucc := by
            dsimp only [subx]; congr 1
          have h2 : subx t.succ = x (⟨1 + t.1, by omega⟩ : Fin L).succ := by
            dsimp only [subx]; congr 1
          rw [h1, h2]; exact h
        let wp := walkOfPath subx hsub_adj
        have hwp_p := walkOfPath_isPath subx hsub_inj hsub_adj
        have hwp_eq : wp = hT.uniquePath (subx 0) (subx ⟨j - 1, by omega⟩) :=
          hT.uniquePath_eq_of_isPath hwp_p
        have hlen_eq := congrArg SimpleGraph.Walk.length hwp_eq
        rw [walkOfPath_length, hT.uniquePath_length_eq_dist] at hlen_eq
        have h0 : subx 0 = r := by dsimp only [subx, r]; congr 1
        have h1 : subx ⟨j - 1, by omega⟩ = x ⟨j, by omega⟩ := by
          dsimp only [subx]; congr 1; exact Fin.ext (by dsimp only; omega)
        rw [h0, h1] at hlen_eq; exact hlen_eq.symm
      have hmem_e2 : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hjL : j ≤ L - 1) →
          x ⟨j, by omega⟩ ∈ (hT.uniquePath r e₂).support := by
        intro j
        induction j with
        | zero => intro h; omega
        | succ j ih =>
          intro hj1 hjL
          by_cases hj0 : j = 0
          · subst hj0; exact (hT.uniquePath r e₂).start_mem_support
          · by_cases hj1' : j = 1
            · subst hj1'; exact he₂_sec
            · have hj_mem := ih (by omega) (by omega)
              have hj_ne_e2 : x ⟨j, by omega⟩ ≠ e₂ := fun heq => by
                have h2 := hall2 j (by omega) (by omega)
                rw [heq] at h2; exact he₂_deg h2
              have hx_child : hT.IsChild r (x ⟨j, by omega⟩) (x ⟨j + 1, by omega⟩) := by
                rw [hT.isChild_iff_adj_and_dist_eq]
                refine ⟨by have := hx.2.1 ⟨j, by omega⟩; exact this, ?_⟩
                rw [hdist_x (j + 1) (by omega) (by omega), hdist_x j (by omega) (by omega)]; omega
              obtain ⟨c, ⟨hjc, he2c⟩, _⟩ :=
                (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := x ⟨j, by omega⟩)
                  (v := e₂)).mp ⟨hj_mem, hj_ne_e2.symm⟩
              have hj_ne_r : x ⟨j, by omega⟩ ≠ r := fun h => by
                have := congrArg Fin.val (hx.1 h); dsimp only at this; omega
              have hdc := degree_eq_card_children_add_one hT r hj_ne_r
              have hdeg2 := hall2 j (by omega) (by omega)
              have hcard1 : (hT.childrenFinset r (x ⟨j, by omega⟩)).card = 1 := by omega
              obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hcard1
              have h1 : c ∈ hT.childrenFinset r (x ⟨j, by omega⟩) :=
                (SimpleGraph.IsTree.mem_childrenFinset_iff hT).mpr hjc
              have h2 : x ⟨j + 1, by omega⟩ ∈ hT.childrenFinset r (x ⟨j, by omega⟩) :=
                (SimpleGraph.IsTree.mem_childrenFinset_iff hT).mpr hx_child
              rw [hc₀, Finset.mem_singleton] at h1 h2
              rw [h2, ← h1]; exact he2c
      have hm := hmem_e2 (L - 1) (by omega) le_rfl
      have hne_e2 : x ⟨L - 1, by omega⟩ ≠ e₂ := fun heq => by
        have h2 := hall2 (L - 1) (by omega) (by omega)
        rw [heq] at h2; exact he₂_deg h2
      have hlt : T.dist r (x ⟨L - 1, by omega⟩) < T.dist r e₂ :=
        hT.vertexLength_lt_of_isAncestor_ne hm hne_e2
      rw [hdist_x (L - 1) (by omega) (by omega)] at hlt
      omega
    have hq_le : q.length ≤ d := h2p q.length q hq_2p
    have hq_ge : L ≤ q.length := by
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
        hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist]
      have h1 : 1 ≤ T.dist r e₀ := hT.connected.pos_dist_of_ne hre0_ne
      omega
    omega
  | succ d' ih =>
    intro hd' L hL x hx
    let isJunc (i : ℕ) : Prop :=
      ∃ (hi0 : 0 < i) (hiL : i < L) (w : V),
        T.Adj (x ⟨i, by omega⟩) w ∧ w ≠ x ⟨i - 1, by omega⟩ ∧ w ≠ x ⟨i + 1, by omega⟩ ∧
          IsRayNbrLen T (x ⟨i, by omega⟩) w (d' + 1)
    let nextJunc (prev : ℕ) : Option ℕ :=
      let S := (Finset.range L).filter fun i => prev + 2 * d < i ∧ isJunc i
      if hS : S.Nonempty then some (S.min' hS) else none
    let seq : ℕ → Option ℕ := fun m => Nat.rec (some 0) (fun _ acc => acc.bind nextJunc) m
    by_cases hgood : ∃ p : ℕ, seq k = some p ∧ p + 2 * d < L
    · rcases hgood with ⟨pk, hseqk, hpk_lt⟩
      have hsome : ∀ j ≤ k, (seq j).isSome := by
        intro j hjk
        by_contra hnone
        have hnil : seq j = none := Option.not_isSome_iff_eq_none.mp hnone
        have hprop : ∀ m, seq (j + m) = none := fun m => by
          induction m with
          | zero => simpa using hnil
          | succ m ihm =>
            change (seq (j + m)).bind nextJunc = none
            rw [ihm]; rfl
        have := hprop (k - j)
        rw [show j + (k - j) = k by omega, hseqk] at this; cases this
      let idx : Fin (k + 2) → ℕ := fun j =>
        if hj : j.1 ≤ k then (seq j.1).get (hsome j.1 hj) else L
      have hidx0 : idx 0 = 0 := by simp [idx, seq]
      have hidx_last : idx ⟨k + 1, by omega⟩ = L := by simp [idx]
      have hidx_step : ∀ j : Fin (k + 1), idx j.castSucc + 2 * d < idx j.succ := by
        intro j
        by_cases hjk : j.1 < k
        · have hj1 : j.1 ≤ k := by omega
          have hj2 : j.1 + 1 ≤ k := by omega
          have h1 : seq (j.1 + 1) = (seq j.1).bind nextJunc := rfl
          set prev := (seq j.1).get (hsome j.1 hj1)
          have hseq_j : seq j.1 = some prev := (Option.some_get _).symm
          rw [hseq_j, Option.bind_some] at h1
          have hne : nextJunc prev ≠ none := by
            intro hn; rw [hn] at h1; exact Option.isSome_iff_ne_none.mp (hsome (j.1 + 1) hj2) h1
          dsimp only [nextJunc] at h1 hne
          split_ifs at h1 hne with hS
          · have hmem := Finset.min'_mem _ hS
            simp only [Finset.mem_filter, Finset.mem_range] at hmem
            have hval : idx j.succ = ((Finset.range L).filter fun i =>
                prev + 2 * d < i ∧ isJunc i).min' hS := by
              simp only [idx, Fin.val_succ, hj2, ↓reduceDIte]
              exact Option.some.inj (by rw [Option.some_get, h1])
            have hval0 : idx j.castSucc = prev := by simp [idx, hj1, prev]
            rw [hval, hval0]; exact hmem.2.1
          · exact (hne rfl).elim
        · have hjk_eq : j.1 = k := by omega
          have hval0 : idx j.castSucc = pk := by
            simp only [idx, Fin.val_castSucc, hjk_eq, le_refl, ↓reduceDIte]
            exact Option.some.inj (by rw [Option.some_get, hseqk])
          have hval1 : idx j.succ = L := by
            simp only [idx, Fin.val_succ, hjk_eq, show ¬(k + 1 ≤ k) by omega, ↓reduceDIte]
          rw [hval0, hval1]; exact hpk_lt
      have hidx_junc : ∀ j : Fin k, isJunc (idx ⟨j.1 + 1, by omega⟩) := by
        intro j
        have hj1 : j.1 ≤ k := by omega
        have hj2 : j.1 + 1 ≤ k := by omega
        have h1 : seq (j.1 + 1) = (seq j.1).bind nextJunc := rfl
        set prev := (seq j.1).get (hsome j.1 hj1)
        have hseq_j : seq j.1 = some prev := (Option.some_get _).symm
        rw [hseq_j, Option.bind_some] at h1
        have hne : nextJunc prev ≠ none := by
          intro hn; rw [hn] at h1; exact Option.isSome_iff_ne_none.mp (hsome (j.1 + 1) hj2) h1
        dsimp only [nextJunc] at h1 hne
        split_ifs at h1 hne with hS
        · have hmem := Finset.min'_mem _ hS
          simp only [Finset.mem_filter, Finset.mem_range] at hmem
          have hval : idx ⟨j.1 + 1, by omega⟩ = ((Finset.range L).filter fun i =>
              prev + 2 * d < i ∧ isJunc i).min' hS := by
            simp only [idx, hj2, ↓reduceDIte]
            exact Option.some.inj (by rw [Option.some_get, h1])
          rw [hval]; exact hmem.2.2
        · exact (hne rfl).elim
      refine ⟨d' + 1, L, by omega, le_rfl, x, idx, by omega, hx, hidx0, hidx_last,
        fun j => by have := hidx_step j; omega, fun j => ?_⟩
      rcases hidx_junc j with ⟨hi0, hiL, w, hadj, hprev, hnext, hray⟩
      exact ⟨hiL, hi0, w, hadj, hprev, hnext, hray⟩
    · have hstop_ex : ∃ stop ≤ k, ∃ p : ℕ, seq stop = some p ∧
          ∀ i : ℕ, p + 2 * d < i → i < L → ¬isJunc i := by
        by_cases hsk : (seq k).isSome
        · set pk := (seq k).get hsk
          have hseqk : seq k = some pk := (Option.some_get _).symm
          have hge : L ≤ pk + 2 * d := by
            by_contra hlt; exact hgood ⟨pk, hseqk, by omega⟩
          exact ⟨k, le_rfl, pk, hseqk, fun i hi1 hi2 => by omega⟩
        · let bad := (Finset.range (k + 1)).filter fun m => (seq m).isNone
          have hbad_ne : bad.Nonempty := ⟨k, by simp [bad, Option.isNone_iff_eq_none,
            Option.not_isSome_iff_eq_none.mp hsk]⟩
          set m := bad.min' hbad_ne
          have hm_mem := Finset.min'_mem bad hbad_ne
          simp only [bad, Finset.mem_filter, Finset.mem_range] at hm_mem
          have hm_le : m ≤ k := by
            have h := hm_mem.1; change m < k + 1 at h; omega
          have hm_pos : 0 < m := by
            by_contra h0
            have hm0 : m = 0 := by omega
            have : seq 0 = none := Option.isNone_iff_eq_none.mp (hm0 ▸ hm_mem.2)
            cases this
          have hprev_some : (seq (m - 1)).isSome := by
            by_contra hns
            have hmem' : m - 1 ∈ bad := by
              simp only [bad, Finset.mem_filter, Finset.mem_range, Option.isNone_iff_eq_none]
              exact ⟨by omega, Option.not_isSome_iff_eq_none.mp hns⟩
            have := Finset.min'_le bad (m - 1) hmem'; omega
          set p := (seq (m - 1)).get hprev_some
          have hseqp : seq (m - 1) = some p := (Option.some_get _).symm
          have hm_eq : seq m = nextJunc p := by
            have : seq ((m - 1) + 1) = (seq (m - 1)).bind nextJunc := rfl
            rw [show m - 1 + 1 = m by omega, hseqp, Option.bind_some] at this; exact this
          have hnone : nextJunc p = none := by
            rw [← hm_eq]; exact Option.isNone_iff_eq_none.mp hm_mem.2
          refine ⟨m - 1, by omega, p, hseqp, fun i hi1 hi2 hj => ?_⟩
          dsimp only [nextJunc] at hnone
          split_ifs at hnone with hS
          exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi2, hi1, hj⟩⟩
      rcases hstop_ex with ⟨stop, hstop_le, p_stop, hseq_stop, hno_after⟩
      have hsome_le : ∀ j ≤ stop, (seq j).isSome := by
        intro j hjs
        by_contra hns
        have hnil : seq j = none := Option.not_isSome_iff_eq_none.mp hns
        have hprop : ∀ m, seq (j + m) = none := fun m => by
          induction m with
          | zero => simpa using hnil
          | succ m ihm => change (seq (j + m)).bind nextJunc = none; rw [ihm]; rfl
        have := hprop (stop - j)
        rw [show j + (stop - j) = stop by omega, hseq_stop] at this; cases this
      let pt : ℕ → ℕ := fun j =>
        if hj : j ≤ stop then (seq j).get (hsome_le j hj) else L
      have hpt0 : pt 0 = 0 := by simp [pt, seq]
      have hpt_end : pt (stop + 1) = L := by simp [pt]
      have hpt_mono_no : ∀ j ≤ stop, pt j ≤ pt (j + 1) ∧ pt (j + 1) ≤ L ∧
          ∀ i : ℕ, pt j + 2 * d < i → i < pt (j + 1) → ¬isJunc i := by
        intro j hjs
        by_cases hlt : j < stop
        · have hj1 : j + 1 ≤ stop := by omega
          have h1 : seq (j + 1) = (seq j).bind nextJunc := rfl
          set prev := (seq j).get (hsome_le j hjs)
          have hseq_j : seq j = some prev := (Option.some_get _).symm
          rw [hseq_j, Option.bind_some] at h1
          have hne : nextJunc prev ≠ none := by
            intro hn; rw [hn] at h1; exact Option.isSome_iff_ne_none.mp (hsome_le (j + 1) hj1) h1
          dsimp only [nextJunc] at h1 hne
          split_ifs at h1 hne with hS
          · have hmem := Finset.min'_mem _ hS
            simp only [Finset.mem_filter, Finset.mem_range] at hmem
            have hv0 : pt j = prev := by simp [pt, hjs, prev]
            have hv1 : pt (j + 1) = ((Finset.range L).filter fun i =>
                prev + 2 * d < i ∧ isJunc i).min' hS := by
              simp only [pt, hj1, ↓reduceDIte]
              exact Option.some.inj (by rw [Option.some_get, h1])
            rw [hv0, hv1]
            refine ⟨by omega, by omega, fun i hi1 hi2 hij => ?_⟩
            have hle := Finset.min'_le ((Finset.range L).filter fun i =>
                prev + 2 * d < i ∧ isJunc i) i
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi1, hij⟩)
            omega
          · exact (hne rfl).elim
        · have hjeq : j = stop := by omega
          rw [hjeq]
          have hv0 : pt stop = p_stop := by
            simp only [pt, le_refl, ↓reduceDIte]
            exact Option.some.inj (by rw [Option.some_get, hseq_stop])
          have hv1 : pt (stop + 1) = L := by simp [pt]
          have hp_le_L : p_stop ≤ L := by
            by_cases h0 : stop = 0
            · subst h0; have : p_stop = 0 := Option.some.inj hseq_stop.symm; omega
            · have hprev : seq stop = (seq (stop - 1)).bind nextJunc := by
                have : seq ((stop - 1) + 1) = (seq (stop - 1)).bind nextJunc := rfl
                rwa [show stop - 1 + 1 = stop by omega] at this
              set prev := (seq (stop - 1)).get (hsome_le (stop - 1) (by omega))
              have hp1 : seq (stop - 1) = some prev := (Option.some_get _).symm
              rw [hp1, Option.bind_some, hseq_stop] at hprev
              dsimp only [nextJunc] at hprev
              split_ifs at hprev with hS
              have hmem := Finset.min'_mem _ hS
              simp only [Finset.mem_filter, Finset.mem_range] at hmem
              have := Option.some.inj hprev.symm; omega
          rw [hv0, hv1]
          exact ⟨hp_le_L, le_rfl, hno_after⟩
      have hsum_eq : ∑ j ∈ Finset.range (stop + 1), (pt (j + 1) - pt j) = L := by
        have htel : ∀ r ≤ stop + 1, ∑ j ∈ Finset.range r, (pt (j + 1) - pt j) = pt r := by
          intro r hr
          induction r with
          | zero => simp [hpt0]
          | succ r ihr =>
            rw [Finset.sum_range_succ, ihr (by omega)]
            have hle := (hpt_mono_no r (by omega)).1; omega
        rw [htel (stop + 1) le_rfl, hpt_end]
      have hex_big : ∃ j₀ ≤ stop, halLenBound d k d' + 2 * d + 2 ≤ pt (j₀ + 1) - pt j₀ := by
        by_contra hall
        push Not at hall
        have hle : ∑ j ∈ Finset.range (stop + 1), (pt (j + 1) - pt j) ≤
            (stop + 1) * (halLenBound d k d' + 2 * d + 1) := by
          calc _ ≤ ∑ _ ∈ Finset.range (stop + 1), (halLenBound d k d' + 2 * d + 1) :=
                Finset.sum_le_sum fun j hj => by
                  have := hall j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)); omega
            _ = (stop + 1) * (halLenBound d k d' + 2 * d + 1) := by simp
        rw [hsum_eq] at hle
        have hbd : halLenBound d k (d' + 1) = (k + 1) * (halLenBound d k d' + 2 * d + 2) := rfl
        have h1 : (stop + 1) * (halLenBound d k d' + 2 * d + 1) <
            (k + 1) * (halLenBound d k d' + 2 * d + 2) := by nlinarith
        omega
      rcases hex_big with ⟨j₀, hj₀, hgap⟩
      obtain ⟨_, hpt_le_L, hno_in⟩ := hpt_mono_no j₀ hj₀
      set s := pt j₀ + 2 * d + 1
      set e := pt (j₀ + 1) - 1
      have hse : s ≤ e := by omega
      have heL : e ≤ L := by omega
      have hsub_len : halLenBound d k d' ≤ e - s := by omega
      let y : Fin (e - s + 1) → V := fun t => x ⟨s + t.1, by omega⟩
      have hy_hal : IsHalGadget T d' (e - s) y := by
        have hbase := isHalGadget_subpath hx hse heL
        refine ⟨hbase.1, hbase.2.1, fun t ht0 htL => ?_⟩
        rcases hbase.2.2 t ht0 htL with hd2 | ⟨hsrc, hoff⟩
        · exact Or.inl hd2
        · refine Or.inr ⟨hsrc, fun w hadj hprev hnext => ?_⟩
          obtain ⟨a, ha_le, hray⟩ := hoff w hadj hprev hnext
          have ha_ne : a ≠ d' + 1 := by
            intro ha_eq; subst ha_eq
            apply hno_in (s + t.1) (by omega) (by omega)
            refine ⟨by omega, by omega, w, hadj, ?_, ?_, hray⟩
            · have heq : x ⟨s + t.1 - 1, by omega⟩ = y ⟨t.1 - 1, by omega⟩ := by
                dsimp only [y]; congr 1; exact Fin.ext (by dsimp only; omega)
              rw [heq]; exact hprev
            · have heq : x ⟨s + t.1 + 1, by omega⟩ = y ⟨t.1 + 1, by omega⟩ := by
                dsimp only [y]; congr 1
              rw [heq]; exact hnext
          exact ⟨a, by omega, hray⟩
      obtain ⟨d'', L', hd''1, hd''le, z, idx, hstr⟩ := ih (by omega) hsub_len y hy_hal
      exact ⟨d'', L', hd''1, by omega, z, idx, hstr⟩

/-- **Lemma `lem:theprevone`**: in any finite tree `T` whose `2`-paths have length `≤ d` (`d ≥ 1`),
for every `k ≥ 1` there exists `L > 0` (explicitly `halLenBound d k d`) such that any `hal`-gadget
of order `d` and length `≥ L` yields a strong `hal`-gadget of some order `1 ≤ d' ≤ d` with `k`
junctions. -/
theorem lem_theprevone [Finite V] {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (h2p : ∀ {u v : V} (a : ℕ) (p : T.Walk u v), IsTwoPath T a p → a ≤ d)
    {L : ℕ} (hL : halLenBound d k d ≤ L) (x : Fin (L + 1) → V) (hx : IsHalGadget T d L x) :
    ∃ d' L' : ℕ, 1 ≤ d' ∧ d' ≤ d ∧
      ∃ (y : Fin (L' + 1) → V) (idx : Fin (k + 2) → ℕ), IsStrongHalGadget T d' L' k y idx :=
  exists_strongHal_of_halLenBound hT hd hk h2p d le_rfl hL x hx

/-- **Corollary `cor:strongHgadget`**: applying `lem_theprevone` with `k + 2` junctions and
dropping the first and last junction yields a *closed* strong `hal`-gadget with `k` junctions. -/
theorem cor_strongHgadget [Finite V] {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (h2p : ∀ {u v : V} (a : ℕ) (p : T.Walk u v), IsTwoPath T a p → a ≤ d)
    {L : ℕ} (hL : halLenBound d (k + 2) d ≤ L) (x : Fin (L + 1) → V) (hx : IsHalGadget T d L x) :
    ∃ d' L' : ℕ, 1 ≤ d' ∧ d' ≤ d ∧
      ∃ (y : Fin (L' + 1) → V) (idx : Fin (k + 2) → ℕ),
        IsClosedStrongHalGadget T d' L' k y idx := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨d', L', hd'1, hd'le, y, idx, hstr⟩ :=
    lem_theprevone hT hd (by omega : 1 ≤ k + 2) h2p hL x hx
  rcases hstr with ⟨_, hy_hal, hidx0, hidxL, hstep, hjunc⟩
  have hmono : ∀ a b : Fin (k + 4), a.1 < b.1 → idx a + 2 * d' < idx b := by
    intro a b hab
    have haux : ∀ m : ℕ, ∀ (a₀ : ℕ) (ha₀ : a₀ + m + 1 < k + 4),
        idx ⟨a₀, by omega⟩ + 2 * d' < idx ⟨a₀ + m + 1, ha₀⟩ := by
      intro m
      induction m with
      | zero =>
        intro a₀ ha₀
        exact hstep ⟨a₀, by omega⟩
      | succ m ihm =>
        intro a₀ ha₀
        have h1 := ihm a₀ (by omega)
        have h2 := hstep ⟨a₀ + m + 1, by omega⟩
        dsimp only [Fin.castSucc_mk, Fin.succ_mk] at h2
        have hfin : (⟨a₀ + (m + 1) + 1, ha₀⟩ : Fin (k + 4)) = ⟨a₀ + m + 1 + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin]; omega
    have := haux (b.1 - a.1 - 1) a.1 (by omega)
    have h1 : (⟨a.1, by omega⟩ : Fin (k + 4)) = a := Fin.ext rfl
    have h2 : (⟨a.1 + (b.1 - a.1 - 1) + 1, by omega⟩ : Fin (k + 4)) = b :=
      Fin.ext (by dsimp only; omega)
    rwa [h1, h2] at this
  let idx' : Fin (k + 2) → ℕ := fun j =>
    if j.1 = 0 then 0
    else if j.1 = k + 1 then L'
    else idx ⟨j.1 + 1, by omega⟩
  have hstr' : IsStrongHalGadget T d' L' k y idx' := by
    refine ⟨hd'1, hy_hal, by simp [idx'], by simp [idx'], fun j => ?_, fun j => ?_⟩
    · dsimp only [idx', Fin.val_castSucc, Fin.val_succ]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte, Nat.zero_add,
          show ¬(1 = 0) by omega, show ¬(1 = k + 1) by omega]
        have := hmono ⟨0, by omega⟩ ⟨2, by omega⟩ (by dsimp only; omega)
        change idx 0 + 2 * d' < idx ⟨2, _⟩ at this
        rw [hidx0, zero_add] at this; exact this
      · by_cases hjk : j.1 = k
        · simp only [hjk, show ¬(k = 0) by omega, show ¬(k = k + 1) by omega,
            show ¬(k + 1 = 0) by omega, ↓reduceIte]
          have := hmono ⟨k + 1, by omega⟩ ⟨k + 3, by omega⟩ (by dsimp only; omega)
          rw [hidxL] at this; exact this
        · simp only [hj0, show ¬(j.1 = k + 1) by omega, show ¬(j.1 + 1 = 0) by omega,
            show ¬(j.1 + 1 = k + 1) by omega, ↓reduceIte]
          exact hstep ⟨j.1 + 1, by omega⟩
    · have hval : idx' ⟨j.1 + 1, by omega⟩ = idx ⟨j.1 + 2, by omega⟩ := by
        simp only [idx', show ¬(j.1 + 1 = 0) by omega,
          show ¬(j.1 + 1 = k + 1) by omega, ↓reduceIte]
      have hj := hjunc ⟨j.1 + 1, by omega⟩
      simpa only [hval] using hj
  have hjunc_src : ∀ m : Fin (k + 2), ∃ hlt : idx ⟨m.1 + 1, by omega⟩ < L',
      IsSource T (y ⟨idx ⟨m.1 + 1, by omega⟩, by omega⟩) := by
    intro m
    rcases hjunc m with ⟨hlt, _, w, _, _, _, hray⟩
    exact ⟨hlt, hray.2.choose_spec.choose_spec.1.2.1⟩
  have hnot_fork_between : ∀ (a b c : ℕ) (ha : a < b) (hb : b < c) (hc : c ≤ L'),
      IsSource T (y ⟨a, by omega⟩) → IsSource T (y ⟨b, by omega⟩) →
      IsSource T (y ⟨c, by omega⟩) → ¬IsFork T (y ⟨b, by omega⟩) := by
    intro a b c ha hb hc hsa hsb hsc hf
    have hprev_adj : T.Adj (y ⟨b, by omega⟩) (y ⟨b - 1, by omega⟩) := by
      have h := hy_hal.2.1 ⟨b - 1, by omega⟩
      have h1 : y (⟨b - 1, by omega⟩ : Fin L').succ = y ⟨b, by omega⟩ := by
        congr 1; exact Fin.ext (by dsimp only [Fin.val_succ]; omega)
      have h2 : y (⟨b - 1, by omega⟩ : Fin L').castSucc = y ⟨b - 1, by omega⟩ := rfl
      rw [← h1, ← h2]; exact h.symm
    have hnext_adj : T.Adj (y ⟨b, by omega⟩) (y ⟨b + 1, by omega⟩) := by
      have := hy_hal.2.1 ⟨b, by omega⟩; exact this
    have hne_pn : y ⟨b - 1, by omega⟩ ≠ y ⟨b + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val (hy_hal.1 h); dsimp only at this; omega
    have hsec_left : y ⟨a, by omega⟩ ∈ hT.sector (y ⟨b, by omega⟩) (y ⟨b - 1, by omega⟩) := by
      let suby : Fin (b - a + 1) → V := fun t => y ⟨b - t.1, by omega⟩
      have hsub_inj : Function.Injective suby := fun t₁ t₂ h =>
        Fin.ext (by have := congrArg Fin.val (hy_hal.1 h); dsimp only at this; omega)
      have hsub_adj : ∀ t : Fin (b - a), T.Adj (suby t.castSucc) (suby t.succ) := fun t => by
        have h := hy_hal.2.1 ⟨b - (t.1 + 1), by omega⟩
        have h1 : suby t.castSucc = y (⟨b - (t.1 + 1), by omega⟩ : Fin L').succ := by
          dsimp only [suby]; congr 1
          exact Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_succ]; omega)
        have h2 : suby t.succ = y (⟨b - (t.1 + 1), by omega⟩ : Fin L').castSucc := by
          dsimp only [suby]; congr 1
        rw [h1, h2]; exact h.symm
      let w := walkOfPath suby hsub_adj
      have hw_eq : w = hT.uniquePath (suby 0) (suby ⟨b - a, by omega⟩) :=
        hT.uniquePath_eq_of_isPath (walkOfPath_isPath suby hsub_inj hsub_adj)
      have h0 : suby 0 = y ⟨b, by omega⟩ := by
        dsimp only [suby]; congr 1
      have he : suby ⟨b - a, by omega⟩ = y ⟨a, by omega⟩ := by
        dsimp only [suby]; congr 1; exact Fin.ext (by dsimp only; omega)
      have h1 : suby ⟨1, by omega⟩ = y ⟨b - 1, by omega⟩ := rfl
      rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def,
        ← h0, ← he, ← hw_eq, walkOfPath_support]
      simp only [List.mem_map, List.mem_finRange, true_and]
      exact ⟨⟨1, by omega⟩, h1⟩
    have hsec_right : y ⟨c, by omega⟩ ∈ hT.sector (y ⟨b, by omega⟩) (y ⟨b + 1, by omega⟩) := by
      let suby : Fin (c - b + 1) → V := fun t => y ⟨b + t.1, by omega⟩
      have hsub_inj : Function.Injective suby := fun t₁ t₂ h =>
        Fin.ext (by have := congrArg Fin.val (hy_hal.1 h); dsimp only at this; omega)
      have hsub_adj : ∀ t : Fin (c - b), T.Adj (suby t.castSucc) (suby t.succ) := fun t => by
        have h := hy_hal.2.1 ⟨b + t.1, by omega⟩
        have h1 : suby t.castSucc = y (⟨b + t.1, by omega⟩ : Fin L').castSucc := by
          dsimp only [suby]; congr 1
        have h2 : suby t.succ = y (⟨b + t.1, by omega⟩ : Fin L').succ := by
          dsimp only [suby]; congr 1
        rw [h1, h2]; exact h
      let w := walkOfPath suby hsub_adj
      have hw_eq : w = hT.uniquePath (suby 0) (suby ⟨c - b, by omega⟩) :=
        hT.uniquePath_eq_of_isPath (walkOfPath_isPath suby hsub_inj hsub_adj)
      have h0 : suby 0 = y ⟨b, by omega⟩ := by
        dsimp only [suby]; congr 1
      have he : suby ⟨c - b, by omega⟩ = y ⟨c, by omega⟩ := by
        dsimp only [suby]; congr 1; exact Fin.ext (by dsimp only; omega)
      have h1 : suby ⟨1, by omega⟩ = y ⟨b + 1, by omega⟩ := rfl
      rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def,
        ← h0, ← he, ← hw_eq, walkOfPath_support]
      simp only [List.mem_map, List.mem_finRange, true_and]
      exact ⟨⟨1, by omega⟩, h1⟩
    have hnr_l : ¬IsRayNbr T (y ⟨b, by omega⟩) (y ⟨b - 1, by omega⟩) :=
      (not_isRayNbr_iff_exists_source hT hsb hprev_adj).mpr ⟨_, hsec_left, hsa⟩
    have hnr_r : ¬IsRayNbr T (y ⟨b, by omega⟩) (y ⟨b + 1, by omega⟩) :=
      (not_isRayNbr_iff_exists_source hT hsb hnext_adj).mpr ⟨_, hsec_right, hsc⟩
    have hsub : ({y ⟨b - 1, by omega⟩, y ⟨b + 1, by omega⟩} : Finset V) ⊆
        (T.neighborFinset (y ⟨b, by omega⟩)).filter
          (fun w => ¬IsRayNbr T (y ⟨b, by omega⟩) w) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact ⟨hprev_adj, hnr_l⟩
      · exact ⟨hnext_adj, hnr_r⟩
    have hge2 := Finset.card_le_card hsub
    rw [Finset.card_pair hne_pn, ← degnl_eq_card_filter] at hge2
    have hnl1 := hf.2; omega
  refine ⟨d', L', hd'1, hd'le, y, idx', hstr', hk, fun h1 hk' => ?_⟩
  have hval1 : idx' ⟨1, by omega⟩ = idx ⟨2, by omega⟩ := by
    simp only [idx', show ¬(1 = 0) by omega, show ¬(1 = k + 1) by omega, ↓reduceIte]
  have hvalk : idx' ⟨k, by omega⟩ = idx ⟨k + 1, by omega⟩ := by
    simp only [idx', show ¬(k = 0) by omega, show ¬(k = k + 1) by omega, ↓reduceIte]
  obtain ⟨hL1, hsrc1⟩ := hjunc_src ⟨0, by omega⟩
  obtain ⟨hL2, hsrc2⟩ := hjunc_src ⟨1, by omega⟩
  obtain ⟨hLk1, hsrck1⟩ := hjunc_src ⟨k, by omega⟩
  obtain ⟨hLk2, hsrck2⟩ := hjunc_src ⟨k + 1, by omega⟩
  have hLk2' : idx ⟨k + 2, by omega⟩ < L' := hLk2
  constructor
  · have hlt1 : idx ⟨1, by omega⟩ < idx ⟨2, by omega⟩ := by
      have := hmono ⟨1, by omega⟩ ⟨2, by omega⟩ (by dsimp only; omega); omega
    have hlt2 : idx ⟨2, by omega⟩ < idx ⟨k + 2, by omega⟩ := by
      have := hmono ⟨2, by omega⟩ ⟨k + 2, by omega⟩ (by dsimp only; omega); omega
    have hnf := hnot_fork_between (idx ⟨1, by omega⟩) (idx ⟨2, by omega⟩) (idx ⟨k + 2, by omega⟩)
      hlt1 hlt2 (by omega) hsrc1 hsrc2 hsrck2
    have heq : y ⟨idx' ⟨1, by omega⟩, by omega⟩ = y ⟨idx ⟨2, by omega⟩, by omega⟩ := by
      congr 1; exact Fin.ext hval1
    rw [heq]; exact hnf
  · have hlt1 : idx ⟨1, by omega⟩ < idx ⟨k + 1, by omega⟩ := by
      have := hmono ⟨1, by omega⟩ ⟨k + 1, by omega⟩ (by dsimp only; omega); omega
    have hlt2 : idx ⟨k + 1, by omega⟩ < idx ⟨k + 2, by omega⟩ := by
      have := hmono ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ (by dsimp only; omega); omega
    have hnf := hnot_fork_between (idx ⟨1, by omega⟩) (idx ⟨k + 1, by omega⟩)
      (idx ⟨k + 2, by omega⟩) hlt1 hlt2 (by omega) hsrc1 hsrck1 hsrck2
    have heq : y ⟨idx' ⟨k, by omega⟩, by omega⟩ = y ⟨idx ⟨k + 1, by omega⟩, by omega⟩ := by
      congr 1; exact Fin.ext hvalk
    rw [heq]; exact hnf

end StrongHalGadget

end Papers.arxiv_2301_01696
