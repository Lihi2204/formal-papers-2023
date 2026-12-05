module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Engbers, David Galvin, and Cliff Smyth (Clifford Smyth),
"Reciprocals of thinned exponential series", arXiv:2303.14057v1 (4-arxiv-submission-2.tex,
2023-03-24), https://arxiv.org/abs/2303.14057v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_14057.StretchedInvolutionProps

/-!
# `(b, r)`-Stretched Involution: Order-Isomorphism Equivariance, `(1, 2)` Agreement & Examples

Proof that `involutionStretched b r A B` commutes with order-isomorphism transport (`s ≃o t`),
specializes at `(b, r) = (1, 2)` to `involutionR2 A B`, and matches the explicit `(b, r) = (3, 2)`
and `(b, r) = (1, 6)` transitions in Examples 4.1 and 4.2 of Engbers, Galvin, and Smyth,
*"Reciprocals of thinned exponential series"*
([arXiv:2303.14057v1](https://arxiv.org/abs/2303.14057v1), `4-arxiv-submission-2.tex`), proved
under standard Lean axioms.

## Main declarations & source correspondence (`4-arxiv-submission-2.tex`)
- **Sec. 4.1–4.2 order-isomorphism equivariance & `(1, 2)` agreement**:
  `transport_orderIso_involutionStretched`, `involutionStretched_one_two_eq_involutionR2`.
- **Sec. 4.1, Example 4.1 (`b = 3, r = 2` on `[12]`, ll. 550–557)**:
  `involutionStretched_example_b3`.
- **Sec. 4.1, Example 4.2 (`b = 1, r = 6` on `[12]`, ll. 576–578)**:
  `involutionStretched_example_r6`.
-/

public section
namespace Papers.arxiv_2303_14057
open Combinatorics

section StretchedEquivariance

private def restrictOrderIsoSdiff {s t : Finset ℕ} (e : s ≃o t) (U : Finset ℕ) :
    (s \ U : Finset ℕ) ≃o (t \ OrderedSetPartition.mapBlock e.toEquiv U : Finset ℕ) where
  toFun x := ⟨(e ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩).1, Finset.mem_sdiff.mpr
    ⟨(e _).2, fun h ↦ (Finset.mem_sdiff.mp x.2).2
      ((OrderedSetPartition.coe_apply_mem_mapBlock e.toEquiv _).mp h)⟩⟩
  invFun y := ⟨(e.symm ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩).1, Finset.mem_sdiff.mpr
    ⟨(e.symm _).2, fun h ↦ (Finset.mem_sdiff.mp y.2).2
      ((OrderedSetPartition.mem_mapBlock_iff e.toEquiv).mpr ⟨(Finset.mem_sdiff.mp y.2).1, h⟩)⟩⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_rel_iff' {x₁ x₂} := by
    change (e ⟨x₁.1, _⟩).1 ≤ (e ⟨x₂.1, _⟩).1 ↔ x₁ ≤ x₂
    exact (Subtype.mk_le_mk.symm.trans e.le_iff_le).trans Subtype.mk_le_mk
private lemma mapBlock_restrictOrderIsoSdiff {s t : Finset ℕ} (e : s ≃o t)
    {U C : Finset ℕ} (hC : C ⊆ s \ U) :
    OrderedSetPartition.mapBlock (restrictOrderIsoSdiff e U).toEquiv C =
      OrderedSetPartition.mapBlock e.toEquiv C := by
  ext y; simp only [OrderedSetPartition.mem_mapBlock_iff, Finset.mem_sdiff]
  refine ⟨fun ⟨⟨hyt, _⟩, hxC⟩ ↦ ⟨hyt, hxC⟩, fun ⟨hyt, hxC⟩ ↦ ⟨⟨hyt, fun ⟨_, hxU⟩ ↦ ?_⟩, hxC⟩⟩
  exact (Finset.mem_sdiff.mp (hC hxC)).2 hxU
private lemma mapBlock_union {s t : Finset ℕ} (e : s ≃ t) (C D : Finset ℕ) :
    OrderedSetPartition.mapBlock e (C ∪ D) =
      OrderedSetPartition.mapBlock e C ∪ OrderedSetPartition.mapBlock e D := by
  ext y; simp only [OrderedSetPartition.mem_mapBlock_iff, Finset.mem_union]
  exact ⟨fun ⟨hy, h⟩ ↦ h.elim (fun h ↦ Or.inl ⟨hy, h⟩) fun h ↦ Or.inr ⟨hy, h⟩,
    fun h ↦ h.elim (fun ⟨hy, h⟩ ↦ ⟨hy, Or.inl h⟩) fun ⟨hy, h⟩ ↦ ⟨hy, Or.inr h⟩⟩
private lemma mapBlock_foldr_union {s t : Finset ℕ} (e : s ≃ t) :
    ∀ M : List (Finset ℕ),
      (M.map (OrderedSetPartition.mapBlock e)).foldr (· ∪ ·) (∅ : Finset ℕ) =
        OrderedSetPartition.mapBlock e (M.foldr (· ∪ ·) (∅ : Finset ℕ))
  | [] => by ext y; simp
  | C :: cs => by simp [mapBlock_foldr_union e cs, mapBlock_union]
private lemma getLast_dropLast_map {α β : Type*} (f : α → β) {l : List α}
    (h₁ : l.dropLast ≠ []) (h₂ : (l.map f).dropLast ≠ []) :
    (l.map f).dropLast.getLast h₂ = f (l.dropLast.getLast h₁) := by
  have heq : (l.map f).dropLast = l.dropLast.map f := List.map_dropLast.symm
  revert h₂; rw [heq]; intro h₂; exact List.getLast_map h₂
private lemma card_getLast_transport {s t : Finset ℕ} (e : s ≃ t) (P : OrderedSetPartition s)
    (hne : P.blocks ≠ [])
    (hneT : (OrderedSetPartition.transport e P).blocks ≠ [] := by simp [hne]) :
    ((OrderedSetPartition.transport e P).blocks.getLast hneT).card =
      (P.blocks.getLast hne).card := by
  rw [show (OrderedSetPartition.transport e P).blocks.getLast hneT =
    OrderedSetPartition.mapBlock e (P.blocks.getLast hne) from List.getLast_map hneT,
    OrderedSetPartition.card_mapBlock_of_subset e (P.blocks_subset (List.getLast_mem hne))]
private lemma card_getLast_dropLast_transport {s t : Finset ℕ} (e : s ≃ t)
    (P : OrderedSetPartition s) (h₂ : 2 ≤ P.blocks.length)
    (h₂T : 2 ≤ (OrderedSetPartition.transport e P).blocks.length := by simpa using h₂) :
    ((OrderedSetPartition.transport e P).blocks.dropLast.getLast
      ((OrderedSetPartition.transport e P).dropLast_blocks_ne_nil_of_two_le h₂T)).card =
      (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card := by
  have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
  have hQneT := (OrderedSetPartition.transport e P).dropLast_blocks_ne_nil_of_two_le h₂T
  rw [show (OrderedSetPartition.transport e P).blocks.dropLast.getLast hQneT =
    OrderedSetPartition.mapBlock e (P.blocks.dropLast.getLast hQne) from
    getLast_dropLast_map _ hQne hQneT, OrderedSetPartition.card_mapBlock_of_subset e
    (P.blocks_subset (List.dropLast_subset _ (List.getLast_mem hQne)))]
private lemma blockLt_getLast_transport_iff {s t : Finset ℕ} (e : s ≃o t)
    (P : OrderedSetPartition s) (h₂ : 2 ≤ P.blocks.length)
    (h₂T : 2 ≤ (OrderedSetPartition.transport e.toEquiv P).blocks.length := by simpa using h₂) :
    BlockLt ((OrderedSetPartition.transport e.toEquiv P).blocks.dropLast.getLast
        ((OrderedSetPartition.transport e.toEquiv P).dropLast_blocks_ne_nil_of_two_le h₂T))
      ((OrderedSetPartition.transport e.toEquiv P).blocks.getLast
        ((OrderedSetPartition.transport e.toEquiv P).blocks_ne_nil_of_two_le h₂T)) ↔
      BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
        (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)) := by
  have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
  have hneT := (OrderedSetPartition.transport e.toEquiv P).blocks_ne_nil_of_two_le h₂T
  have hQneT := (OrderedSetPartition.transport e.toEquiv P).dropLast_blocks_ne_nil_of_two_le h₂T
  have hlast₁ : (OrderedSetPartition.transport e.toEquiv P).blocks.getLast hneT =
      OrderedSetPartition.mapBlock e.toEquiv (P.blocks.getLast hne) := List.getLast_map hneT
  have hlast₂ : (OrderedSetPartition.transport e.toEquiv P).blocks.dropLast.getLast hQneT =
      OrderedSetPartition.mapBlock e.toEquiv (P.blocks.dropLast.getLast hQne) :=
    getLast_dropLast_map _ hQne hQneT
  rw [blockLt_congr hlast₂ hlast₁]
  exact blockLt_mapBlock_orderIso e
    (P.blocks_subset (List.dropLast_subset _ (List.getLast_mem hQne)))
    (P.blocks_subset (List.getLast_mem hne))
private lemma isChain_blockLt_map_mapBlock_iff {s t : Finset ℕ} (e : s ≃o t) :
    ∀ {M : List (Finset ℕ)}, (∀ C ∈ M, C ⊆ s) →
      ((M.map (OrderedSetPartition.mapBlock e.toEquiv)).IsChain BlockLt ↔ M.IsChain BlockLt)
  | [], _ => by simp
  | [_], _ => by simp
  | C :: D :: rest, hsub => by
    simp only [List.map_cons, List.isChain_cons_cons]
    have ih := isChain_blockLt_map_mapBlock_iff e (M := D :: rest)
      fun E hE ↦ hsub E (List.mem_cons_of_mem C hE)
    simp only [List.map_cons] at ih
    rw [blockLt_mapBlock_orderIso e (hsub C List.mem_cons_self)
        (hsub D (List.mem_cons_of_mem C List.mem_cons_self)), ih]
private lemma canRGroup_transport_iff (b r : ℕ) {s t : Finset ℕ} (e : s ≃o t)
    (P : OrderedSetPartition s) :
    CanRGroup b r (OrderedSetPartition.transport e.toEquiv P) ↔ CanRGroup b r P := by
  simp only [canRGroup_def, canRGroupList_def, OrderedSetPartition.blocks_transport,
    List.length_map, ← List.map_drop]
  rcases hd : P.blocks.drop (P.blocks.length - r) with _ | ⟨D, rest⟩
  · simp
  · have hsub : ∀ C ∈ D :: rest, C ⊆ s := fun C hC ↦
      P.blocks_subset (List.mem_of_mem_drop (hd ▸ hC))
    have hch_iff := isChain_blockLt_map_mapBlock_iff e hsub
    simp only [List.map_cons] at hch_iff ⊢
    rw [hch_iff, OrderedSetPartition.card_mapBlock_of_subset e.toEquiv (hsub D List.mem_cons_self)]
    refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h M hM ↦ ?_, fun h M' hM' ↦ ?_⟩
    · have hm := h _ (List.mem_map_of_mem hM)
      rwa [OrderedSetPartition.card_mapBlock_of_subset e.toEquiv
        (hsub M (List.mem_cons_of_mem D hM))] at hm
    · rcases List.mem_map.mp hM' with ⟨M, hM, rfl⟩
      rw [OrderedSetPartition.card_mapBlock_of_subset e.toEquiv
        (hsub M (List.mem_cons_of_mem D hM))]
      exact h M hM
private lemma splitListChunks_map (b : ℕ) (g : ℕ → ℕ) :
    ∀ (m : ℕ) (l : List ℕ), splitListChunks b m (l.map g) = (splitListChunks b m l).map (List.map g)
  | 0, _ => by simp
  | m + 1, l => by
    rw [splitListChunks_succ, splitListChunks_succ, List.length_map, ← List.map_take,
      ← List.map_drop, splitListChunks_map b g m, List.map_append, List.map_singleton]
private lemma pmap_eq_map_total {s t : Finset ℕ} (e : s ≃o t) :
    ∀ (l : List ℕ) (hmem : ∀ a ∈ l, a ∈ s),
      l.pmap (fun a ha ↦ (e ⟨a, ha⟩).1) hmem = l.map fun a ↦ if ha : a ∈ s then (e ⟨a, ha⟩).1 else 0
  | [], _ => rfl
  | a :: as, hmem => by
    simp [hmem a List.mem_cons_self,
      pmap_eq_map_total e as fun z hz ↦ hmem z (List.mem_cons_of_mem a hz)]
private lemma splitListChunks_sort_mapBlock_orderIso (b m : ℕ) {s t : Finset ℕ}
    (e : s ≃o t) {L : Finset ℕ} (hL : L ⊆ s) :
    (splitListChunks b m ((OrderedSetPartition.mapBlock e.toEquiv L).sort (· ≤ ·))).map
      List.toFinset =
      ((splitListChunks b m (L.sort (· ≤ ·))).map List.toFinset).map
        (OrderedSetPartition.mapBlock e.toEquiv) := by
  let g : ℕ → ℕ := fun a ↦ if ha : a ∈ s then (e ⟨a, ha⟩).1 else 0
  rw [OrderedSetPartition.sort_mapBlock_orderIso e hL, pmap_eq_map_total e,
    splitListChunks_map b g m, List.map_map, List.map_map]
  refine List.map_congr_left fun c hc ↦ ?_
  have hc_sub : ∀ a ∈ c, a ∈ s := fun a ha ↦ hL ((Finset.mem_sort (· ≤ ·)).mp
    (flatten_splitListChunks b m (L.sort (· ≤ ·)) ▸ List.mem_flatten.mpr ⟨c, hc, ha⟩))
  ext y; simp only [Function.comp_apply, List.mem_toFinset, List.mem_map,
    OrderedSetPartition.mem_mapBlock_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, hac, rfl⟩
    have ha := hc_sub a hac
    have hEq : g a = (e ⟨a, ha⟩).1 := by simp [g, ha]
    exact hEq ▸ ⟨(e ⟨a, ha⟩).2, by simpa [ha] using hac⟩
  · rintro ⟨hyt, hx⟩
    exact ⟨(e.symm ⟨y, hyt⟩).1, hx, by simp [g, (e.symm ⟨y, hyt⟩).2]⟩
private lemma blocks_involutionStretched_transport_dropLast (b r : ℕ) (A B : Set ℕ)
    {s t : Finset ℕ} (e : s ≃o t) (P : OrderedSetPartition s) (hne : P.blocks ≠ [])
    (hneT : (OrderedSetPartition.transport e.toEquiv P).blocks ≠ [] := by simp [hne])
    (ih : ∀ {u : Finset ℕ} (e' : (s \ P.blocks.getLast hne : Finset ℕ) ≃o u),
      OrderedSetPartition.transport e'.toEquiv (involutionStretched b r A B (P.dropLast hne)) =
        involutionStretched b r A B (OrderedSetPartition.transport e'.toEquiv (P.dropLast hne))) :
    (involutionStretched b r A B ((OrderedSetPartition.transport e.toEquiv P).dropLast hneT)).blocks
      = (involutionStretched b r A B (P.dropLast hne)).blocks.map
          (OrderedSetPartition.mapBlock e.toEquiv) := by
  have hdl : (OrderedSetPartition.transport e.toEquiv P).dropLast hneT =
      (OrderedSetPartition.transport (restrictOrderIsoSdiff e (P.blocks.getLast hne)).toEquiv
        (P.dropLast hne)).cast (by simp [List.getLast_map]) := by
    ext1; rw [OrderedSetPartition.blocks_dropLast, OrderedSetPartition.blocks_cast,
      OrderedSetPartition.blocks_transport, OrderedSetPartition.blocks_transport,
      OrderedSetPartition.blocks_dropLast, ← List.map_dropLast]
    exact (List.map_congr_left fun C hC ↦
      mapBlock_restrictOrderIsoSdiff e ((P.dropLast hne).blocks_subset hC)).symm
  rw [hdl, involutionStretched_cast, OrderedSetPartition.blocks_cast,
    ← ih (restrictOrderIsoSdiff e (P.blocks.getLast hne)), OrderedSetPartition.blocks_transport]
  exact List.map_congr_left fun C hC ↦ mapBlock_restrictOrderIsoSdiff e
    ((involutionStretched b r A B (P.dropLast hne)).blocks_subset hC)

/-- `involutionStretched b r A B` commutes with functorial transport along any order isomorphism
`e : s ≃o t`. -/
theorem transport_orderIso_involutionStretched (b r : ℕ) (A B : Set ℕ) {s t : Finset ℕ}
    (e : s ≃o t) (P : OrderedSetPartition s) :
    OrderedSetPartition.transport e.toEquiv (involutionStretched b r A B P) =
      involutionStretched b r A B (OrderedSetPartition.transport e.toEquiv P) := by
  by_cases hbr : ¬ (1 ≤ b ∧ 2 ≤ r)
  · rw [involutionStretched_of_not_valid b r A B hbr, involutionStretched_of_not_valid b r A B hbr]
  · obtain ⟨hb, hr⟩ := not_not.mp hbr
    induction P using involutionStretched_induct b r A B hr generalizing t with
    | nil s P hne =>
      rw [involutionStretched_of_blocks_eq_nil b r A B hne,
        involutionStretched_of_blocks_eq_nil b r A B (by simp [hne])]
    | single s P hne hlen hcard =>
      have hneT : (OrderedSetPartition.transport e.toEquiv P).blocks ≠ [] := by simp [hne]
      rw [involutionStretched_of_length_eq_one_card_eq A B hb hr hne hlen hcard,
        involutionStretched_of_length_eq_one_card_eq A B hb hr hneT (by simp [hlen])
          ((card_getLast_transport e.toEquiv P hne hneT).trans hcard)]
    | caseA2 s P h₂ hcard heven hLt hmem =>
      have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
      set T := OrderedSetPartition.transport e.toEquiv P
      have h₂T : 2 ≤ T.blocks.length := by simpa [T] using h₂
      have hneT := T.blocks_ne_nil_of_two_le h₂T
      have hQneT := T.dropLast_blocks_ne_nil_of_two_le h₂T
      have hc2 := card_getLast_dropLast_transport e.toEquiv P h₂ h₂T
      rw [involutionStretched_caseA2 A B hb hr h₂ hcard heven hLt hmem,
        involutionStretched_caseA2 A B hb hr h₂T
          ((card_getLast_transport e.toEquiv P hne hneT).trans hcard) (hc2 ▸ heven)
          ((blockLt_getLast_transport_iff e P h₂ h₂T).mpr hLt) (hc2 ▸ hmem)]
      ext1; rw [OrderedSetPartition.blocks_transport, P.blocks_mergeLast h₂,
        T.blocks_mergeLast h₂T, List.map_append, List.map_singleton,
        show T.blocks.dropLast.dropLast =
          P.blocks.dropLast.dropLast.map (OrderedSetPartition.mapBlock e.toEquiv) by simp [T],
        mapBlock_union]
      exact congrArg (P.blocks.dropLast.dropLast.map _ ++ [·])
        (congrArg₂ (· ∪ ·) (getLast_dropLast_map _ hQne hQneT).symm (List.getLast_map hneT).symm)
    | caseA1 s P h₂ hcard heven hnot ih =>
      have hne := P.blocks_ne_nil_of_two_le h₂; set T := OrderedSetPartition.transport e.toEquiv P
      have h₂T : 2 ≤ T.blocks.length := by simpa [T] using h₂
      have hneT := T.blocks_ne_nil_of_two_le h₂T
      have hc2 := card_getLast_dropLast_transport e.toEquiv P h₂ h₂T
      have hnotT : ¬ (BlockLt (T.blocks.dropLast.getLast (T.dropLast_blocks_ne_nil_of_two_le h₂T))
          (T.blocks.getLast hneT) ∧
          (T.blocks.dropLast.getLast (T.dropLast_blocks_ne_nil_of_two_le h₂T)).card + b ∈ A ∪ B) :=
        fun ⟨h1, h2⟩ ↦ hnot ⟨(blockLt_getLast_transport_iff e P h₂ h₂T).mp h1, hc2 ▸ h2⟩
      ext1; rw [OrderedSetPartition.blocks_transport,
        blocks_involutionStretched_caseA1 A B hb hr h₂ hcard heven hnot,
        blocks_involutionStretched_caseA1 A B hb hr h₂T
          ((card_getLast_transport e.toEquiv P hne hneT).trans hcard) (hc2 ▸ heven) hnotT,
        List.map_append, List.map_singleton,
        blocks_involutionStretched_transport_dropLast b r A B e P hne hneT ih,
        show T.blocks.getLast hneT = _ from List.getLast_map hneT]
    | caseB2 s P h₂ hcard hneven hG hmem =>
      have hne := P.blocks_ne_nil_of_two_le h₂; set T := OrderedSetPartition.transport e.toEquiv P
      have h₂T : 2 ≤ T.blocks.length := by simpa [T] using h₂
      have hneT := T.blocks_ne_nil_of_two_le h₂T
      have hc2 := card_getLast_dropLast_transport e.toEquiv P h₂ h₂T
      have hGT : CanRGroup b r T := (canRGroup_transport_iff b r e P).mpr hG
      have hDcard : ((T.blocks.drop (T.blocks.length - r))[0]'(by
          have := hGT.length_le; rw [List.length_drop]; omega)).card =
          ((P.blocks.drop (P.blocks.length - r))[0]'(by
            have := hG.length_le; rw [List.length_drop]; omega)).card := by
        have hhead : (T.blocks.drop (T.blocks.length - r))[0]'(by
            have := hGT.length_le; rw [List.length_drop]; omega) =
            OrderedSetPartition.mapBlock e.toEquiv ((P.blocks.drop (P.blocks.length - r))[0]'(by
              have := hG.length_le; rw [List.length_drop]; omega)) := by
          simp [T, ← List.map_drop]
        rw [hhead, OrderedSetPartition.card_mapBlock_of_subset e.toEquiv
          (P.blocks_subset (List.mem_of_mem_drop (List.getElem_mem _)))]
      rw [involutionStretched_caseB2 A B hb hr h₂ hcard hneven hG hmem,
        involutionStretched_caseB2 A B hb hr h₂T
          ((card_getLast_transport e.toEquiv P hne hneT).trans hcard) (hc2 ▸ hneven) hGT
          (hDcard ▸ hmem)]
      ext1; rw [OrderedSetPartition.blocks_transport, blocks_mergeLastR, blocks_mergeLastR,
        List.map_append, List.map_singleton]
      simp [T, ← List.map_take, ← List.map_drop, mapBlock_foldr_union]
    | caseB3 s P h₂ hcard hneven hG hnmem ih =>
      have hne := P.blocks_ne_nil_of_two_le h₂; set T := OrderedSetPartition.transport e.toEquiv P
      have h₂T : 2 ≤ T.blocks.length := by simpa [T] using h₂
      have hneT := T.blocks_ne_nil_of_two_le h₂T
      have hc2 := card_getLast_dropLast_transport e.toEquiv P h₂ h₂T
      have hGT : CanRGroup b r T := (canRGroup_transport_iff b r e P).mpr hG
      have hDcard : ((T.blocks.drop (T.blocks.length - r))[0]'(by
          have := hGT.length_le; rw [List.length_drop]; omega)).card =
          ((P.blocks.drop (P.blocks.length - r))[0]'(by
            have := hG.length_le; rw [List.length_drop]; omega)).card := by
        have hhead : (T.blocks.drop (T.blocks.length - r))[0]'(by
            have := hGT.length_le; rw [List.length_drop]; omega) =
            OrderedSetPartition.mapBlock e.toEquiv ((P.blocks.drop (P.blocks.length - r))[0]'(by
              have := hG.length_le; rw [List.length_drop]; omega)) := by
          simp [T, ← List.map_drop]
        rw [hhead, OrderedSetPartition.card_mapBlock_of_subset e.toEquiv
          (P.blocks_subset (List.mem_of_mem_drop (List.getElem_mem _)))]
      set U := (P.blocks.drop (P.blocks.length - r)).foldr (· ∪ ·) (∅ : Finset ℕ)
      let eU := restrictOrderIsoSdiff e U
      have hUT : (T.blocks.drop (T.blocks.length - r)).foldr (· ∪ ·) (∅ : Finset ℕ) =
          OrderedSetPartition.mapBlock e.toEquiv U := by
        simp [T, U, ← List.map_drop, mapBlock_foldr_union]
      have hdrT : dropLastR r T =
          (OrderedSetPartition.transport eU.toEquiv (dropLastR r P)).cast (by rw [hUT]) := by
        ext1; rw [blocks_dropLastR, OrderedSetPartition.blocks_cast,
          OrderedSetPartition.blocks_transport eU.toEquiv, blocks_dropLastR,
          OrderedSetPartition.blocks_transport e.toEquiv, List.length_map, ← List.map_take]
        exact (List.map_congr_left fun C hC ↦
          mapBlock_restrictOrderIsoSdiff e
            ((dropLastR r P).blocks_subset (blocks_dropLastR r P ▸ hC))).symm
      ext1; rw [OrderedSetPartition.blocks_transport,
        involutionStretched_caseB3 A B hb hr h₂ hcard hneven hG hnmem,
        involutionStretched_caseB3 A B hb hr h₂T
          ((card_getLast_transport e.toEquiv P hne hneT).trans hcard) (hc2 ▸ hneven) hGT
          (hDcard ▸ hnmem),
        blocks_replacePrefixR, blocks_replacePrefixR, List.map_append, hdrT,
        involutionStretched_cast, OrderedSetPartition.blocks_cast, ← ih eU,
        OrderedSetPartition.blocks_transport]
      congr 1
      · exact (List.map_congr_left fun C hC ↦ mapBlock_restrictOrderIsoSdiff e
          ((involutionStretched b r A B (dropLastR r P)).blocks_subset hC)).symm
      · simp [T, ← List.map_drop]
    | caseB_skip s P h₂ hcard hneven hnG ih =>
      have hne := P.blocks_ne_nil_of_two_le h₂; set T := OrderedSetPartition.transport e.toEquiv P
      have h₂T : 2 ≤ T.blocks.length := by simpa [T] using h₂
      have hneT := T.blocks_ne_nil_of_two_le h₂T
      have hc2 := card_getLast_dropLast_transport e.toEquiv P h₂ h₂T
      ext1; rw [OrderedSetPartition.blocks_transport,
        blocks_involutionStretched_caseB_skip A B hb hr h₂ hcard hneven hnG,
        blocks_involutionStretched_caseB_skip A B hb hr h₂T
          ((card_getLast_transport e.toEquiv P hne hneT).trans hcard) (hc2 ▸ hneven)
          (mt (canRGroup_transport_iff b r e P).mp hnG),
        List.map_append, List.map_singleton,
        blocks_involutionStretched_transport_dropLast b r A B e P hne hneT ih,
        show T.blocks.getLast hneT = _ from List.getLast_map hneT]
    | caseC1 s P hne heven hrb hmem =>
      set T := OrderedSetPartition.transport e.toEquiv P
      have hneT : T.blocks ≠ [] := by simp [T, hne]
      have hcard₁ := card_getLast_transport e.toEquiv P hne hneT
      rw [involutionStretched_caseC1 A B hb hr hne heven hrb hmem,
        involutionStretched_caseC1 A B hb hr hneT (hcard₁ ▸ heven) (hcard₁ ▸ hrb) (hcard₁ ▸ hmem)]
      ext1; rw [OrderedSetPartition.blocks_transport, blocks_splitLastR_eq, blocks_splitLastR_eq,
        List.map_append, show T.blocks.dropLast =
          P.blocks.dropLast.map (OrderedSetPartition.mapBlock e.toEquiv) by simp [T],
        show T.blocks.getLast hneT =
          OrderedSetPartition.mapBlock e.toEquiv (P.blocks.getLast hne) from List.getLast_map hneT,
        splitListChunks_sort_mapBlock_orderIso b (r - 1) e (P.blocks_subset (List.getLast_mem hne))]
    | caseC2 s P hne hodd hcard hmem =>
      set T := OrderedSetPartition.transport e.toEquiv P
      have hneT : T.blocks ≠ [] := by simp [T, hne]
      have hcard₁ := card_getLast_transport e.toEquiv P hne hneT
      rw [involutionStretched_caseC2 A B hb hr hne hodd hcard hmem,
        involutionStretched_caseC2 A B hb hr hneT (hcard₁ ▸ hodd) (hcard₁ ▸ hcard) (hcard₁ ▸ hmem)]
      ext1; rw [OrderedSetPartition.blocks_transport,
        blocks_splitLastBlock_eq_splitListChunks, blocks_splitLastBlock_eq_splitListChunks,
        List.map_append, show T.blocks.dropLast =
          P.blocks.dropLast.map (OrderedSetPartition.mapBlock e.toEquiv) by simp [T],
        show T.blocks.getLast hneT =
          OrderedSetPartition.mapBlock e.toEquiv (P.blocks.getLast hne) from List.getLast_map hneT,
        splitListChunks_sort_mapBlock_orderIso b 1 e (P.blocks_subset (List.getLast_mem hne))]
    | caseD s P hne hncard hnC1 hnC2 ih =>
      set T := OrderedSetPartition.transport e.toEquiv P
      have hneT : T.blocks ≠ [] := by simp [T, hne]
      have hcard₁ := card_getLast_transport e.toEquiv P hne hneT
      ext1; rw [OrderedSetPartition.blocks_transport,
        blocks_involutionStretched_caseD A B hb hr hne hncard hnC1 hnC2,
        blocks_involutionStretched_caseD A B hb hr hneT (hcard₁ ▸ hncard) (hcard₁ ▸ hnC1)
          (hcard₁ ▸ hnC2),
        List.map_append, List.map_singleton,
        blocks_involutionStretched_transport_dropLast b r A B e P hne hneT ih,
        show T.blocks.getLast hneT = _ from List.getLast_map hneT]

/-- At `b = 1, r = 2`, `involutionStretched 1 2 A B` agrees with `involutionR2 A B` on every valid
ordered set partition under `IsOddEnded A B`. -/
theorem involutionStretched_one_two_eq_involutionR2 {A B : Set ℕ}
    (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet) (hOE : IsOddEnded A B)
    {s : Finset ℕ} {P : OrderedSetPartition s} (hP : P ∈ validPartitions s A B) :
    involutionStretched 1 2 A B P = involutionR2 A B P := by
  induction P using involutionStretched_induct 1 2 A B (le_refl 2) with
  | nil s P hne => rw [involutionStretched_of_blocks_eq_nil _ _ _ _ hne,
      involutionR2_of_blocks_eq_nil _ _ hne]
  | single s P hne hlen hcard =>
    rw [involutionStretched_of_length_eq_one_card_eq A B (le_refl 1) (le_refl 2) hne hlen hcard,
      involutionR2_of_length_eq_one_card_eq_one A B hne hlen hcard]
  | caseA2 s P h₂ hcard heven hLt hmem =>
    rw [involutionStretched_caseA2 A B (le_refl 1) (le_refl 2) h₂ hcard heven hLt hmem,
      involutionR2_caseA A B h₂ hcard hLt hmem]
  | caseA1 s P h₂ hcard heven hnot ih =>
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    have hev : Even (P.blocks.dropLast.getLast hQne).card :=
      (mem_evenPosSet_iff.mp (stretchedEvenSet_one_two ▸ heven)).1
    have hmem : (P.blocks.dropLast.getLast hQne).card + 1 ∈ A ∪ B :=
      (hOE _ (mem_validPartitions_iff.mp hP _ (List.dropLast_subset _ (List.getLast_mem hQne)))
        hev).2
    have h1 := involutionStretched_caseA1 A B (le_refl 1) (le_refl 2) h₂ hcard heven hnot
    have h2 := involutionR2_caseB A B h₂ hcard fun hLt ↦ hnot ⟨hLt, hmem⟩
    dsimp only at h1 h2; rw [h1, h2, ih (dropLast_mem_validPartitions hP hne)]
  | caseB2 s P h₂ hcard hneven hG hmem =>
    have hdt := drop_take_two_blocks P h₂; dsimp only at hdt
    obtain ⟨_, _, _, hch⟩ := (canRGroup_iff (by omega)).mp hG
    have hLt := (List.isChain_cons_cons.mp (hdt.2 ▸ hch)).1
    have hhead : (P.blocks.drop (P.blocks.length - 2))[0]'(by rw [List.length_drop]; omega) =
        P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂) := by simp [hdt.2]
    rw [involutionStretched_caseB2 A B (le_refl 1) (le_refl 2) h₂ hcard hneven hG hmem,
      mergeLastR_two_eq_mergeLast,
      involutionR2_caseA A B h₂ hcard hLt (by simpa [hhead] using hmem)]
  | caseB3 s P h₂ hcard hneven hG hnmem ih =>
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    have hQne₁ := blocks_dropLast_ne_nil h₂
    have hdt := drop_take_two_blocks P h₂; dsimp only at hdt
    obtain ⟨_, _, _, hch⟩ := (canRGroup_iff (by omega)).mp hG
    have hLt := (List.isChain_cons_cons.mp (hdt.2 ▸ hch)).1
    have hhead : (P.blocks.drop (P.blocks.length - 2))[0]'(by rw [List.length_drop]; omega) =
        P.blocks.dropLast.getLast hQne := by simp [hdt.2]
    have hsEq : (s \ P.blocks.getLast hne) \ (P.dropLast hne).blocks.getLast hQne₁ =
        s \ (P.blocks.drop (P.blocks.length - 2)).foldr (· ∪ ·) (∅ : Finset ℕ) := by
      rw [hdt.2]; ext x; simp; tauto
    have hdreq : dropLastR 2 P = ((P.dropLast hne).dropLast hQne₁).cast hsEq := by
      ext1; rw [blocks_dropLastR, OrderedSetPartition.blocks_cast,
        OrderedSetPartition.blocks_dropLast, OrderedSetPartition.blocks_dropLast, hdt.1]
    have hblocks_R : (involutionStretched 1 2 A B (dropLastR 2 P)).blocks =
        (involutionR2 A B ((P.dropLast hne).dropLast hQne₁)).blocks := by
      rw [ih (dropLastR_mem_validPartitions hP), hdreq, involutionR2_cast,
        OrderedSetPartition.blocks_cast]
    ext1
    rw [involutionStretched_caseB3 A B (le_refl 1) (le_refl 2) h₂ hcard hneven hG hnmem,
      blocks_replacePrefixR, hblocks_R, hdt.2,
      blocks_involutionR2_caseC A B h₂ hcard hLt (by simpa [hhead] using hnmem)]
  | caseB_skip s P h₂ hcard hneven hnG ih =>
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    have hdt := drop_take_two_blocks P h₂; dsimp only at hdt
    have hL₂_ab := mem_validPartitions_iff.mp hP _ (List.dropLast_subset _ (List.getLast_mem hQne))
    have hL₂_odd : (P.blocks.dropLast.getLast hQne).card ∈ stretchedOddSet 1 2 := by
      rw [stretchedOddSet_one_two]
      exact hL₂_ab.elim (fun h ↦ hA h) fun h ↦ absurd (stretchedEvenSet_one_two.symm ▸ hB h) hneven
    have hnLt : ¬ BlockLt (P.blocks.dropLast.getLast hQne) (P.blocks.getLast hne) := fun hLt ↦
      hnG ((canRGroup_iff (by omega)).mpr ⟨h₂, by
        dsimp only
        have hhead : (P.blocks.drop (P.blocks.length - 2))[0]'(by rw [List.length_drop]; omega) =
            P.blocks.dropLast.getLast hQne := by simp [hdt.2]
        refine ⟨?_, hhead ▸ hL₂_odd, hdt.2 ▸ List.isChain_cons_cons.mpr ⟨hLt, .singleton _⟩⟩
        rw [hdt.2]; simp [hcard]⟩)
    have h1 := involutionStretched_caseB_skip A B (le_refl 1) (le_refl 2) h₂ hcard hneven hnG
    have h2 := involutionR2_caseB A B h₂ hcard hnLt
    dsimp only at h1 h2; rw [h1, h2, ih (dropLast_mem_validPartitions hP hne)]
  | caseC1 s P hne heven hrb hmem =>
    have hcard₂ : 2 ≤ (P.blocks.getLast hne).card := by simpa using hrb
    rw [involutionStretched_caseC1 A B (le_refl 1) (le_refl 2) hne heven hrb hmem,
      splitLastR_one_two_eq_splitLast P hne hcard₂,
      involutionR2_caseD A B hne hcard₂ (by simpa using hmem)]
  | caseC2 s P hne hodd hcard hmem =>
    rw [involutionStretched_caseC2 A B (le_refl 1) (le_refl 2) hne hodd hcard hmem,
      splitLastBlock_one_eq_splitLast P (le_refl 1) hne hcard,
      involutionR2_caseD A B hne hcard hmem]
  | caseD s P hne hncard hnC1 hnC2 ih =>
    have hcard₂ : 2 ≤ (P.blocks.getLast hne).card := by
      have := P.card_pos_of_mem_blocks (List.getLast_mem hne); omega
    have hL₁_ab := mem_validPartitions_iff.mp hP _ (List.getLast_mem hne)
    have hnmem : (P.blocks.getLast hne).card - 1 ∉ A ∪ B := fun hmem ↦ by
      rcases hL₁_ab with hLA | hLB
      · exact hnC2 ⟨stretchedOddSet_one_two.symm ▸ hA hLA, hcard₂, hmem⟩
      · exact hnC1 ⟨stretchedEvenSet_one_two.symm ▸ hB hLB, by simpa using hcard₂,
          by simpa using hmem⟩
    have h1 := involutionStretched_caseD A B (le_refl 1) (le_refl 2) hne hncard hnC1 hnC2
    have h2 := involutionR2_caseE A B hne hcard₂ hnmem
    dsimp only at h1 h2; rw [h1, h2, ih (dropLast_mem_validPartitions hP hne)]

end StretchedEquivariance

/-! ### Concrete Examples (Section 4.1 Example 4.1 and Section 4.2 Example 4.2) -/

section ConcreteExamples

/-- Concrete transition witness for `(b, r) = (3, 2)`, `A = {3, 9}`, `B = {6, 12}` on `[12]`:
`123789/456(10)(11)(12)` and `123789/456/(10)(11)(12)` form a 2-cycle under
`involutionStretched 3 2 A B`. -/
theorem involutionStretched_example_b3 :
    let A : Set ℕ := {3, 9}; let B : Set ℕ := {6, 12}
    let P_blowup : OrderedSetPartition (Finset.Icc 1 12) :=
      ⟨[{1, 2, 3, 7, 8, 9}, {4, 5, 6, 10, 11, 12}], by decide, by decide, by decide⟩
    let P_split : OrderedSetPartition (Finset.Icc 1 12) :=
      ⟨[{1, 2, 3, 7, 8, 9}, {4, 5, 6}, {10, 11, 12}], by decide, by decide, by decide⟩
    involutionStretched 3 2 A B P_blowup = P_split ∧
      involutionStretched 3 2 A B P_split = P_blowup := by
  intro A B P_blowup P_split
  have hev6 : ∀ {n : ℕ}, n = 6 → n ∈ stretchedEvenSet 3 2 := by
    rintro _ rfl; exact ⟨1, le_rfl, rfl⟩
  have hnEv3 : ∀ {n : ℕ}, n = 3 → n ∉ stretchedEvenSet 3 2 := by
    rintro _ rfl ⟨j, hj, hEq⟩; omega
  have hmem3 : ∀ {n : ℕ}, n = 3 → n ∈ A ∪ B := by rintro _ rfl; exact Or.inl (Or.inl rfl)
  have hmem6 : ∀ {n : ℕ}, n = 6 → n ∈ A ∪ B := by rintro _ rfl; exact Or.inr (Or.inl rfl)
  refine ⟨?_, ?_⟩
  · have hsort : ({4, 5, 6, 10, 11, 12} : Finset ℕ).sort (· ≤ ·) = [4, 5, 6, 10, 11, 12] := by
      have h := (List.toFinset_sort (· ≤ ·) (by decide : [4, 5, 6, 10, 11, 12].Nodup)).mpr
        (by decide : [4, 5, 6, 10, 11, 12].Pairwise (· ≤ ·))
      simpa using h
    rw [involutionStretched_caseC1 A B (by decide) (by decide) (by decide) (hev6 (by decide))
      (by decide) (hmem3 (by decide)), splitLastR_two_eq_splitLastBlock]
    ext1; rw [blocks_splitLastBlock]; simp only [P_blowup, P_split, splitFinsetInit_def,
      splitFinsetTop_def, List.dropLast_cons_cons, List.dropLast_singleton,
      List.getLast_cons_cons, List.getLast_singleton, hsort]
    decide
  · have hG : CanRGroup 3 2 P_split := (canRGroup_iff (by omega)).mpr
      ⟨by decide, by decide, ⟨0, by decide⟩, by decide⟩
    have h6 : ((P_split.blocks.drop (P_split.blocks.length - 2))[0]'(by
        have := hG.length_le; rw [List.length_drop]; omega)).card + (2 - 1) * 3 = 6 := by
      simp [P_split]
    rw [involutionStretched_caseB2 A B (by decide) (by decide) (by decide) (by decide)
      (hnEv3 (by decide)) hG (hmem6 h6), mergeLastR_two_eq_mergeLast]
    ext1; rw [OrderedSetPartition.blocks_mergeLast]; dsimp only [P_blowup, P_split]
    simp only [List.dropLast_cons_cons, List.dropLast_singleton, List.getLast_cons_cons,
      List.getLast_singleton]
    decide

/-- Concrete transition witness for `(b, r) = (1, 6)`, `A = {1, 7, 13}`, `B = {12}` on `[12]`:
`A ∪ B = {1, 7, 12, 13}` is `(1, 6)`-stretched odd-ended with bottom endpoints `{1, 7}` and top
endpoints `{1, 13}`, and `involutionStretched 1 6 A B` pairs `[1..12]` with
`1234567/8/9/10/11/12` via a `5`-split / `5`-merge move. -/
theorem involutionStretched_example_r6 :
    let A : Set ℕ := {1, 7, 13}; let B : Set ℕ := {12}
    let P_whole : OrderedSetPartition (Finset.Icc 1 12) :=
      ⟨[Finset.Icc 1 12], by decide, by decide, by decide⟩
    let P_split5 : OrderedSetPartition (Finset.Icc 1 12) :=
      ⟨[{1, 2, 3, 4, 5, 6, 7}, {8}, {9}, {10}, {11}, {12}], by decide, by decide, by decide⟩
    IsStretchedOddEnded 1 6 A B ∧
      {x : ℕ | IsStretchedBottom 1 6 A B x} = {1, 7} ∧
      {x : ℕ | IsStretchedTop 1 6 A B x} = {1, 13} ∧
      involutionStretched 1 6 A B P_whole = P_split5 ∧
      involutionStretched 1 6 A B P_split5 = P_whole := by
  intro A B P_whole P_split5
  have hA : A ⊆ stretchedOddSet 1 6 := by
    rintro x (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have hB : B ⊆ stretchedEvenSet 1 6 := by rintro x rfl; exact ⟨2, by omega, rfl⟩
  have hOE : IsStretchedOddEnded 1 6 A B :=
    (isStretchedOddEnded_iff_even_pred_succ (le_refl 1) (by omega) hA hB).mpr fun x hx ↦ by
      rcases hx with rfl; exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  refine ⟨hOE, ?_, ?_, ?_, ?_⟩
  · ext x; simp only [Set.mem_ofPred_eq, isStretchedBottom_iff_union, A, B, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨(rfl | rfl | rfl) | rfl, h⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rcases h with ⟨_, h1 | h2⟩ | ⟨hE, _⟩
        · omega
        · exact absurd (Or.inr rfl) h2
        · exact absurd hE (Set.disjoint_left.mp
            (disjoint_stretchedOddSet_stretchedEvenSet (le_refl 1) (by omega)) ⟨2, rfl⟩)
      · rcases h with ⟨hO, _⟩ | ⟨_, h2⟩
        · exact absurd ⟨2, by omega, rfl⟩ (Set.disjoint_left.mp
            (disjoint_stretchedOddSet_stretchedEvenSet (le_refl 1) (by omega)) hO)
        · exact absurd (Or.inl (Or.inr (Or.inl rfl))) h2
    · rintro (rfl | rfl)
      · exact ⟨Or.inl (Or.inl rfl), Or.inl ⟨⟨0, rfl⟩, Or.inl rfl⟩⟩
      · exact ⟨Or.inl (Or.inr (Or.inl rfl)), Or.inl ⟨⟨1, rfl⟩, Or.inr (by omega)⟩⟩
  · ext x; simp only [Set.mem_ofPred_eq, isStretchedTop_iff_union, A, B, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨(rfl | rfl | rfl) | rfl, h⟩
      · exact Or.inl rfl
      · rcases h with ⟨_, h2⟩ | ⟨hE, _⟩
        · exact absurd (Or.inr rfl) h2
        · exact absurd hE (Set.disjoint_left.mp
            (disjoint_stretchedOddSet_stretchedEvenSet (le_refl 1) (by omega)) ⟨1, rfl⟩)
      · exact Or.inr rfl
      · rcases h with ⟨hO, _⟩ | ⟨_, h2⟩
        · exact absurd ⟨2, by omega, rfl⟩ (Set.disjoint_left.mp
            (disjoint_stretchedOddSet_stretchedEvenSet (le_refl 1) (by omega)) hO)
        · exact absurd (Or.inl (Or.inr (Or.inr rfl))) h2
    · rintro (rfl | rfl)
      · exact ⟨Or.inl (Or.inl rfl), Or.inl ⟨⟨0, rfl⟩, by omega⟩⟩
      · exact ⟨Or.inl (Or.inr (Or.inr rfl)), Or.inl ⟨⟨2, rfl⟩, by omega⟩⟩
  · have hev12 : ∀ {n : ℕ}, n = 12 → n ∈ stretchedEvenSet 1 6 := by
      rintro _ rfl; exact ⟨2, by omega, rfl⟩
    have hmem7 : ∀ {n : ℕ}, n = 7 → n ∈ A ∪ B := by rintro _ rfl; exact Or.inl (Or.inr (Or.inl rfl))
    have hsort : (Finset.Icc 1 12).sort (· ≤ ·) = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by
      have h := (List.toFinset_sort (· ≤ ·)
        (by decide : [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].Nodup)).mpr
        (by decide : [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].Pairwise (· ≤ ·))
      have hsub : ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List ℕ).toFinset =
          Finset.Icc 1 12 := by decide
      rwa [hsub] at h
    rw [involutionStretched_caseC1 A B (by decide) (by decide) (by decide) (hev12 (by decide))
      (by decide) (hmem7 (by decide))]
    ext1; rw [blocks_splitLastR_eq]
    simp only [P_whole, P_split5, List.dropLast_singleton, List.getLast_singleton, hsort,
      splitListChunks_succ, splitListChunks_zero]
    decide
  · have hnEv1 : ∀ {n : ℕ}, n = 1 → n ∉ stretchedEvenSet 1 6 := by
      rintro _ rfl ⟨j, hj, hEq⟩; omega
    have hmem12 : ∀ {n : ℕ}, n = 12 → n ∈ A ∪ B := by rintro _ rfl; exact Or.inr rfl
    have hG : CanRGroup 1 6 P_split5 := (canRGroup_iff (by omega)).mpr
      ⟨by decide, by decide, ⟨1, by decide⟩, by decide⟩
    have h12 : ((P_split5.blocks.drop (P_split5.blocks.length - 6))[0]'(by
        have := hG.length_le; rw [List.length_drop]; omega)).card + (6 - 1) * 1 = 12 := by
      simp [P_split5]
    have hIcc : ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) ∪ ({8} ∪ ({9} ∪ ({10} ∪ ({11} ∪ {12})))) =
        Finset.Icc 1 12 := by decide
    rw [involutionStretched_caseB2 A B (by decide) (by decide) (by decide) (by decide)
      (hnEv1 (by decide)) hG (hmem12 h12)]
    ext1; rw [blocks_mergeLastR]; simp only [P_whole, P_split5, List.length_cons, List.length_nil]
    simpa [List.foldr] using hIcc

end ConcreteExamples


end Papers.arxiv_2303_14057
