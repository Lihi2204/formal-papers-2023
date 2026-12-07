module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Engbers, David Galvin, and Cliff Smyth (Clifford Smyth),
"Reciprocals of thinned exponential series", arXiv:2303.14057v2 (4-arxiv-submission-2.tex,
2023-03-24), https://arxiv.org/abs/2303.14057v2. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_14057.Defs

/-!
# Inductive Sign-Reversing Involution for `r = 2`

Formalization of the inductive sign-reversing involution `i_n` on ordered set partitions with
restricted block sizes for the non-stretched (`b = 1`, `r = 2`) setting, following Engbers,
Galvin, and Smyth, *"Reciprocals of thinned exponential series"*
([arXiv:2303.14057v2](https://arxiv.org/abs/2303.14057v2), `4-arxiv-submission-2.tex`).

## Main declarations
- **Block order**: `BlockLt` (`∀ x ∈ C, ∀ y ∈ D, x < y`), `instDecidableBlockLt`, `blockLt_iff`,
  `not_blockLt_symm`, `blockLt_iff_max'_lt_min'`, `blockLt_singleton_iff_max'_lt`,
  `blockLt_erase_max'_singleton`, `blockLt_mapBlock_orderIso`, and
  `sortedUnderlying_append_of_blockLt`.
- **Involution `involutionR2`**: Cases A–E recursion on `s.card`, equational API
  `involutionR2_of_blocks_eq_nil`, `involutionR2_of_length_eq_one_card_eq_one`,
  `involutionR2_cast`, `involutionR2_caseA`..`involutionR2_caseE`,
  `blocks_involutionR2_caseB/C/E`, and `involutionR2_induct`.
- **Core properties**: `sortedUnderlying_involutionR2`,
  `orderedSetPartitionUnderlyingPerm_involutionR2`, `involutionR2_mem_validPartitions`,
  `involutionR2_involutive`, `negBlockCount_involutionR2_eq_add_one_or_sub_one`,
  `even_negBlockCount_involutionR2_iff`, `transport_orderIso_involutionR2`.
- **Concrete witnesses**: `involutionR2_example_Icc6` and `involutionR2_example_Icc9`.

## Source correspondence (`4-arxiv-submission-2.tex`)
- Sec. 2 (, ll. 233–266): merge/split/skip intuition and `[9]` examples
  (Example 2.1).
- Sec. 3.1 (, ll. 273–398): inductive definition of `i_n` (Cases A–E),
  word invariance, involutivity, sign-reversal, order-isomorphism transport (Footnote 1), Remark
  3.2 (`involutionR2_example_Icc9`), and Example 3.4 (`involutionR2_example_Icc6`).
-/

public section

namespace Papers.arxiv_2303_14057

open Combinatorics

/-! ### Block Order Predicate and Sorted Underlying Word -/

section BlockOrder

/-- Elementwise strict order between finite sets of naturals: `∀ x ∈ C, ∀ y ∈ D, x < y`. -/
def BlockLt (C D : Finset ℕ) : Prop := ∀ x ∈ C, ∀ y ∈ D, x < y
/-- Definitional unfolding of `BlockLt`. -/
theorem blockLt_def (C D : Finset ℕ) : BlockLt C D = ∀ x ∈ C, ∀ y ∈ D, x < y := by rfl
@[simp, grind =] theorem blockLt_iff {C D : Finset ℕ} :
    BlockLt C D ↔ ∀ x ∈ C, ∀ y ∈ D, x < y := by rfl
/-- Decidability of `BlockLt C D` via bounded quantification on `Finset ℕ`. -/
instance instDecidableBlockLt (C D : Finset ℕ) : Decidable (BlockLt C D) :=
  decidable_of_iff (∀ x ∈ C, ∀ y ∈ D, x < y) blockLt_iff.symm
/-- `BlockLt C {k}` holds iff every element of `C` is strictly less than `k`. -/
theorem blockLt_singleton_right {C : Finset ℕ} {k : ℕ} : BlockLt C {k} ↔ ∀ x ∈ C, x < k := by simp
/-- `BlockLt {k} D` holds iff `k` is strictly less than every element of `D`. -/
theorem blockLt_singleton_left {D : Finset ℕ} {k : ℕ} : BlockLt {k} D ↔ ∀ y ∈ D, k < y := by simp
/-- `BlockLt` is asymmetric on nonempty sets. -/
theorem not_blockLt_symm {C D : Finset ℕ} (hC : C.Nonempty) (hD : D.Nonempty)
    (h : BlockLt C D) : ¬ BlockLt D C := by
  obtain ⟨x, hx⟩ := hC; obtain ⟨y, hy⟩ := hD
  exact fun hDC ↦ Nat.lt_asymm (h x hx y hy) (hDC y hy x hx)
/-- On nonempty sets, `BlockLt C D` holds iff `C.max' hC < D.min' hD`. -/
theorem blockLt_iff_max'_lt_min' {C D : Finset ℕ} (hC : C.Nonempty) (hD : D.Nonempty) :
    BlockLt C D ↔ C.max' hC < D.min' hD := by
  rw [blockLt_iff]
  refine ⟨fun h ↦ h _ (Finset.max'_mem C hC) _ (Finset.min'_mem D hD), fun hlt x hx y hy ↦ ?_⟩
  exact lt_of_le_of_lt (Finset.le_max' C x hx) (lt_of_lt_of_le hlt (Finset.min'_le D y hy))
/-- For a nonempty set `C`, `BlockLt C {k}` holds iff `C.max' hC < k`. -/
theorem blockLt_singleton_iff_max'_lt {C : Finset ℕ} (hC : C.Nonempty) {k : ℕ} :
    BlockLt C {k} ↔ C.max' hC < k := by
  rw [blockLt_iff_max'_lt_min' hC (Finset.singleton_nonempty k), Finset.min'_singleton]
/-- Erasing `L.max' hL` from a nonempty `L` leaves a set strictly below `{L.max' hL}`. -/
theorem blockLt_erase_max'_singleton {L : Finset ℕ} (hL : L.Nonempty) :
    BlockLt (L.erase (L.max' hL)) {L.max' hL} := by
  rw [blockLt_singleton_right]; intro x hx; rw [Finset.mem_erase] at hx
  exact lt_of_le_of_ne (Finset.le_max' L x hx.2) hx.1
/-- An order isomorphism `e : s ≃o t` preserves `BlockLt` on subsets of `s`. -/
theorem blockLt_mapBlock_orderIso {s t : Finset ℕ} (e : s ≃o t) {C D : Finset ℕ}
    (hC : C ⊆ s) (hD : D ⊆ s) :
    BlockLt (OrderedSetPartition.mapBlock e.toEquiv C)
      (OrderedSetPartition.mapBlock e.toEquiv D) ↔ BlockLt C D := by
  simp only [blockLt_iff, OrderedSetPartition.mem_mapBlock_iff]
  refine ⟨fun h x hx y hy ↦ ?_, fun h u ⟨hu, hx⟩ v ⟨hv, hy⟩ ↦ ?_⟩
  · have hlt := h (e ⟨x, hC hx⟩).1 ⟨(e ⟨x, hC hx⟩).2, by simpa using hx⟩
      (e ⟨y, hD hy⟩).1 ⟨(e ⟨y, hD hy⟩).2, by simpa using hy⟩
    exact Subtype.mk_lt_mk.mp (e.lt_iff_lt.mp (Subtype.mk_lt_mk.mpr hlt))
  · simpa using e.symm.lt_iff_lt.mp (Subtype.mk_lt_mk.mpr (h _ hx _ hy) :
      e.symm ⟨u, hu⟩ < e.symm ⟨v, hv⟩)
private lemma sort_ne_nil_of_nonempty {L : Finset ℕ} (hL : L.Nonempty) :
    L.sort (· ≤ ·) ≠ [] := by
  rw [← List.length_pos_iff, Finset.length_sort]; exact Finset.card_pos.mpr hL
private lemma getLast_sort_eq_max' {L : Finset ℕ} (hL : L.Nonempty)
    (hne : L.sort (· ≤ ·) ≠ [] := sort_ne_nil_of_nonempty hL) :
    (L.sort (· ≤ ·)).getLast hne = L.max' hL := by
  refine le_antisymm (Finset.le_max' L _ ((Finset.mem_sort (· ≤ ·)).mp (List.getLast_mem hne))) ?_
  have hmem : L.max' hL ∈ L.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr (Finset.max'_mem L hL)
  have hsplit := List.dropLast_append_getLast hne; have hpw := Finset.pairwise_sort L (· ≤ ·)
  rw [← hsplit, List.pairwise_append] at hpw
  rw [← hsplit, List.mem_append, List.mem_singleton] at hmem
  exact hmem.elim (fun hdl ↦ hpw.2.2 _ hdl _ (List.mem_singleton_self _)) Eq.le
/-- When `Q.blocks` is nonempty, `Q.sortedUnderlying` is nonempty. -/
theorem sortedUnderlying_ne_nil_of_blocks_ne_nil {s : Finset ℕ} {Q : OrderedSetPartition s}
    (hQne : Q.blocks ≠ []) : Q.sortedUnderlying ≠ [] := by
  rw [← List.length_pos_iff, Q.length_sortedUnderlying, Finset.card_pos]
  exact (Q.nonempty_mem _ (List.getLast_mem hQne)).mono (Q.blocks_subset (List.getLast_mem hQne))
/-- The last entry of `Q.sortedUnderlying` is `(Q.blocks.getLast hQne).max' _`. -/
theorem getLast_sortedUnderlying {s : Finset ℕ} (Q : OrderedSetPartition s) (hQne : Q.blocks ≠ [])
    (hsort : Q.sortedUnderlying ≠ [] := sortedUnderlying_ne_nil_of_blocks_ne_nil hQne) :
    Q.sortedUnderlying.getLast hsort =
      (Q.blocks.getLast hQne).max' (Q.nonempty_mem _ (List.getLast_mem hQne)) := by
  have hL₂ : (Q.blocks.getLast hQne).Nonempty := Q.nonempty_mem _ (List.getLast_mem hQne)
  have hsort_eq : Q.sortedUnderlying =
      (Q.blocks.dropLast.flatMap fun B ↦ B.sort (· ≤ ·)) ++
        (Q.blocks.getLast hQne).sort (· ≤ ·) := by
    rw [OrderedSetPartition.sortedUnderlying_def]
    conv_lhs => rw [← List.dropLast_append_getLast hQne]
    simp [List.flatMap_append]
  have hL₂_ne := sort_ne_nil_of_nonempty hL₂
  have hget : ((Q.blocks.dropLast.flatMap fun B ↦ B.sort (· ≤ ·)) ++
      (Q.blocks.getLast hQne).sort (· ≤ ·)).getLast (hsort_eq ▸ hsort) =
      ((Q.blocks.getLast hQne).sort (· ≤ ·)).getLast hL₂_ne :=
    List.getLast_append_of_ne_nil _ hL₂_ne
  simpa [hsort_eq, getLast_sort_eq_max' hL₂ hL₂_ne] using hget
/-- Appending `{k}` to `Q` appends `k` to `Q.sortedUnderlying` and characterizes `BlockLt`. -/
theorem sortedUnderlying_append_of_blockLt {s : Finset ℕ} (Q : OrderedSetPartition s)
    (hQne : Q.blocks ≠ []) {k : ℕ} (hk : k ∉ s) :
    let L₂ := Q.blocks.getLast hQne
    let hL₂ := Q.nonempty_mem L₂ (List.getLast_mem hQne)
    (Q.snoc (Finset.singleton_nonempty k)
      (Finset.disjoint_singleton_right.mpr hk)).sortedUnderlying = Q.sortedUnderlying ++ [k] ∧
      (BlockLt L₂ {k} ↔ L₂.max' hL₂ < k) ∧
      (BlockLt L₂ {k} ↔
        Q.sortedUnderlying.getLast (sortedUnderlying_ne_nil_of_blocks_ne_nil hQne) < k) := by
  intro L₂ hL₂; refine ⟨by simp, blockLt_singleton_iff_max'_lt hL₂, ?_⟩
  rw [getLast_sortedUnderlying Q hQne]; exact blockLt_singleton_iff_max'_lt hL₂

end BlockOrder

/-! ### Definition and Equational API for `involutionR2` -/

section InvolutionDef

private lemma card_sdiff_lt_of_subset {s L : Finset ℕ} (hsub : L ⊆ s) (hne : L.Nonempty) :
    (s \ L).card < s.card := by
  rw [Finset.card_sdiff_of_subset hsub]
  exact Nat.sub_lt (Finset.card_pos.mpr (hne.mono hsub)) (Finset.card_pos.mpr hne)

/-- Inductive sign-reversing involution `i_n` for `r = 2` on ordered set partitions of `s`. -/
noncomputable def involutionR2 (A B : Set ℕ) :
    ∀ {s : Finset ℕ}, OrderedSetPartition s → OrderedSetPartition s
  | s, P => by
    classical
    exact if hne : P.blocks = [] then P
    else
      let L₁ := P.blocks.getLast hne
      have hL₁_ne : L₁.Nonempty := P.nonempty_mem L₁ (List.getLast_mem hne)
      if hL₁_card : L₁.card = 1 then
        if hlen : P.blocks.length = 1 then P
        else
          have h₂ : 2 ≤ P.blocks.length := by have := List.length_pos_iff.mpr hne; omega
          let Q := P.dropLast hne
          have hQne : Q.blocks ≠ [] := P.dropLast_blocks_ne_nil_of_two_le h₂
          let L₂ := Q.blocks.getLast hQne
          if hLt : BlockLt L₂ L₁ then
            if hmem : L₂.card + 1 ∈ A ∪ B then P.mergeLast h₂
            else
              let R := Q.dropLast hQne
              have hL₂_ne : L₂.Nonempty := Q.nonempty_mem L₂ (List.getLast_mem hQne)
              have hunion₁ : ((s \ L₁) \ L₂) ∪ L₂ = s \ L₁ :=
                Finset.sdiff_union_of_subset (Q.blocks_subset (List.getLast_mem hQne))
              have hdisj₁ : Disjoint (((s \ L₁) \ L₂) ∪ L₂) L₁ := by
                rw [hunion₁]; exact Finset.sdiff_disjoint
              have hunion₂ : (((s \ L₁) \ L₂) ∪ L₂) ∪ L₁ = s := by
                rw [hunion₁]
                exact Finset.sdiff_union_of_subset (P.blocks_subset (List.getLast_mem hne))
              (((involutionR2 A B R).snoc hL₂_ne Finset.sdiff_disjoint).snoc
                hL₁_ne hdisj₁).cast hunion₂
          else
            ((involutionR2 A B Q).snoc hL₁_ne Finset.sdiff_disjoint).cast
              (Finset.sdiff_union_of_subset (P.blocks_subset (List.getLast_mem hne)))
      else
        have hcard : 2 ≤ L₁.card := by have := Finset.card_pos.mpr hL₁_ne; omega
        if hmem : L₁.card - 1 ∈ A ∪ B then P.splitLast hne hcard
        else
          ((involutionR2 A B (P.dropLast hne)).snoc hL₁_ne Finset.sdiff_disjoint).cast
            (Finset.sdiff_union_of_subset (P.blocks_subset (List.getLast_mem hne)))
termination_by s => s.card
decreasing_by
  · exact (card_sdiff_lt_of_subset (Q.blocks_subset (List.getLast_mem hQne))
      (Q.nonempty_mem L₂ (List.getLast_mem hQne))).trans
      (card_sdiff_lt_of_subset (P.blocks_subset (List.getLast_mem hne)) hL₁_ne)
  · exact card_sdiff_lt_of_subset (P.blocks_subset (List.getLast_mem hne)) hL₁_ne
  · exact card_sdiff_lt_of_subset (P.blocks_subset (List.getLast_mem hne)) hL₁_ne

/-- Casting the ambient set commutes with `involutionR2`. -/
@[simp, grind =] theorem involutionR2_cast (A B : Set ℕ) {s t : Finset ℕ} (h : s = t)
    (P : OrderedSetPartition s) :
    involutionR2 A B (P.cast h) = (involutionR2 A B P).cast h := by subst h; rfl
/-- Base case: `involutionR2` fixes the empty partition. -/
theorem involutionR2_of_blocks_eq_nil (A B : Set ℕ) {s : Finset ℕ}
    {P : OrderedSetPartition s} (hne : P.blocks = []) :
    involutionR2 A B P = P := by rw [involutionR2, dite_eq_left hne]
/-- Base case: `involutionR2` fixes a single-block partition of cardinality `1`. -/
theorem involutionR2_of_length_eq_one_card_eq_one (A B : Set ℕ) {s : Finset ℕ}
    {P : OrderedSetPartition s} (hne : P.blocks ≠ []) (hlen : P.blocks.length = 1)
    (hcard : (P.blocks.getLast hne).card = 1) : involutionR2 A B P = P := by
  rw [involutionR2, dite_eq_right hne, dite_eq_left hcard, dite_eq_left hlen]
/-- For `2 ≤ P.blocks.length`, `(P.dropLast _).blocks` is nonempty. -/
theorem blocks_dropLast_ne_nil {s : Finset ℕ} {P : OrderedSetPartition s}
    (h₂ : 2 ≤ P.blocks.length) :
    (P.dropLast (P.blocks_ne_nil_of_two_le h₂)).blocks ≠ [] := by
  rw [OrderedSetPartition.blocks_dropLast]; exact P.dropLast_blocks_ne_nil_of_two_le h₂
private lemma involutionR2_of_two_le_card_eq_one (A B : Set ℕ) {s : Finset ℕ}
    {P : OrderedSetPartition s} (h₂ : 2 ≤ P.blocks.length)
    (hcard : (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = 1) :
    let hne := P.blocks_ne_nil_of_two_le h₂
    let Q := P.dropLast hne
    let hQne := blocks_dropLast_ne_nil h₂
    let L₁ := P.blocks.getLast hne
    let L₂ := Q.blocks.getLast hQne
    have hL₁_ne : L₁.Nonempty := P.nonempty_mem L₁ (List.getLast_mem hne)
    involutionR2 A B P = by
      classical
      exact if BlockLt L₂ L₁ then
        if L₂.card + 1 ∈ A ∪ B then P.mergeLast h₂
        else
          have hL₂_ne : L₂.Nonempty := Q.nonempty_mem L₂ (List.getLast_mem hQne)
          have hunion₁ : ((s \ L₁) \ L₂) ∪ L₂ = s \ L₁ :=
            Finset.sdiff_union_of_subset (Q.blocks_subset (List.getLast_mem hQne))
          have hdisj₁ : Disjoint (((s \ L₁) \ L₂) ∪ L₂) L₁ := by
            rw [hunion₁]; exact Finset.sdiff_disjoint
          have hunion₂ : (((s \ L₁) \ L₂) ∪ L₂) ∪ L₁ = s := by
            rw [hunion₁, Finset.sdiff_union_of_subset (P.blocks_subset (List.getLast_mem hne))]
          (((involutionR2 A B (Q.dropLast hQne)).snoc hL₂_ne Finset.sdiff_disjoint).snoc
            hL₁_ne hdisj₁).cast hunion₂
      else
        ((involutionR2 A B Q).snoc hL₁_ne Finset.sdiff_disjoint).cast
          (Finset.sdiff_union_of_subset (P.blocks_subset (List.getLast_mem hne))) := by
  classical
  intro hne Q hQne L₁ L₂ hL₁_ne; have hlen : P.blocks.length ≠ 1 := by omega
  rw [involutionR2, dite_eq_right hne, dite_eq_left hcard, dite_eq_right hlen]
  by_cases hLt : BlockLt L₂ L₁
  · rw [dite_eq_left hLt, ite_eq_left hLt]
    by_cases hmem : L₂.card + 1 ∈ A ∪ B
    · rw [dite_eq_left hmem, ite_eq_left hmem]
    · rw [dite_eq_right hmem, ite_eq_right hmem]
  · rw [dite_eq_right hLt, ite_eq_right hLt]
/-- Case A (merge): when `L₁.card = 1`, `BlockLt L₂ L₁`, and `L₂.card + 1 ∈ A ∪ B`. -/
theorem involutionR2_caseA (A B : Set ℕ) {s : Finset ℕ} {P : OrderedSetPartition s}
    (h₂ : 2 ≤ P.blocks.length)
    (hcard : (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = 1)
    (hLt : BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)))
    (hmem :
      (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card + 1 ∈ A ∪ B) :
    involutionR2 A B P = P.mergeLast h₂ := by
  classical
  have hL₂ : (P.dropLast (P.blocks_ne_nil_of_two_le h₂)).blocks.getLast
      (blocks_dropLast_ne_nil h₂) =
      P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂) := by simp
  have hLt' : BlockLt ((P.dropLast (P.blocks_ne_nil_of_two_le h₂)).blocks.getLast
      (blocks_dropLast_ne_nil h₂)) (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)) := by
    rwa [hL₂]
  have hmem' : ((P.dropLast (P.blocks_ne_nil_of_two_le h₂)).blocks.getLast
      (blocks_dropLast_ne_nil h₂)).card + 1 ∈ A ∪ B := by rwa [hL₂]
  rw [involutionR2_of_two_le_card_eq_one A B h₂ hcard, ite_eq_left hLt', ite_eq_left hmem']
/-- Case B (block skip): when `L₁.card = 1` and `¬ BlockLt L₂ L₁`. -/
theorem involutionR2_caseB (A B : Set ℕ) {s : Finset ℕ} {P : OrderedSetPartition s}
    (h₂ : 2 ≤ P.blocks.length)
    (hcard : (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = 1)
    (hnLt : ¬ BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂))) :
    let hne := P.blocks_ne_nil_of_two_le h₂
    let L₁ := P.blocks.getLast hne
    involutionR2 A B P =
      ((involutionR2 A B (P.dropLast hne)).snoc
        (P.nonempty_mem L₁ (List.getLast_mem hne)) Finset.sdiff_disjoint).cast
        (Finset.sdiff_union_of_subset (P.blocks_subset (List.getLast_mem hne))) := by
  classical
  intro hne L₁
  have hnLt' : ¬ BlockLt ((P.dropLast hne).blocks.getLast (blocks_dropLast_ne_nil h₂)) L₁ := by
    rwa [show (P.dropLast hne).blocks.getLast (blocks_dropLast_ne_nil h₂) =
      P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂) by simp]
  rw [involutionR2_of_two_le_card_eq_one A B h₂ hcard, ite_eq_right hnLt']
/-- Case C (freeze skip): when `L₁.card = 1`, `BlockLt L₂ L₁`, and `L₂.card + 1 ∉ A ∪ B`. -/
theorem involutionR2_caseC (A B : Set ℕ) {s : Finset ℕ} {P : OrderedSetPartition s}
    (h₂ : 2 ≤ P.blocks.length)
    (hcard : (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = 1)
    (hLt : BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)))
    (hnmem :
      (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card + 1 ∉ A ∪ B) :
    let hne := P.blocks_ne_nil_of_two_le h₂
    let Q := P.dropLast hne
    let hQne := blocks_dropLast_ne_nil h₂
    let L₁ := P.blocks.getLast hne
    let L₂ := Q.blocks.getLast hQne
    have hunion₁ : ((s \ L₁) \ L₂) ∪ L₂ = s \ L₁ :=
      Finset.sdiff_union_of_subset (Q.blocks_subset (List.getLast_mem hQne))
    have hdisj₁ : Disjoint (((s \ L₁) \ L₂) ∪ L₂) L₁ := by
      rw [hunion₁]; exact Finset.sdiff_disjoint
    have hunion₂ : (((s \ L₁) \ L₂) ∪ L₂) ∪ L₁ = s := by
      rw [hunion₁, Finset.sdiff_union_of_subset (P.blocks_subset (List.getLast_mem hne))]
    involutionR2 A B P =
      (((involutionR2 A B (Q.dropLast hQne)).snoc
        (Q.nonempty_mem L₂ (List.getLast_mem hQne)) Finset.sdiff_disjoint).snoc
        (P.nonempty_mem L₁ (List.getLast_mem hne)) hdisj₁).cast hunion₂ := by
  classical
  intro hne Q hQne L₁ L₂ hunion₁ hdisj₁ hunion₂
  have hL₂ : L₂ = P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂) := by
    simp [L₂, Q]
  have hLt' : BlockLt L₂ L₁ := by rwa [hL₂]
  have hnmem' : L₂.card + 1 ∉ A ∪ B := by rwa [hL₂]
  rw [involutionR2_of_two_le_card_eq_one A B h₂ hcard, ite_eq_left hLt', ite_eq_right hnmem']
/-- Case D (split): when `2 ≤ L₁.card` and `L₁.card - 1 ∈ A ∪ B`. -/
theorem involutionR2_caseD (A B : Set ℕ) {s : Finset ℕ} {P : OrderedSetPartition s}
    (hne : P.blocks ≠ []) (hcard : 2 ≤ (P.blocks.getLast hne).card)
    (hmem : (P.blocks.getLast hne).card - 1 ∈ A ∪ B) :
    involutionR2 A B P = P.splitLast hne hcard := by
  have hncard : (P.blocks.getLast hne).card ≠ 1 := by omega
  rw [involutionR2, dite_eq_right hne, dite_eq_right hncard, dite_eq_left hmem]
/-- Case E (large-block skip): when `2 ≤ L₁.card` and `L₁.card - 1 ∉ A ∪ B`. -/
theorem involutionR2_caseE (A B : Set ℕ) {s : Finset ℕ} {P : OrderedSetPartition s}
    (hne : P.blocks ≠ []) (hcard : 2 ≤ (P.blocks.getLast hne).card)
    (hnmem : (P.blocks.getLast hne).card - 1 ∉ A ∪ B) :
    let L₁ := P.blocks.getLast hne
    involutionR2 A B P =
      ((involutionR2 A B (P.dropLast hne)).snoc
        (P.nonempty_mem L₁ (List.getLast_mem hne)) Finset.sdiff_disjoint).cast
        (Finset.sdiff_union_of_subset (P.blocks_subset (List.getLast_mem hne))) := by
  intro L₁; have hncard : (P.blocks.getLast hne).card ≠ 1 := by omega
  rw [involutionR2, dite_eq_right hne, dite_eq_right hncard, dite_eq_right hnmem]
/-- Block-list formula for Case B of `involutionR2`. -/
theorem blocks_involutionR2_caseB (A B : Set ℕ) {s : Finset ℕ} {P : OrderedSetPartition s}
    (h₂ : 2 ≤ P.blocks.length)
    (hcard : (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = 1)
    (hnLt : ¬ BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂))) :
    (involutionR2 A B P).blocks =
      (involutionR2 A B (P.dropLast (P.blocks_ne_nil_of_two_le h₂))).blocks ++
        [P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)] := by
  have h := involutionR2_caseB A B h₂ hcard hnLt; dsimp only at h; simp [h]
/-- Block-list formula for Case C of `involutionR2`. -/
theorem blocks_involutionR2_caseC (A B : Set ℕ) {s : Finset ℕ} {P : OrderedSetPartition s}
    (h₂ : 2 ≤ P.blocks.length)
    (hcard : (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = 1)
    (hLt : BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)))
    (hnmem :
      (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card + 1 ∉ A ∪ B) :
    (involutionR2 A B P).blocks =
      (involutionR2 A B ((P.dropLast (P.blocks_ne_nil_of_two_le h₂)).dropLast
        (blocks_dropLast_ne_nil h₂))).blocks ++
        [P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂),
         P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)] := by
  have h := involutionR2_caseC A B h₂ hcard hLt hnmem; dsimp only at h
  rw [h, OrderedSetPartition.blocks_cast, OrderedSetPartition.blocks_snoc,
    OrderedSetPartition.blocks_snoc]; simp
/-- Block-list formula for Case E of `involutionR2`. -/
theorem blocks_involutionR2_caseE (A B : Set ℕ) {s : Finset ℕ} {P : OrderedSetPartition s}
    (hne : P.blocks ≠ []) (hcard : 2 ≤ (P.blocks.getLast hne).card)
    (hnmem : (P.blocks.getLast hne).card - 1 ∉ A ∪ B) :
    (involutionR2 A B P).blocks =
      (involutionR2 A B (P.dropLast hne)).blocks ++ [P.blocks.getLast hne] := by
  have h := involutionR2_caseE A B hne hcard hnmem; dsimp only at h; simp [h]
/-- Induction principle aligned with the base cases and Cases A–E of `involutionR2`. -/
theorem involutionR2_induct (A B : Set ℕ)
    {motive : ∀ (s : Finset ℕ), OrderedSetPartition s → Prop}
    (nil : ∀ s (P : OrderedSetPartition s), P.blocks = [] → motive s P)
    (single : ∀ s (P : OrderedSetPartition s) (hne : P.blocks ≠ []),
      P.blocks.length = 1 → (P.blocks.getLast hne).card = 1 → motive s P)
    (caseA : ∀ s (P : OrderedSetPartition s) (h₂ : 2 ≤ P.blocks.length),
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = 1 →
      BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
        (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)) →
      (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card + 1 ∈ A ∪ B →
      motive s P)
    (caseB : ∀ s (P : OrderedSetPartition s) (h₂ : 2 ≤ P.blocks.length),
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = 1 →
      ¬ BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
        (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)) →
      motive _ (P.dropLast (P.blocks_ne_nil_of_two_le h₂)) → motive s P)
    (caseC : ∀ s (P : OrderedSetPartition s) (h₂ : 2 ≤ P.blocks.length),
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = 1 →
      BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
        (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)) →
      (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card + 1 ∉ A ∪ B →
      motive _ ((P.dropLast (P.blocks_ne_nil_of_two_le h₂)).dropLast
        (blocks_dropLast_ne_nil h₂)) → motive s P)
    (caseD : ∀ s (P : OrderedSetPartition s) (hne : P.blocks ≠ []),
      2 ≤ (P.blocks.getLast hne).card → (P.blocks.getLast hne).card - 1 ∈ A ∪ B → motive s P)
    (caseE : ∀ s (P : OrderedSetPartition s) (hne : P.blocks ≠ []),
      2 ≤ (P.blocks.getLast hne).card → (P.blocks.getLast hne).card - 1 ∉ A ∪ B →
      motive _ (P.dropLast hne) → motive s P)
    {s : Finset ℕ} (P : OrderedSetPartition s) : motive s P := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hne : P.blocks = []
    · exact nil s P hne
    · have hL₁_ne := P.nonempty_mem _ (List.getLast_mem hne)
      have hlt₁ : (s \ P.blocks.getLast hne).card < n :=
        hn ▸ card_sdiff_lt_of_subset (P.blocks_subset (List.getLast_mem hne)) hL₁_ne
      by_cases hcard : (P.blocks.getLast hne).card = 1
      · by_cases hlen : P.blocks.length = 1
        · exact single s P hne hlen hcard
        · have h₂ : 2 ≤ P.blocks.length := by have := List.length_pos_iff.mpr hne; omega
          have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
          have hQne' := blocks_dropLast_ne_nil h₂
          by_cases hLt : BlockLt (P.blocks.dropLast.getLast hQne)
              (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂))
          · by_cases hmem : (P.blocks.dropLast.getLast hQne).card + 1 ∈ A ∪ B
            · exact caseA s P h₂ hcard hLt hmem
            · have hlt₂ := (card_sdiff_lt_of_subset
                ((P.dropLast hne).blocks_subset (List.getLast_mem hQne'))
                ((P.dropLast hne).nonempty_mem _ (List.getLast_mem hQne'))).trans hlt₁
              exact caseC s P h₂ hcard hLt hmem (ih _ hlt₂ _ rfl)
          · exact caseB s P h₂ hcard hLt (ih _ hlt₁ _ rfl)
      · have hcard₂ : 2 ≤ (P.blocks.getLast hne).card := by
          have := Finset.card_pos.mpr hL₁_ne; omega
        by_cases hmem : (P.blocks.getLast hne).card - 1 ∈ A ∪ B
        · exact caseD s P hne hcard₂ hmem
        · exact caseE s P hne hcard₂ hmem (ih _ hlt₁ _ rfl)

end InvolutionDef

/-! ### Core Properties: Word Invariance, Closure, Involutivity, Sign-Reversal, and Transport -/

section InvolutionProperties

private lemma sortedUnderlying_dropLast_append {s : Finset ℕ}
    (P : OrderedSetPartition s) (hne : P.blocks ≠ []) :
    (P.dropLast hne).sortedUnderlying ++ (P.blocks.getLast hne).sort (· ≤ ·) =
      P.sortedUnderlying := by
  have h := congrArg OrderedSetPartition.sortedUnderlying (P.snoc_dropLast hne)
  rwa [OrderedSetPartition.sortedUnderlying_cast, OrderedSetPartition.sortedUnderlying_snoc] at h
private lemma disjoint_of_blockLt {C D : Finset ℕ} (h : BlockLt C D) : Disjoint C D :=
  Finset.disjoint_left.mpr fun x hxC hxD ↦ (h x hxC x hxD).false
private lemma blockLt_congr {C₁ C₂ D₁ D₂ : Finset ℕ} (hC : C₁ = C₂) (hD : D₁ = D₂) :
    BlockLt C₁ D₁ ↔ BlockLt C₂ D₂ := by subst hC hD; rfl
private lemma dropLast_mem_validPartitions {s : Finset ℕ} {A B : Set ℕ}
    {P : OrderedSetPartition s} (hP : P ∈ validPartitions s A B) (hne : P.blocks ≠ []) :
    P.dropLast hne ∈ validPartitions (s \ P.blocks.getLast hne) A B := by
  rw [mem_validPartitions_iff] at hP ⊢; exact fun C hC ↦ hP C (List.dropLast_subset _ hC)
private lemma snoc_mem_validPartitions {s C : Finset ℕ} {A B : Set ℕ}
    {Q : OrderedSetPartition s} (hQ : Q ∈ validPartitions s A B)
    (hC : C.Nonempty) (hdisj : Disjoint s C) (hcard : C.card ∈ A ∪ B) :
    Q.snoc hC hdisj ∈ validPartitions (s ∪ C) A B := by
  rw [mem_validPartitions_iff] at hQ ⊢
  exact fun D hD ↦ (List.mem_append.mp hD).elim (hQ D) fun h ↦ List.mem_singleton.mp h ▸ hcard

/-- `involutionR2` preserves the sorted underlying word of every ordered set partition. -/
@[simp, grind =] theorem sortedUnderlying_involutionR2 (A B : Set ℕ) {s : Finset ℕ}
    (P : OrderedSetPartition s) :
    (involutionR2 A B P).sortedUnderlying = P.sortedUnderlying := by
  induction P using involutionR2_induct A B with
  | nil s P hne => rw [involutionR2_of_blocks_eq_nil A B hne]
  | single s P hne hlen hcard => rw [involutionR2_of_length_eq_one_card_eq_one A B hne hlen hcard]
  | caseA s P h₂ hcard hLt hmem =>
    rw [involutionR2_caseA A B h₂ hcard hLt hmem]; obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard
    have hLt' : BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)) {m} :=
      hm ▸ hLt
    exact P.sortedUnderlying_mergeLast h₂ hm ((blockLt_singleton_iff_max'_lt _).mp hLt')
  | caseB s P h₂ hcard hnLt ih =>
    have h := involutionR2_caseB A B h₂ hcard hnLt; dsimp only at h
    rw [h, OrderedSetPartition.sortedUnderlying_cast, OrderedSetPartition.sortedUnderlying_snoc,
      ih, sortedUnderlying_dropLast_append P (P.blocks_ne_nil_of_two_le h₂)]
  | caseC s P h₂ hcard hLt hnmem ih =>
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := blocks_dropLast_ne_nil h₂
    have h := involutionR2_caseC A B h₂ hcard hLt hnmem; dsimp only at h
    rw [h, OrderedSetPartition.sortedUnderlying_cast, OrderedSetPartition.sortedUnderlying_snoc,
      OrderedSetPartition.sortedUnderlying_snoc, ih,
      sortedUnderlying_dropLast_append (P.dropLast hne) hQne,
      sortedUnderlying_dropLast_append P hne]
  | caseD s P hne hcard₂ hmem =>
    rw [involutionR2_caseD A B hne hcard₂ hmem, P.sortedUnderlying_splitLast hne hcard₂]
  | caseE s P hne hcard₂ hnmem ih =>
    have h := involutionR2_caseE A B hne hcard₂ hnmem; dsimp only at h
    rw [h, OrderedSetPartition.sortedUnderlying_cast, OrderedSetPartition.sortedUnderlying_snoc,
      ih, sortedUnderlying_dropLast_append P hne]

/-- `involutionR2` preserves the underlying permutation on `Finset.Icc 1 n`. -/
@[simp, grind =] theorem orderedSetPartitionUnderlyingPerm_involutionR2 (A B : Set ℕ) {n : ℕ}
    (P : OrderedSetPartition (Finset.Icc 1 n)) :
    orderedSetPartitionUnderlyingPerm (involutionR2 A B P) =
      orderedSetPartitionUnderlyingPerm P :=
  orderedSetPartitionUnderlyingPerm_congr (sortedUnderlying_involutionR2 A B P)

/-- When `1 ∈ A ∪ B`, `involutionR2 A B` maps `validPartitions s A B` into itself. -/
theorem involutionR2_mem_validPartitions {A B : Set ℕ} (h1 : 1 ∈ A ∪ B)
    {s : Finset ℕ} {P : OrderedSetPartition s} (hP : P ∈ validPartitions s A B) :
    involutionR2 A B P ∈ validPartitions s A B := by
  induction P using involutionR2_induct A B with
  | nil s P hne => rwa [involutionR2_of_blocks_eq_nil A B hne]
  | single s P hne hlen hcard =>
    rwa [involutionR2_of_length_eq_one_card_eq_one A B hne hlen hcard]
  | caseA s P h₂ hcard hLt hmem =>
    rw [involutionR2_caseA A B h₂ hcard hLt hmem, mem_validPartitions_iff]; intro C hC
    rw [P.blocks_mergeLast h₂, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC | rfl
    · exact mem_validPartitions_iff.mp hP C (List.dropLast_subset _ (List.dropLast_subset _ hC))
    · rw [Finset.card_union_of_disjoint (disjoint_of_blockLt hLt), hcard]; exact hmem
  | caseB s P h₂ hcard hnLt ih =>
    have hne := P.blocks_ne_nil_of_two_le h₂
    have h := involutionR2_caseB A B h₂ hcard hnLt; dsimp only at h
    rw [h, cast_mem_validPartitions_iff]
    exact snoc_mem_validPartitions (ih (dropLast_mem_validPartitions hP hne)) _ _
      (mem_validPartitions_iff.mp hP _ (List.getLast_mem hne))
  | caseC s P h₂ hcard hLt hnmem ih =>
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := blocks_dropLast_ne_nil h₂
    have hQ := dropLast_mem_validPartitions hP hne
    have h := involutionR2_caseC A B h₂ hcard hLt hnmem; dsimp only at h
    rw [h, cast_mem_validPartitions_iff]
    exact snoc_mem_validPartitions (snoc_mem_validPartitions
      (ih (dropLast_mem_validPartitions hQ hQne)) _ _
      (mem_validPartitions_iff.mp hQ _ (List.getLast_mem hQne))) _ _
      (mem_validPartitions_iff.mp hP _ (List.getLast_mem hne))
  | caseD s P hne hcard₂ hmem =>
    rw [involutionR2_caseD A B hne hcard₂ hmem, mem_validPartitions_iff]; intro C hC
    rw [P.blocks_splitLast hne hcard₂, List.mem_append, List.mem_cons, List.mem_singleton] at hC
    rcases hC with hC | rfl | rfl
    · exact mem_validPartitions_iff.mp hP C (List.dropLast_subset _ hC)
    · rw [Finset.card_erase_of_mem (Finset.max'_mem _ _)]; exact hmem
    · simpa using h1
  | caseE s P hne hcard₂ hnmem ih =>
    have h := involutionR2_caseE A B hne hcard₂ hnmem; dsimp only at h
    rw [h, cast_mem_validPartitions_iff]
    exact snoc_mem_validPartitions (ih (dropLast_mem_validPartitions hP hne)) _ _
      (mem_validPartitions_iff.mp hP _ (List.getLast_mem hne))

private lemma blockLt_getLast_iff_of_sortedUnderlying_eq {s : Finset ℕ}
    {Q₁ Q₂ : OrderedSetPartition s} (h₁ : Q₁.blocks ≠ []) (h₂ : Q₂.blocks ≠ [])
    (hsort : Q₁.sortedUnderlying = Q₂.sortedUnderlying) {L : Finset ℕ} (hcard : L.card = 1) :
    BlockLt (Q₁.blocks.getLast h₁) L ↔ BlockLt (Q₂.blocks.getLast h₂) L := by
  obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hcard
  rw [blockLt_singleton_iff_max'_lt (Q₁.nonempty_mem _ (List.getLast_mem h₁)),
    blockLt_singleton_iff_max'_lt (Q₂.nonempty_mem _ (List.getLast_mem h₂)),
    ← getLast_sortedUnderlying Q₁ h₁, ← getLast_sortedUnderlying Q₂ h₂]; simp [hsort]
private lemma dropLast_append_pair {α : Type*} (l : List α) (a b : α) :
    (l ++ [a, b]).dropLast = l ++ [a] := by
  rw [show l ++ [a, b] = (l ++ [a]) ++ [b] by simp, List.dropLast_concat]

/-- `involutionR2 A B` is an involution on `validPartitions s A B`. -/
theorem involutionR2_involutive {A B : Set ℕ} {s : Finset ℕ} {P : OrderedSetPartition s}
    (hP : P ∈ validPartitions s A B) :
    involutionR2 A B (involutionR2 A B P) = P := by
  induction P using involutionR2_induct A B with
  | nil s P hne =>
    rw [involutionR2_of_blocks_eq_nil A B hne, involutionR2_of_blocks_eq_nil A B hne]
  | single s P hne hlen hcard =>
    rw [involutionR2_of_length_eq_one_card_eq_one A B hne hlen hcard,
      involutionR2_of_length_eq_one_card_eq_one A B hne hlen hcard]
  | caseA s P h₂ hcard hLt hmem =>
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    rw [involutionR2_caseA A B h₂ hcard hLt hmem]; have hne' := P.blocks_mergeLast_ne_nil h₂
    have hcard_u : (P.blocks.dropLast.getLast hQne ∪ P.blocks.getLast hne).card =
        (P.blocks.dropLast.getLast hQne).card + 1 := by
      rw [Finset.card_union_of_disjoint (disjoint_of_blockLt hLt), hcard]
    have hL₂_pos := P.card_pos_of_mem_blocks (List.dropLast_subset _ (List.getLast_mem hQne))
    have hcard' : 2 ≤ ((P.mergeLast h₂).blocks.getLast hne').card := by
      rw [P.getLast_blocks_mergeLast h₂ hne', hcard_u]; omega
    have hmem' : ((P.mergeLast h₂).blocks.getLast hne').card - 1 ∈ A ∪ B := by
      rw [P.getLast_blocks_mergeLast h₂ hne', hcard_u, Nat.add_sub_cancel]
      exact mem_validPartitions_iff.mp hP _ (List.dropLast_subset _ (List.getLast_mem hQne))
    rw [involutionR2_caseD A B hne' hcard' hmem']; obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard
    exact P.splitLast_mergeLast h₂ hm ((blockLt_singleton_iff_max'_lt _).mp (hm ▸ hLt))
  | caseB s P h₂ hcard hnLt ih =>
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    set Q := P.dropLast hne; set Q' := involutionR2 A B Q; set P' := involutionR2 A B P
    have hp' : P'.blocks = Q'.blocks ++ [P.blocks.getLast hne] :=
      blocks_involutionR2_caseB A B h₂ hcard hnLt
    have hQ'ne : Q'.blocks ≠ [] := by
      rw [ne_eq, OrderedSetPartition.blocks_eq_nil_iff]
      rwa [← OrderedSetPartition.blocks_eq_nil_iff Q]
    have h₂' : 2 ≤ P'.blocks.length := by have := List.length_pos_iff.mpr hQ'ne; simp [hp']; omega
    have hne' := P'.blocks_ne_nil_of_two_le h₂'
    have hQne' := P'.dropLast_blocks_ne_nil_of_two_le h₂'
    have hlast₁ : P'.blocks.getLast hne' = P.blocks.getLast hne := by simp [hp']
    have hlast₂ : P'.blocks.dropLast.getLast hQne' = Q'.blocks.getLast hQ'ne := by simp [hp']
    have hnLt' : ¬ BlockLt (P'.blocks.dropLast.getLast hQne') (P'.blocks.getLast hne') := by
      rw [blockLt_congr hlast₂ hlast₁, blockLt_getLast_iff_of_sortedUnderlying_eq hQ'ne hQne
        (sortedUnderlying_involutionR2 A B Q) hcard]; exact hnLt
    have hdl : P'.dropLast hne' = Q'.cast (by rw [hlast₁]) := by ext1; simp [hp']
    ext1; rw [blocks_involutionR2_caseB A B h₂' (hlast₁ ▸ hcard) hnLt', hdl, involutionR2_cast,
      OrderedSetPartition.blocks_cast, ih (dropLast_mem_validPartitions hP hne), hlast₁]
    exact List.dropLast_append_getLast hne
  | caseC s P h₂ hcard hLt hnmem ih =>
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    have hQne₁ := blocks_dropLast_ne_nil h₂; have hQ := dropLast_mem_validPartitions hP hne
    set R := (P.dropLast hne).dropLast hQne₁; set R' := involutionR2 A B R
    set P' := involutionR2 A B P
    have hp' : P'.blocks = R'.blocks ++ [P.blocks.dropLast.getLast hQne, P.blocks.getLast hne] :=
      blocks_involutionR2_caseC A B h₂ hcard hLt hnmem
    have h₂' : 2 ≤ P'.blocks.length := by simp [hp']
    have hne' := P'.blocks_ne_nil_of_two_le h₂'
    have hQne' := P'.dropLast_blocks_ne_nil_of_two_le h₂'
    have hQne₁' := blocks_dropLast_ne_nil h₂'
    have hlast₁ : P'.blocks.getLast hne' = P.blocks.getLast hne := by simp [hp']
    have hdl₁ : P'.blocks.dropLast = R'.blocks ++ [P.blocks.dropLast.getLast hQne] := by
      rw [hp', dropLast_append_pair]
    have hlast₂ : P'.blocks.dropLast.getLast hQne' = P.blocks.dropLast.getLast hQne := by
      simp [hdl₁]
    have hdl₂ : (P'.dropLast hne').dropLast hQne₁' = R'.cast (by
        rw [show (P'.dropLast hne').blocks.getLast hQne₁' =
            P'.blocks.dropLast.getLast hQne' by simp,
          show (P.dropLast hne).blocks.getLast hQne₁ = P.blocks.dropLast.getLast hQne by simp,
          hlast₁, hlast₂]) := by
      ext1; rw [OrderedSetPartition.blocks_dropLast, OrderedSetPartition.blocks_cast,
        OrderedSetPartition.blocks_dropLast, hdl₁, List.dropLast_concat]
    have hR : R.blocks = P.blocks.dropLast.dropLast := by
      rw [OrderedSetPartition.blocks_dropLast, OrderedSetPartition.blocks_dropLast]
    ext1; rw [blocks_involutionR2_caseC A B h₂' (hlast₁ ▸ hcard)
      ((blockLt_congr hlast₂ hlast₁).mpr hLt) (hlast₂ ▸ hnmem), hdl₂, involutionR2_cast,
      OrderedSetPartition.blocks_cast, ih (dropLast_mem_validPartitions hQ hQne₁), hlast₂, hlast₁,
      hR, show P.blocks.dropLast.dropLast ++
          [P.blocks.dropLast.getLast hQne, P.blocks.getLast hne] =
        (P.blocks.dropLast.dropLast ++ [P.blocks.dropLast.getLast hQne]) ++ [P.blocks.getLast hne]
        by simp,
      List.dropLast_append_getLast hQne, List.dropLast_append_getLast hne]
  | caseD s P hne hcard₂ hmem =>
    have hL₁_ne := P.nonempty_mem _ (List.getLast_mem hne)
    rw [involutionR2_caseD A B hne hcard₂ hmem]; set P' := P.splitLast hne hcard₂
    have h₂' := P.two_le_length_blocks_splitLast hne hcard₂
    have hne' := P'.blocks_ne_nil_of_two_le h₂'
    have hQne' := P'.dropLast_blocks_ne_nil_of_two_le h₂'
    set m := (P.blocks.getLast hne).max' hL₁_ne; have hsp := P.blocks_splitLast hne hcard₂
    have hlast₁ : P'.blocks.getLast hne' = {m} := by simp [P', hsp, m]
    have hdl₁ : P'.blocks.dropLast = P.blocks.dropLast ++ [(P.blocks.getLast hne).erase m] := by
      rw [hsp, dropLast_append_pair]
    have hlast₂ : P'.blocks.dropLast.getLast hQne' = (P.blocks.getLast hne).erase m := by
      simp [hdl₁]
    have hmem' : (P'.blocks.dropLast.getLast hQne').card + 1 ∈ A ∪ B := by
      rw [hlast₂, Finset.card_erase_of_mem (Finset.max'_mem _ hL₁_ne),
        Nat.sub_add_cancel (by omega : 1 ≤ (P.blocks.getLast hne).card)]
      exact mem_validPartitions_iff.mp hP _ (List.getLast_mem hne)
    have hcard₁ : (P'.blocks.getLast hne').card = 1 := by rw [hlast₁, Finset.card_singleton]
    rw [involutionR2_caseA A B h₂' hcard₁
      ((blockLt_congr hlast₂ hlast₁).mpr (blockLt_erase_max'_singleton hL₁_ne)) hmem']
    exact P.mergeLast_splitLast hne hcard₂ h₂'
  | caseE s P hne hcard₂ hnmem ih =>
    set Q' := involutionR2 A B (P.dropLast hne); set P' := involutionR2 A B P
    have hp' : P'.blocks = Q'.blocks ++ [P.blocks.getLast hne] :=
      blocks_involutionR2_caseE A B hne hcard₂ hnmem
    have hne' : P'.blocks ≠ [] := by simp [hp']
    have hlast₁ : P'.blocks.getLast hne' = P.blocks.getLast hne := by simp [hp']
    have hdl : P'.dropLast hne' = Q'.cast (by rw [hlast₁]) := by ext1; simp [hp']
    ext1; rw [blocks_involutionR2_caseE A B hne' (hlast₁ ▸ hcard₂) (hlast₁ ▸ hnmem), hdl,
      involutionR2_cast, OrderedSetPartition.blocks_cast,
      ih (dropLast_mem_validPartitions hP hne), hlast₁]
    exact List.dropLast_append_getLast hne

private lemma one_notMem_of_subset_evenPosSet {B : Set ℕ} (hB : B ⊆ evenPosSet) : 1 ∉ B :=
  fun h ↦ Nat.not_even_one (mem_evenPosSet_iff.mp (hB h)).1
private lemma mem_right_iff_even_of_mem_union {A B : Set ℕ}
    (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet) {k : ℕ} (hk : k ∈ A ∪ B) : k ∈ B ↔ Even k :=
  ⟨fun hkB ↦ (mem_evenPosSet_iff.mp (hB hkB)).1,
    fun hev ↦ hk.resolve_left fun hkA ↦ Nat.not_even_iff_odd.mpr (hA hkA) hev⟩

/-- When `involutionR2 A B P ≠ P` on a valid partition, `negBlockCount B` changes by `±1`. -/
theorem negBlockCount_involutionR2_eq_add_one_or_sub_one {A B : Set ℕ}
    (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet) {s : Finset ℕ} {P : OrderedSetPartition s}
    (hP : P ∈ validPartitions s A B) (hmove : involutionR2 A B P ≠ P) :
    negBlockCount B (involutionR2 A B P) = negBlockCount B P + 1 ∨
      negBlockCount B P = negBlockCount B (involutionR2 A B P) + 1 := by
  have h1notB := one_notMem_of_subset_evenPosSet hB
  induction P using involutionR2_induct A B with
  | nil s P hne => exact absurd (involutionR2_of_blocks_eq_nil A B hne) hmove
  | single s P hne hlen hcard =>
    exact absurd (involutionR2_of_length_eq_one_card_eq_one A B hne hlen hcard) hmove
  | caseA s P h₂ hcard hLt hmem =>
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    have hQne₁ := blocks_dropLast_ne_nil h₂
    rw [involutionR2_caseA A B h₂ hcard hLt hmem, negBlockCount_mergeLast]
    have hL₂_ab :=
      mem_validPartitions_iff.mp hP _ (List.dropLast_subset _ (List.getLast_mem hQne))
    have hadd₁ := negBlockCount_dropLast_add B P hne
    have hadd₂ := negBlockCount_dropLast_add B (P.dropLast hne) hQne₁
    rw [show ((P.dropLast hne).blocks.getLast hQne₁).card =
      (P.blocks.dropLast.getLast hQne).card by simp] at hadd₂
    rw [hcard, ite_eq_right h1notB] at hadd₁ ⊢
    rcases Nat.even_or_odd (P.blocks.dropLast.getLast hQne).card with hev | hodd
    · have h₂B := (mem_right_iff_even_of_mem_union hA hB hL₂_ab).mpr hev
      have h₂1B : (P.blocks.dropLast.getLast hQne).card + 1 ∉ B := by
        rw [mem_right_iff_even_of_mem_union hA hB hmem, Nat.not_even_iff_odd]
        exact hev.add_odd odd_one
      rw [ite_eq_left h₂B] at hadd₂ ⊢; rw [ite_eq_right h₂1B]; omega
    · have h₂B : (P.blocks.dropLast.getLast hQne).card ∉ B := by
        rw [mem_right_iff_even_of_mem_union hA hB hL₂_ab]; exact Nat.not_even_iff_odd.mpr hodd
      have h₂1B := (mem_right_iff_even_of_mem_union hA hB hmem).mpr (hodd.add_odd odd_one)
      rw [ite_eq_right h₂B, ite_eq_left h₂1B]; omega
  | caseB s P h₂ hcard hnLt ih =>
    have hne := P.blocks_ne_nil_of_two_le h₂
    have hQmove : involutionR2 A B (P.dropLast hne) ≠ P.dropLast hne := fun hEqQ ↦ hmove <| by
      ext1; rw [blocks_involutionR2_caseB A B h₂ hcard hnLt, hEqQ]
      exact List.dropLast_append_getLast hne
    have h := involutionR2_caseB A B h₂ hcard hnLt; dsimp only at h
    have hadd₁ := negBlockCount_dropLast_add B P hne
    rw [h, negBlockCount_cast, negBlockCount_snoc]
    rcases ih (dropLast_mem_validPartitions hP hne) hQmove with hih | hih <;> omega
  | caseC s P h₂ hcard hLt hnmem ih =>
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    have hQne₁ := blocks_dropLast_ne_nil h₂; have hQ := dropLast_mem_validPartitions hP hne
    let R := (P.dropLast hne).dropLast hQne₁
    have hR : R.blocks = P.blocks.dropLast.dropLast := by
      rw [OrderedSetPartition.blocks_dropLast, OrderedSetPartition.blocks_dropLast]
    have hRmove : involutionR2 A B R ≠ R := fun hEqR ↦ hmove <| by
      ext1; rw [blocks_involutionR2_caseC A B h₂ hcard hLt hnmem, hEqR, hR,
        show P.blocks.dropLast.dropLast ++
            [P.blocks.dropLast.getLast hQne, P.blocks.getLast hne] =
          (P.blocks.dropLast.dropLast ++ [P.blocks.dropLast.getLast hQne]) ++
            [P.blocks.getLast hne] by simp,
        List.dropLast_append_getLast hQne, List.dropLast_append_getLast hne]
    have h := involutionR2_caseC A B h₂ hcard hLt hnmem; dsimp only at h
    have hadd₁ := negBlockCount_dropLast_add B P hne
    have hadd₂ := negBlockCount_dropLast_add B (P.dropLast hne) hQne₁
    rw [h, negBlockCount_cast, negBlockCount_snoc, negBlockCount_snoc]
    rcases ih (dropLast_mem_validPartitions hQ hQne₁) hRmove with hih | hih <;> omega
  | caseD s P hne hcard₂ hmem =>
    rw [involutionR2_caseD A B hne hcard₂ hmem, negBlockCount_splitLast]
    have hL₁_ab := mem_validPartitions_iff.mp hP _ (List.getLast_mem hne)
    have hadd₁ := negBlockCount_dropLast_add B P hne; rw [ite_eq_right h1notB]
    rcases Nat.even_or_odd (P.blocks.getLast hne).card with hev | hodd
    · have h₁B := (mem_right_iff_even_of_mem_union hA hB hL₁_ab).mpr hev
      have h₁subB : (P.blocks.getLast hne).card - 1 ∉ B := by
        rw [mem_right_iff_even_of_mem_union hA hB hmem, Nat.not_even_iff_odd]
        rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      rw [ite_eq_left h₁B] at hadd₁ ⊢; rw [ite_eq_right h₁subB]; omega
    · have h₁B : (P.blocks.getLast hne).card ∉ B := by
        rw [mem_right_iff_even_of_mem_union hA hB hL₁_ab]; exact Nat.not_even_iff_odd.mpr hodd
      have h₁subB : (P.blocks.getLast hne).card - 1 ∈ B := by
        rw [mem_right_iff_even_of_mem_union hA hB hmem]
        rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
      rw [ite_eq_right h₁B, ite_eq_left h₁subB]; omega
  | caseE s P hne hcard₂ hnmem ih =>
    have hQmove : involutionR2 A B (P.dropLast hne) ≠ P.dropLast hne := fun hEqQ ↦ hmove <| by
      ext1; rw [blocks_involutionR2_caseE A B hne hcard₂ hnmem, hEqQ]
      exact List.dropLast_append_getLast hne
    have h := involutionR2_caseE A B hne hcard₂ hnmem; dsimp only at h
    have hadd₁ := negBlockCount_dropLast_add B P hne
    rw [h, negBlockCount_cast, negBlockCount_snoc]
    rcases ih (dropLast_mem_validPartitions hP hne) hQmove with hih | hih <;> omega

/-- **Sign-reversal of `involutionR2`** (holds without assuming `IsOddEnded A B`). -/
theorem even_negBlockCount_involutionR2_iff {A B : Set ℕ}
    (hA : A ⊆ oddPosSet) (hB : B ⊆ evenPosSet) {s : Finset ℕ} {P : OrderedSetPartition s}
    (hP : P ∈ validPartitions s A B) (hmove : involutionR2 A B P ≠ P) :
    Even (negBlockCount B P) ↔ Odd (negBlockCount B (involutionR2 A B P)) := by
  rcases negBlockCount_involutionR2_eq_add_one_or_sub_one hA hB hP hmove with h | h
  · rw [h]; exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩⟩
  · rw [h]; exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩

private def restrictOrderIsoSdiff {s t : Finset ℕ} (e : s ≃o t) (L : Finset ℕ) :
    (s \ L : Finset ℕ) ≃o (t \ OrderedSetPartition.mapBlock e.toEquiv L : Finset ℕ) where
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
    {L C : Finset ℕ} (hC : C ⊆ s \ L) :
    OrderedSetPartition.mapBlock (restrictOrderIsoSdiff e L).toEquiv C =
      OrderedSetPartition.mapBlock e.toEquiv C := by
  ext y; simp only [OrderedSetPartition.mem_mapBlock_iff, Finset.mem_sdiff]
  refine ⟨fun ⟨⟨hyt, _⟩, hxC⟩ ↦ ⟨hyt, hxC⟩, fun ⟨hyt, hxC⟩ ↦ ⟨⟨hyt, fun ⟨_, hxL⟩ ↦ ?_⟩, hxC⟩⟩
  exact (Finset.mem_sdiff.mp (hC hxC)).2 hxL
private lemma mapBlock_union {s t : Finset ℕ} (e : s ≃ t) (C D : Finset ℕ) :
    OrderedSetPartition.mapBlock e (C ∪ D) =
      OrderedSetPartition.mapBlock e C ∪ OrderedSetPartition.mapBlock e D := by
  ext y; simp only [OrderedSetPartition.mem_mapBlock_iff, Finset.mem_union]
  exact ⟨fun ⟨hy, h⟩ ↦ h.elim (fun h ↦ Or.inl ⟨hy, h⟩) (fun h ↦ Or.inr ⟨hy, h⟩),
    fun h ↦ h.elim (fun ⟨hy, h⟩ ↦ ⟨hy, Or.inl h⟩) (fun ⟨hy, h⟩ ↦ ⟨hy, Or.inr h⟩)⟩
private lemma mapBlock_singleton {s t : Finset ℕ} (e : s ≃ t) {m : ℕ} (hm : m ∈ s) :
    OrderedSetPartition.mapBlock e {m} = {(e ⟨m, hm⟩).1} := by
  ext y; simp only [OrderedSetPartition.mem_mapBlock_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hy, h⟩ ↦ ?_, fun h ↦ ⟨h ▸ (e ⟨m, hm⟩).2, by subst h; simp⟩⟩
  exact (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)).symm.trans
    (congrArg (fun z ↦ (e z).1) (Subtype.ext h : e.symm ⟨y, hy⟩ = ⟨m, hm⟩))
private lemma mapBlock_erase {s t : Finset ℕ} (e : s ≃ t) {L : Finset ℕ} {m : ℕ} (hm : m ∈ s) :
    OrderedSetPartition.mapBlock e (L.erase m) =
      (OrderedSetPartition.mapBlock e L).erase (e ⟨m, hm⟩).1 := by
  ext y; simp only [OrderedSetPartition.mem_mapBlock_iff, Finset.mem_erase]
  refine ⟨fun ⟨hy, hne, hL⟩ ↦ ⟨fun hEq ↦ hne ?_, hy, hL⟩,
    fun ⟨hne, hy, hL⟩ ↦ ⟨hy, fun hEq ↦ hne ?_, hL⟩⟩
  · exact congrArg Subtype.val
      (e.injective (Subtype.ext ((congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)).trans hEq)))
  · exact (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)).symm.trans
      (congrArg (fun z ↦ (e z).1) (Subtype.ext hEq : e.symm ⟨y, hy⟩ = ⟨m, hm⟩))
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
  rw [blockLt_congr hlast₂ hlast₁]; exact blockLt_mapBlock_orderIso e
    (P.blocks_subset (List.dropLast_subset _ (List.getLast_mem hQne)))
    (P.blocks_subset (List.getLast_mem hne))
private lemma blocks_involutionR2_transport_dropLast (A B : Set ℕ) {s t : Finset ℕ}
    (e : s ≃o t) (P : OrderedSetPartition s) (hne : P.blocks ≠ [])
    (hneT : (OrderedSetPartition.transport e.toEquiv P).blocks ≠ [] := by simp [hne])
    (ih : ∀ {u : Finset ℕ} (e' : (s \ P.blocks.getLast hne : Finset ℕ) ≃o u),
      OrderedSetPartition.transport e'.toEquiv (involutionR2 A B (P.dropLast hne)) =
        involutionR2 A B (OrderedSetPartition.transport e'.toEquiv (P.dropLast hne))) :
    (involutionR2 A B ((OrderedSetPartition.transport e.toEquiv P).dropLast hneT)).blocks =
      (involutionR2 A B (P.dropLast hne)).blocks.map
        (OrderedSetPartition.mapBlock e.toEquiv) := by
  have hdl : (OrderedSetPartition.transport e.toEquiv P).dropLast hneT =
      (OrderedSetPartition.transport (restrictOrderIsoSdiff e (P.blocks.getLast hne)).toEquiv
        (P.dropLast hne)).cast (by simp [List.getLast_map]) := by
    ext1; rw [OrderedSetPartition.blocks_dropLast, OrderedSetPartition.blocks_cast,
      OrderedSetPartition.blocks_transport, OrderedSetPartition.blocks_transport,
      OrderedSetPartition.blocks_dropLast, ← List.map_dropLast]
    exact (List.map_congr_left fun C hC ↦
      mapBlock_restrictOrderIsoSdiff e ((P.dropLast hne).blocks_subset hC)).symm
  rw [hdl, involutionR2_cast, OrderedSetPartition.blocks_cast,
    ← ih (restrictOrderIsoSdiff e (P.blocks.getLast hne)), OrderedSetPartition.blocks_transport]
  exact List.map_congr_left fun C hC ↦
    mapBlock_restrictOrderIsoSdiff e ((involutionR2 A B (P.dropLast hne)).blocks_subset hC)

/-- `involutionR2 A B` commutes with functorial transport along any order isomorphism
`e : s ≃o t`. -/
theorem transport_orderIso_involutionR2 (A B : Set ℕ) {s t : Finset ℕ}
    (e : s ≃o t) (P : OrderedSetPartition s) :
    OrderedSetPartition.transport e.toEquiv (involutionR2 A B P) =
      involutionR2 A B (OrderedSetPartition.transport e.toEquiv P) := by
  induction P using involutionR2_induct A B generalizing t with
  | nil s P hne =>
    rw [involutionR2_of_blocks_eq_nil A B hne, involutionR2_of_blocks_eq_nil A B (by simp [hne])]
  | single s P hne hlen hcard =>
    have hneT : (OrderedSetPartition.transport e.toEquiv P).blocks ≠ [] := by simp [hne]
    rw [involutionR2_of_length_eq_one_card_eq_one A B hne hlen hcard,
      involutionR2_of_length_eq_one_card_eq_one A B hneT (by simp [hlen])
        ((card_getLast_transport e.toEquiv P hne hneT).trans hcard)]
  | caseA s P h₂ hcard hLt hmem =>
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    set T := OrderedSetPartition.transport e.toEquiv P
    have h₂T : 2 ≤ T.blocks.length := by simpa [T] using h₂
    have hneT := T.blocks_ne_nil_of_two_le h₂T
    have hQneT := T.dropLast_blocks_ne_nil_of_two_le h₂T
    rw [involutionR2_caseA A B h₂ hcard hLt hmem, involutionR2_caseA A B h₂T
      ((card_getLast_transport e.toEquiv P hne hneT).trans hcard)
      ((blockLt_getLast_transport_iff e P h₂ h₂T).mpr hLt)
      (card_getLast_dropLast_transport e.toEquiv P h₂ h₂T ▸ hmem)]
    ext1; rw [OrderedSetPartition.blocks_transport, P.blocks_mergeLast h₂, T.blocks_mergeLast h₂T,
      List.map_append, List.map_singleton, show T.blocks.dropLast.dropLast =
        P.blocks.dropLast.dropLast.map (OrderedSetPartition.mapBlock e.toEquiv) by simp [T],
      mapBlock_union]
    exact congrArg (P.blocks.dropLast.dropLast.map _ ++ [·])
      (congrArg₂ (· ∪ ·) (getLast_dropLast_map _ hQne hQneT).symm (List.getLast_map hneT).symm)
  | caseB s P h₂ hcard hnLt ih =>
    have hne := P.blocks_ne_nil_of_two_le h₂; set T := OrderedSetPartition.transport e.toEquiv P
    have h₂T : 2 ≤ T.blocks.length := by simpa [T] using h₂
    have hneT := T.blocks_ne_nil_of_two_le h₂T
    ext1; rw [OrderedSetPartition.blocks_transport, blocks_involutionR2_caseB A B h₂ hcard hnLt,
      blocks_involutionR2_caseB A B h₂T
        ((card_getLast_transport e.toEquiv P hne hneT).trans hcard)
        (mt (blockLt_getLast_transport_iff e P h₂ h₂T).mp hnLt),
      List.map_append, List.map_singleton,
      blocks_involutionR2_transport_dropLast A B e P hne hneT ih,
      show T.blocks.getLast hneT = _ from List.getLast_map hneT]
  | caseC s P h₂ hcard hLt hnmem ih =>
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    have hQne₁ := blocks_dropLast_ne_nil h₂; set T := OrderedSetPartition.transport e.toEquiv P
    have h₂T : 2 ≤ T.blocks.length := by simpa [T] using h₂
    have hneT := T.blocks_ne_nil_of_two_le h₂T
    have hQneT := T.dropLast_blocks_ne_nil_of_two_le h₂T
    have hQneT₁ := blocks_dropLast_ne_nil h₂T
    have hlast₁ : T.blocks.getLast hneT =
        OrderedSetPartition.mapBlock e.toEquiv (P.blocks.getLast hne) := List.getLast_map hneT
    have hlast₂ : T.blocks.dropLast.getLast hQneT =
        OrderedSetPartition.mapBlock e.toEquiv (P.blocks.dropLast.getLast hQne) :=
      getLast_dropLast_map _ hQne hQneT
    let e₁ := restrictOrderIsoSdiff e (P.blocks.getLast hne)
    let e₂ := restrictOrderIsoSdiff e₁ ((P.dropLast hne).blocks.getLast hQne₁)
    have hL₂eq : (P.dropLast hne).blocks.getLast hQne₁ = P.blocks.dropLast.getLast hQne := by simp
    have hL₂Teq : (T.dropLast hneT).blocks.getLast hQneT₁ = T.blocks.dropLast.getLast hQneT := by
      simp
    have hs₂ : (t \ OrderedSetPartition.mapBlock e.toEquiv (P.blocks.getLast hne)) \
        OrderedSetPartition.mapBlock e₁.toEquiv ((P.dropLast hne).blocks.getLast hQne₁) =
        (t \ T.blocks.getLast hneT) \ (T.dropLast hneT).blocks.getLast hQneT₁ := by
      rw [mapBlock_restrictOrderIsoSdiff e
          ((P.dropLast hne).blocks_subset (List.getLast_mem hQne₁)),
        hL₂eq, hL₂Teq, hlast₁, hlast₂]
    have hRT : (T.dropLast hneT).dropLast hQneT₁ =
        (OrderedSetPartition.transport e₂.toEquiv
          ((P.dropLast hne).dropLast hQne₁)).cast hs₂ := by
      have hRblocks : ((P.dropLast hne).dropLast hQne₁).blocks = P.blocks.dropLast.dropLast := by
        rw [OrderedSetPartition.blocks_dropLast, OrderedSetPartition.blocks_dropLast]
      ext1; rw [OrderedSetPartition.blocks_dropLast, OrderedSetPartition.blocks_cast,
        OrderedSetPartition.blocks_dropLast, OrderedSetPartition.blocks_transport,
        OrderedSetPartition.blocks_transport, hRblocks, ← List.map_dropLast, ← List.map_dropLast]
      refine (List.map_congr_left fun C hC ↦ ?_).symm
      have hCR : C ⊆ (s \ P.blocks.getLast hne) \ (P.dropLast hne).blocks.getLast hQne₁ :=
        ((P.dropLast hne).dropLast hQne₁).blocks_subset (hRblocks ▸ hC)
      rw [mapBlock_restrictOrderIsoSdiff e₁ hCR,
        mapBlock_restrictOrderIsoSdiff e (hCR.trans Finset.sdiff_subset)]
    ext1
    rw [OrderedSetPartition.blocks_transport, blocks_involutionR2_caseC A B h₂ hcard hLt hnmem,
      blocks_involutionR2_caseC A B h₂T
        ((card_getLast_transport e.toEquiv P hne hneT).trans hcard)
        ((blockLt_getLast_transport_iff e P h₂ h₂T).mpr hLt)
        (card_getLast_dropLast_transport e.toEquiv P h₂ h₂T ▸ hnmem),
      List.map_append, List.map_cons, List.map_cons, List.map_nil, hRT, involutionR2_cast,
      OrderedSetPartition.blocks_cast, ← ih e₂, OrderedSetPartition.blocks_transport,
      hlast₂, hlast₁]
    congr 1; refine List.map_congr_left fun C hC ↦ ?_
    have hCR := (involutionR2 A B ((P.dropLast hne).dropLast hQne₁)).blocks_subset hC
    rw [mapBlock_restrictOrderIsoSdiff e₁ hCR,
      mapBlock_restrictOrderIsoSdiff e (hCR.trans Finset.sdiff_subset)]
  | caseD s P hne hcard₂ hmem =>
    have hL₁_ne := P.nonempty_mem _ (List.getLast_mem hne)
    have hL₁_sub := P.blocks_subset (List.getLast_mem hne)
    set T := OrderedSetPartition.transport e.toEquiv P
    have hneT : T.blocks ≠ [] := by simp [T, hne]
    have hlast₁ : T.blocks.getLast hneT =
        OrderedSetPartition.mapBlock e.toEquiv (P.blocks.getLast hne) := List.getLast_map hneT
    have hcard₁ := card_getLast_transport e.toEquiv P hne hneT
    rw [involutionR2_caseD A B hne hcard₂ hmem,
      involutionR2_caseD A B hneT (hcard₁ ▸ hcard₂) (hcard₁ ▸ hmem)]
    ext1; rw [OrderedSetPartition.blocks_transport, P.blocks_splitLast hne hcard₂,
      T.blocks_splitLast hneT (hcard₁ ▸ hcard₂), List.map_append, List.map_cons, List.map_cons,
      List.map_nil, show T.blocks.dropLast =
        P.blocks.dropLast.map (OrderedSetPartition.mapBlock e.toEquiv) by simp [T]]
    have hmL : (P.blocks.getLast hne).max' hL₁_ne ∈ s := hL₁_sub (Finset.max'_mem _ hL₁_ne)
    have hmax : (T.blocks.getLast hneT).max' (T.nonempty_mem _ (List.getLast_mem hneT)) =
        (e ⟨(P.blocks.getLast hne).max' hL₁_ne, hmL⟩).1 := by
      simpa [hlast₁] using OrderedSetPartition.max'_mapBlock_orderIso e hL₁_sub hL₁_ne
    rw [hmax, hlast₁, mapBlock_erase e.toEquiv hmL, mapBlock_singleton e.toEquiv hmL]; rfl
  | caseE s P hne hcard₂ hnmem ih =>
    set T := OrderedSetPartition.transport e.toEquiv P
    have hneT : T.blocks ≠ [] := by simp [T, hne]
    have hcard₁ := card_getLast_transport e.toEquiv P hne hneT
    ext1
    rw [OrderedSetPartition.blocks_transport, blocks_involutionR2_caseE A B hne hcard₂ hnmem,
      blocks_involutionR2_caseE A B hneT (hcard₁ ▸ hcard₂) (hcard₁ ▸ hnmem), List.map_append,
      List.map_singleton, blocks_involutionR2_transport_dropLast A B e P hne hneT ih,
      show T.blocks.getLast hneT = _ from List.getLast_map hneT]

end InvolutionProperties

/-! ### Concrete Examples (Section 2 Example 2.1 and Section 3.1 Remark 3.2 & Example 3.4) -/

section ConcreteExamples

/-- On `[6]` with `A = {1, 3, 5}` and `B = {4}`, `1/234/5/6` is fixed by `involutionR2`, whereas
`123/4/5/6` pairs with `1234/5/6`. -/
theorem involutionR2_example_Icc6 :
    let A : Set ℕ := {1, 3, 5}; let B : Set ℕ := {4}
    let P_fixed : OrderedSetPartition (Finset.Icc 1 6) :=
      ⟨[{1}, {2, 3, 4}, {5}, {6}], by decide, by decide, by decide⟩
    let P_move : OrderedSetPartition (Finset.Icc 1 6) :=
      ⟨[{1, 2, 3}, {4}, {5}, {6}], by decide, by decide, by decide⟩
    let P_merged : OrderedSetPartition (Finset.Icc 1 6) :=
      ⟨[{1, 2, 3, 4}, {5}, {6}], by decide, by decide, by decide⟩
    involutionR2 A B P_fixed = P_fixed ∧
      involutionR2 A B P_move = P_merged ∧ involutionR2 A B P_merged = P_move := by
  intro A B P_fixed P_move P_merged
  have hnmem2 : ∀ {n : ℕ}, n = 2 → n ∉ A ∪ B := by rintro _ rfl; simp [A, B]
  have hmem4 : ∀ {n : ℕ}, n = 4 → n ∈ A ∪ B := by rintro _ rfl; exact Or.inr rfl
  have hmem3 : ∀ {n : ℕ}, n = 3 → n ∈ A ∪ B := by rintro _ rfl; exact Or.inl (Or.inr (Or.inl rfl))
  refine ⟨?_, ?_, ?_⟩
  · ext1; refine (blocks_involutionR2_caseC A B (by decide) (by decide) (by decide)
      (hnmem2 (by decide))).trans ?_
    rw [blocks_involutionR2_caseE A B (P := (P_fixed.dropLast (by decide)).dropLast (by decide))
      (by decide) (by decide) (hnmem2 (by decide)),
      involutionR2_of_length_eq_one_card_eq_one A B (by decide) (by decide) (by decide)]; decide
  · ext1; refine (blocks_involutionR2_caseC A B (by decide) (by decide) (by decide)
      (hnmem2 (by decide))).trans ?_
    rw [involutionR2_caseA A B (P := (P_move.dropLast (by decide)).dropLast (by decide))
      (by decide) (by decide) (by decide) (hmem4 (by decide)),
      OrderedSetPartition.blocks_mergeLast]; decide
  · ext1; refine (blocks_involutionR2_caseC A B (by decide) (by decide) (by decide)
      (hnmem2 (by decide))).trans ?_
    rw [involutionR2_caseD A B (P := (P_merged.dropLast (by decide)).dropLast (by decide))
      (by decide) (by decide) (hmem3 (by decide)), OrderedSetPartition.blocks_splitLast]; decide

/-- On `[9]` with `A = {1, 3}` and `B = {2}`, `involutionR2 A B` pairs `134/28/567/9` with
`134/2/8/567/9` (freeze skip past `{5, 6, 7}` and `{9}`) and `234/1/56/79/8` with
`234/1/56/7/9/8` (block skip past `{8}`). -/
theorem involutionR2_example_Icc9 :
    let A : Set ℕ := {1, 3}; let B : Set ℕ := {2}
    let P_freeze : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{1, 3, 4}, {2, 8}, {5, 6, 7}, {9}], by decide, by decide, by decide⟩
    let P_freeze' : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{1, 3, 4}, {2}, {8}, {5, 6, 7}, {9}], by decide, by decide, by decide⟩
    let P_skip : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{2, 3, 4}, {1}, {5, 6}, {7, 9}, {8}], by decide, by decide, by decide⟩
    let P_skip' : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{2, 3, 4}, {1}, {5, 6}, {7}, {9}, {8}], by decide, by decide, by decide⟩
    involutionR2 A B P_freeze = P_freeze' ∧ involutionR2 A B P_freeze' = P_freeze ∧
      involutionR2 A B P_skip = P_skip' ∧ involutionR2 A B P_skip' = P_skip := by
  intro A B P_freeze P_freeze' P_skip P_skip'
  have hnmem4 : ∀ {n : ℕ}, n = 4 → n ∉ A ∪ B := by rintro _ rfl; simp [A, B]
  have hmem1 : ∀ {n : ℕ}, n = 1 → n ∈ A ∪ B := by rintro _ rfl; exact Or.inl (Or.inl rfl)
  have hmem2 : ∀ {n : ℕ}, n = 2 → n ∈ A ∪ B := by rintro _ rfl; exact Or.inr rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext1; refine (blocks_involutionR2_caseC A B (by decide) (by decide) (by decide)
      (hnmem4 (by decide))).trans ?_
    rw [involutionR2_caseD A B (P := (P_freeze.dropLast (by decide)).dropLast (by decide))
      (by decide) (by decide) (hmem1 (by decide)), OrderedSetPartition.blocks_splitLast]; decide
  · ext1; refine (blocks_involutionR2_caseC A B (by decide) (by decide) (by decide)
      (hnmem4 (by decide))).trans ?_
    rw [involutionR2_caseA A B (P := (P_freeze'.dropLast (by decide)).dropLast (by decide))
      (by decide) (by decide) (by decide) (hmem2 (by decide)),
      OrderedSetPartition.blocks_mergeLast]; decide
  · ext1; refine (blocks_involutionR2_caseB A B (by decide) (by decide) (by decide)).trans ?_
    rw [involutionR2_caseD A B (P := P_skip.dropLast (by decide))
      (by decide) (by decide) (hmem1 (by decide)), OrderedSetPartition.blocks_splitLast]; decide
  · ext1; refine (blocks_involutionR2_caseB A B (by decide) (by decide) (by decide)).trans ?_
    rw [involutionR2_caseA A B (P := P_skip'.dropLast (by decide))
      (by decide) (by decide) (by decide) (hmem2 (by decide)),
      OrderedSetPartition.blocks_mergeLast]; decide

end ConcreteExamples

end Papers.arxiv_2303_14057
