module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Engbers, David Galvin, and Cliff Smyth (Clifford Smyth),
"Reciprocals of thinned exponential series", arXiv:2303.14057v2 (4-arxiv-submission-2.tex,
2023-03-24), https://arxiv.org/abs/2303.14057v2. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_14057.StretchedPrimitives

/-!
# `(b, r)`-Stretched Inductive Sign-Reversing Involution: Definition, Word Invariance & Validity

Formalization of `CanRGroup` and the inductive `(b, r)`-stretched sign-reversing involution
`involutionStretched b r A B` (Cases A1, A2, B1–B5, C1, C2, D), its equational API,
`involutionStretched_induct`, underlying-word/permutation invariance, and validity preservation
on `validPartitions s A B`, following Sections 4.1–4.2 of Engbers, Galvin, and Smyth,
*"Reciprocals of thinned exponential series"*
([arXiv:2303.14057v2](https://arxiv.org/abs/2303.14057v2), `4-arxiv-submission-2.tex`), proved
under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2303_14057
open Combinatorics

/-! ### Definition and Equational API for `involutionStretched` -/

section StretchedInvolutionDef

/-- List-level predicate for an `r`-group `(D, M_1, ..., M_{r-1})` at the end of a block list.
-/
def CanRGroupList (b r : ℕ) (L : List (Finset ℕ)) : Prop :=
  r ≤ L.length ∧
    match L.drop (L.length - r) with
    | [] => False
    | D :: rest =>
      (∀ M ∈ rest, M.card = b) ∧ D.card ∈ stretchedOddSet b r ∧ (D :: rest).IsChain BlockLt
/-- Whether the last `r` blocks of `P` form an increasing group `(D, M_1, ..., M_{r-1})` with
`D.card ∈ stretchedOddSet b r` and `M_i.card = b` (joint guard for Cases B2 and B3). -/
def CanRGroup (b r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s) : Prop :=
  CanRGroupList b r P.blocks
/-- Unfolding of `CanRGroup` in terms of `CanRGroupList`. -/
theorem canRGroup_def (b r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s) :
    CanRGroup b r P ↔ CanRGroupList b r P.blocks := Iff.rfl
/-- Unfolding of `CanRGroupList`. -/
theorem canRGroupList_def (b r : ℕ) (L : List (Finset ℕ)) :
    CanRGroupList b r L ↔ r ≤ L.length ∧
      match L.drop (L.length - r) with
      | [] => False
      | D :: rest =>
        (∀ M ∈ rest, M.card = b) ∧ D.card ∈ stretchedOddSet b r ∧ (D :: rest).IsChain BlockLt :=
  Iff.rfl
/-- Projection `CanRGroup b r P → r ≤ P.blocks.length`. -/
theorem CanRGroup.length_le {b r : ℕ} {s : Finset ℕ} {P : OrderedSetPartition s}
    (hG : CanRGroup b r P) : r ≤ P.blocks.length := hG.1
/-- Unfolding characterization of `CanRGroup` when `1 ≤ r`. -/
theorem canRGroup_iff {b r : ℕ} (hr : 1 ≤ r) {s : Finset ℕ} {P : OrderedSetPartition s} :
    CanRGroup b r P ↔ ∃ hlen : r ≤ P.blocks.length,
      let tailR := P.blocks.drop (P.blocks.length - r)
      (∀ M ∈ tailR.tail, M.card = b) ∧
        (tailR[0]'(by dsimp only [tailR]; rw [List.length_drop]; omega)).card ∈
          stretchedOddSet b r ∧ tailR.IsChain BlockLt := by
  unfold CanRGroup CanRGroupList
  refine ⟨fun ⟨hlen, hmatch⟩ ↦ ⟨hlen, ?_⟩, fun ⟨hlen, htail⟩ ↦ ⟨hlen, ?_⟩⟩
  · have hne_t : P.blocks.drop (P.blocks.length - r) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
    have hcons : P.blocks.drop (P.blocks.length - r) =
        (P.blocks.drop (P.blocks.length - r))[0]'(by rw [List.length_drop]; omega) ::
          (P.blocks.drop (P.blocks.length - r)).tail :=
      (List.head_eq_getElem_zero hne_t ▸ List.cons_head_tail hne_t).symm
    rw [hcons] at hmatch; exact ⟨hmatch.1, hmatch.2.1, hcons ▸ hmatch.2.2⟩
  · dsimp only at htail
    have hne_t : P.blocks.drop (P.blocks.length - r) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
    have hcons : P.blocks.drop (P.blocks.length - r) =
        (P.blocks.drop (P.blocks.length - r))[0]'(by rw [List.length_drop]; omega) ::
          (P.blocks.drop (P.blocks.length - r)).tail :=
      (List.head_eq_getElem_zero hne_t ▸ List.cons_head_tail hne_t).symm
    rw [hcons]; exact ⟨htail.1, htail.2.1, hcons ▸ htail.2.2⟩
private lemma sdiff_card_lt {s L : Finset ℕ} (hsub : L ⊆ s) (hne : L.Nonempty) :
    (s \ L).card < s.card := by
  rw [Finset.card_sdiff_of_subset hsub]
  exact Nat.sub_lt (Finset.card_pos.mpr (hne.mono hsub)) (Finset.card_pos.mpr hne)
private lemma dropLastR_sdiff_card_lt {r : ℕ} {s : Finset ℕ} (P : OrderedSetPartition s)
    (hr : 1 ≤ r) (hlen : r ≤ P.blocks.length) :
    (s \ (P.blocks.drop (P.blocks.length - r)).foldr (· ∪ ·) (∅ : Finset ℕ)).card < s.card := by
  set tailR := P.blocks.drop (P.blocks.length - r)
  have hsub : tailR.foldr (· ∪ ·) (∅ : Finset ℕ) ⊆ s := fun x hx ↦ by
    rcases mem_foldr_union_list_iff.mp hx with ⟨D, hD, hxD⟩
    exact P.blocks_subset (List.mem_of_mem_drop hD) hxD
  obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil tailR
    (List.ne_nil_of_length_pos (by dsimp [tailR]; rw [List.length_drop]; omega))
  obtain ⟨x, hx⟩ := P.nonempty_mem B (List.mem_of_mem_drop hB)
  exact sdiff_card_lt hsub ⟨x, mem_foldr_union_list_iff.mpr ⟨B, hB, hx⟩⟩

/-- Unified `(b, r)`-stretched inductive sign-reversing involution `i_n` (`1 ≤ b`, `2 ≤ r`). -/
noncomputable def involutionStretched (b r : ℕ) (A B : Set ℕ) :
    ∀ {s : Finset ℕ}, OrderedSetPartition s → OrderedSetPartition s
  | s, P => by
    classical
    exact if hbr : ¬ (1 ≤ b ∧ 2 ≤ r) then P
    else if hne : P.blocks = [] then P
    else
      have hb : 1 ≤ b := (not_not.mp hbr).1
      have hr : 2 ≤ r := (not_not.mp hbr).2
      let L₁ := P.blocks.getLast hne
      have hL₁_ne : L₁.Nonempty := P.nonempty_mem L₁ (List.getLast_mem hne)
      if hL₁_card : L₁.card = b then
        if hlen1 : P.blocks.length = 1 then P
        else
          have h₂ : 2 ≤ P.blocks.length := by have := List.length_pos_iff.mpr hne; omega
          let Q := P.dropLast hne
          have hQne : Q.blocks ≠ [] := P.dropLast_blocks_ne_nil_of_two_le h₂
          let L₂ := Q.blocks.getLast hQne
          if heven : L₂.card ∈ stretchedEvenSet b r then
            if hA2 : BlockLt L₂ L₁ ∧ L₂.card + b ∈ A ∪ B then P.mergeLast h₂
            else
              ((involutionStretched b r A B Q).snoc hL₁_ne Finset.sdiff_disjoint).cast
                (Finset.sdiff_union_of_subset (P.blocks_subset (List.getLast_mem hne)))
          else
            if hG : CanRGroup b r P then
              have hlenR : r ≤ P.blocks.length := hG.1
              let tailR := P.blocks.drop (P.blocks.length - r)
              let D := tailR[0]'(by dsimp only [tailR]; rw [List.length_drop]; omega)
              if hB2 : D.card + (r - 1) * b ∈ A ∪ B then mergeLastR r P hr hlenR
              else replacePrefixR r P (involutionStretched b r A B (dropLastR r P))
            else
              ((involutionStretched b r A B Q).snoc hL₁_ne Finset.sdiff_disjoint).cast
                (Finset.sdiff_union_of_subset (P.blocks_subset (List.getLast_mem hne)))
      else
        if hC1 : L₁.card ∈ stretchedEvenSet b r ∧ r * b ≤ L₁.card ∧
            L₁.card - (r - 1) * b ∈ A ∪ B then
          splitLastR b r P hb hr hne hC1.2.1
        else if hC2 : L₁.card ∈ stretchedOddSet b r ∧ b < L₁.card ∧
            L₁.card - b ∈ A ∪ B then
          splitLastBlock b P hb hne hC2.2.1
        else
          ((involutionStretched b r A B (P.dropLast hne)).snoc hL₁_ne Finset.sdiff_disjoint).cast
            (Finset.sdiff_union_of_subset (P.blocks_subset (List.getLast_mem hne)))
termination_by s => s.card
decreasing_by
  · exact sdiff_card_lt (P.blocks_subset (List.getLast_mem hne)) hL₁_ne
  · exact dropLastR_sdiff_card_lt P (by omega) hG.1
  · exact sdiff_card_lt (P.blocks_subset (List.getLast_mem hne)) hL₁_ne
  · exact sdiff_card_lt (P.blocks_subset (List.getLast_mem hne)) hL₁_ne

/-- Casting the ambient set commutes with `involutionStretched`. -/
@[simp, grind =] theorem involutionStretched_cast (b r : ℕ) (A B : Set ℕ)
    {s t : Finset ℕ} (h : s = t) (P : OrderedSetPartition s) :
    involutionStretched b r A B (P.cast h) = (involutionStretched b r A B P).cast h := by
  subst h; rfl
/-- `(involutionStretched b r A B P).blocks = []` iff `P.blocks = []`. -/
theorem blocks_involutionStretched_eq_nil_iff (b r : ℕ) (A B : Set ℕ)
    {s : Finset ℕ} (P : OrderedSetPartition s) :
    (involutionStretched b r A B P).blocks = [] ↔ P.blocks = [] := by
  rw [OrderedSetPartition.blocks_eq_nil_iff, OrderedSetPartition.blocks_eq_nil_iff]
/-- Totalized parameter guard: when `¬ (1 ≤ b ∧ 2 ≤ r)`, `involutionStretched` is the identity. -/
theorem involutionStretched_of_not_valid (b r : ℕ) (A B : Set ℕ) (hbr : ¬ (1 ≤ b ∧ 2 ≤ r))
    {s : Finset ℕ} (P : OrderedSetPartition s) : involutionStretched b r A B P = P := by
  rw [involutionStretched, dite_eq_left hbr]
/-- Base case: `involutionStretched` fixes the empty partition. -/
theorem involutionStretched_of_blocks_eq_nil (b r : ℕ) (A B : Set ℕ)
    {s : Finset ℕ} {P : OrderedSetPartition s} (hne : P.blocks = []) :
    involutionStretched b r A B P = P := by
  by_cases hbr : ¬ (1 ≤ b ∧ 2 ≤ r)
  · exact involutionStretched_of_not_valid b r A B hbr P
  · rw [involutionStretched, dite_eq_right hbr, dite_eq_left hne]
/-- Base case: `involutionStretched` fixes a single-block partition of cardinality `b`. -/
theorem involutionStretched_of_length_eq_one_card_eq {b r : ℕ} (A B : Set ℕ)
    (hb : 1 ≤ b) (hr : 2 ≤ r) {s : Finset ℕ} {P : OrderedSetPartition s}
    (hne : P.blocks ≠ []) (hlen : P.blocks.length = 1)
    (hcard : (P.blocks.getLast hne).card = b) : involutionStretched b r A B P = P := by
  rw [involutionStretched, dite_eq_right (not_not.mpr ⟨hb, hr⟩), dite_eq_right hne,
    dite_eq_left hcard, dite_eq_left hlen]
/-- Case A2 (`1`-merge): `L₁.card = b`, `L₂` stretched-even, `BlockLt L₂ L₁`,
`L₂.card + b ∈ A ∪ B`. -/
theorem involutionStretched_caseA2 {b r : ℕ} (A B : Set ℕ) (hb : 1 ≤ b) (hr : 2 ≤ r)
    {s : Finset ℕ} {P : OrderedSetPartition s} (h₂ : 2 ≤ P.blocks.length)
    (hcard : (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = b)
    (heven : (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card ∈
      stretchedEvenSet b r)
    (hLt : BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)))
    (hmem : (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card + b ∈
      A ∪ B) : involutionStretched b r A B P = P.mergeLast h₂ := by
  have hne := P.blocks_ne_nil_of_two_le h₂; have hlen1 : P.blocks.length ≠ 1 := by omega
  have hL₂ : (P.dropLast hne).blocks.getLast (blocks_dropLast_ne_nil h₂) =
      P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂) := by simp
  rw [involutionStretched, dite_eq_right (not_not.mpr ⟨hb, hr⟩), dite_eq_right hne,
    dite_eq_left hcard, dite_eq_right hlen1, dite_eq_left (hL₂.symm ▸ heven),
    dite_eq_left ⟨hL₂.symm ▸ hLt, hL₂.symm ▸ hmem⟩]
/-- Case A1 (`b`-singleton skip after a stretched-even block). -/
theorem involutionStretched_caseA1 {b r : ℕ} (A B : Set ℕ) (hb : 1 ≤ b) (hr : 2 ≤ r)
    {s : Finset ℕ} {P : OrderedSetPartition s} (h₂ : 2 ≤ P.blocks.length)
    (hcard : (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = b)
    (heven : (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card ∈
      stretchedEvenSet b r)
    (hnot : ¬ (BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)) ∧
      (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card + b ∈ A ∪ B)) :
    let hne := P.blocks_ne_nil_of_two_le h₂; let L₁ := P.blocks.getLast hne
    involutionStretched b r A B P = ((involutionStretched b r A B (P.dropLast hne)).snoc
      (P.nonempty_mem L₁ (List.getLast_mem hne)) Finset.sdiff_disjoint).cast
      (Finset.sdiff_union_of_subset (P.blocks_subset (List.getLast_mem hne))) := by
  intro hne L₁; have hlen1 : P.blocks.length ≠ 1 := by omega
  have hL₂ : (P.dropLast hne).blocks.getLast (blocks_dropLast_ne_nil h₂) =
      P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂) := by simp
  rw [involutionStretched, dite_eq_right (not_not.mpr ⟨hb, hr⟩), dite_eq_right hne,
    dite_eq_left hcard, dite_eq_right hlen1, dite_eq_left (hL₂.symm ▸ heven),
    dite_eq_right (by rwa [hL₂])]
/-- Block-list form of Case A1. -/
theorem blocks_involutionStretched_caseA1 {b r : ℕ} (A B : Set ℕ) (hb : 1 ≤ b) (hr : 2 ≤ r)
    {s : Finset ℕ} {P : OrderedSetPartition s} (h₂ : 2 ≤ P.blocks.length)
    (hcard : (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = b)
    (heven : (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card ∈
      stretchedEvenSet b r)
    (hnot : ¬ (BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)) ∧
      (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card + b ∈ A ∪ B)) :
    (involutionStretched b r A B P).blocks =
      (involutionStretched b r A B (P.dropLast (P.blocks_ne_nil_of_two_le h₂))).blocks ++
        [P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)] := by
  have h := involutionStretched_caseA1 A B hb hr h₂ hcard heven hnot; dsimp only at h; simp [h]
/-- Case B2 (`(r - 1)`-merge): `CanRGroup b r P` and `D.card + (r - 1) * b ∈ A ∪ B`. -/
theorem involutionStretched_caseB2 {b r : ℕ} (A B : Set ℕ) (hb : 1 ≤ b) (hr : 2 ≤ r)
    {s : Finset ℕ} {P : OrderedSetPartition s} (h₂ : 2 ≤ P.blocks.length)
    (hcard : (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = b)
    (hneven : (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card ∉
      stretchedEvenSet b r)
    (hG : CanRGroup b r P)
    (hmem : ((P.blocks.drop (P.blocks.length - r))[0]'(by
        have := hG.length_le; rw [List.length_drop]; omega)).card + (r - 1) * b ∈ A ∪ B) :
    involutionStretched b r A B P = mergeLastR r P hr hG.length_le := by
  have hne := P.blocks_ne_nil_of_two_le h₂; have hlen1 : P.blocks.length ≠ 1 := by omega
  have hL₂ : (P.dropLast hne).blocks.getLast (blocks_dropLast_ne_nil h₂) =
      P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂) := by simp
  rw [involutionStretched, dite_eq_right (not_not.mpr ⟨hb, hr⟩), dite_eq_right hne,
    dite_eq_left hcard, dite_eq_right hlen1, dite_eq_right (hL₂.symm ▸ hneven),
    dite_eq_left hG, dite_eq_left hmem]
/-- Case B3 (`r`-freeze skip): `CanRGroup b r P` and `D.card + (r - 1) * b ∉ A ∪ B`. -/
theorem involutionStretched_caseB3 {b r : ℕ} (A B : Set ℕ) (hb : 1 ≤ b) (hr : 2 ≤ r)
    {s : Finset ℕ} {P : OrderedSetPartition s} (h₂ : 2 ≤ P.blocks.length)
    (hcard : (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = b)
    (hneven : (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card ∉
      stretchedEvenSet b r)
    (hG : CanRGroup b r P)
    (hnmem : ((P.blocks.drop (P.blocks.length - r))[0]'(by
        have := hG.length_le; rw [List.length_drop]; omega)).card + (r - 1) * b ∉ A ∪ B) :
    involutionStretched b r A B P =
      replacePrefixR r P (involutionStretched b r A B (dropLastR r P)) := by
  have hne := P.blocks_ne_nil_of_two_le h₂; have hlen1 : P.blocks.length ≠ 1 := by omega
  have hL₂ : (P.dropLast hne).blocks.getLast (blocks_dropLast_ne_nil h₂) =
      P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂) := by simp
  rw [involutionStretched, dite_eq_right (not_not.mpr ⟨hb, hr⟩), dite_eq_right hne,
    dite_eq_left hcard, dite_eq_right hlen1, dite_eq_right (hL₂.symm ▸ hneven),
    dite_eq_left hG, dite_eq_right hnmem]
/-- Cases B1, B4, B5 (`b`-singleton skip when `¬ CanRGroup b r P`). -/
theorem involutionStretched_caseB_skip {b r : ℕ} (A B : Set ℕ) (hb : 1 ≤ b) (hr : 2 ≤ r)
    {s : Finset ℕ} {P : OrderedSetPartition s} (h₂ : 2 ≤ P.blocks.length)
    (hcard : (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = b)
    (hneven : (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card ∉
      stretchedEvenSet b r)
    (hnG : ¬ CanRGroup b r P) :
    let hne := P.blocks_ne_nil_of_two_le h₂; let L₁ := P.blocks.getLast hne
    involutionStretched b r A B P = ((involutionStretched b r A B (P.dropLast hne)).snoc
      (P.nonempty_mem L₁ (List.getLast_mem hne)) Finset.sdiff_disjoint).cast
      (Finset.sdiff_union_of_subset (P.blocks_subset (List.getLast_mem hne))) := by
  intro hne L₁; have hlen1 : P.blocks.length ≠ 1 := by omega
  have hL₂ : (P.dropLast hne).blocks.getLast (blocks_dropLast_ne_nil h₂) =
      P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂) := by simp
  rw [involutionStretched, dite_eq_right (not_not.mpr ⟨hb, hr⟩), dite_eq_right hne,
    dite_eq_left hcard, dite_eq_right hlen1, dite_eq_right (hL₂.symm ▸ hneven),
    dite_eq_right hnG]
/-- Block-list form of Cases B1, B4, B5 (`b`-singleton skip). -/
theorem blocks_involutionStretched_caseB_skip {b r : ℕ} (A B : Set ℕ) (hb : 1 ≤ b) (hr : 2 ≤ r)
    {s : Finset ℕ} {P : OrderedSetPartition s} (h₂ : 2 ≤ P.blocks.length)
    (hcard : (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = b)
    (hneven : (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card ∉
      stretchedEvenSet b r)
    (hnG : ¬ CanRGroup b r P) :
    (involutionStretched b r A B P).blocks =
      (involutionStretched b r A B (P.dropLast (P.blocks_ne_nil_of_two_le h₂))).blocks ++
        [P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)] := by
  have h := involutionStretched_caseB_skip A B hb hr h₂ hcard hneven hnG; dsimp only at h; simp [h]
/-- Case C1 (`(r - 1)`-split): `L₁.card ∈ stretchedEvenSet b r` and
`L₁.card - (r - 1) * b ∈ A ∪ B`. -/
theorem involutionStretched_caseC1 {b r : ℕ} (A B : Set ℕ) (hb : 1 ≤ b) (hr : 2 ≤ r)
    {s : Finset ℕ} {P : OrderedSetPartition s} (hne : P.blocks ≠ [])
    (heven : (P.blocks.getLast hne).card ∈ stretchedEvenSet b r)
    (hrb : r * b ≤ (P.blocks.getLast hne).card)
    (hmem : (P.blocks.getLast hne).card - (r - 1) * b ∈ A ∪ B) :
    involutionStretched b r A B P = splitLastR b r P hb hr hne hrb := by
  have hncard : (P.blocks.getLast hne).card ≠ b := by
    have : 2 * b ≤ r * b := Nat.mul_le_mul_right b hr; omega
  rw [involutionStretched, dite_eq_right (not_not.mpr ⟨hb, hr⟩), dite_eq_right hne,
    dite_eq_right hncard, dite_eq_left ⟨heven, hrb, hmem⟩]
/-- Case C2 (`1`-split): `L₁.card ∈ stretchedOddSet b r`, `b < L₁.card`, `L₁.card - b ∈ A ∪ B`. -/
theorem involutionStretched_caseC2 {b r : ℕ} (A B : Set ℕ) (hb : 1 ≤ b) (hr : 2 ≤ r)
    {s : Finset ℕ} {P : OrderedSetPartition s} (hne : P.blocks ≠ [])
    (hodd : (P.blocks.getLast hne).card ∈ stretchedOddSet b r)
    (hcard : b < (P.blocks.getLast hne).card)
    (hmem : (P.blocks.getLast hne).card - b ∈ A ∪ B) :
    involutionStretched b r A B P = splitLastBlock b P hb hne hcard := by
  have hncard : (P.blocks.getLast hne).card ≠ b := by omega
  have hnC1 : ¬ ((P.blocks.getLast hne).card ∈ stretchedEvenSet b r ∧
      r * b ≤ (P.blocks.getLast hne).card ∧
      (P.blocks.getLast hne).card - (r - 1) * b ∈ A ∪ B) :=
    fun h ↦ Set.disjoint_left.mp (disjoint_stretchedOddSet_stretchedEvenSet hb hr) hodd h.1
  rw [involutionStretched, dite_eq_right (not_not.mpr ⟨hb, hr⟩), dite_eq_right hne,
    dite_eq_right hncard, dite_eq_right hnC1, dite_eq_left ⟨hodd, hcard, hmem⟩]
/-- Case D (large-block skip when neither Case C1 nor Case C2 applies). -/
theorem involutionStretched_caseD {b r : ℕ} (A B : Set ℕ) (hb : 1 ≤ b) (hr : 2 ≤ r)
    {s : Finset ℕ} {P : OrderedSetPartition s} (hne : P.blocks ≠ [])
    (hncard : (P.blocks.getLast hne).card ≠ b)
    (hnC1 : ¬ ((P.blocks.getLast hne).card ∈ stretchedEvenSet b r ∧
      r * b ≤ (P.blocks.getLast hne).card ∧
      (P.blocks.getLast hne).card - (r - 1) * b ∈ A ∪ B))
    (hnC2 : ¬ ((P.blocks.getLast hne).card ∈ stretchedOddSet b r ∧
      b < (P.blocks.getLast hne).card ∧ (P.blocks.getLast hne).card - b ∈ A ∪ B)) :
    let L₁ := P.blocks.getLast hne
    involutionStretched b r A B P = ((involutionStretched b r A B (P.dropLast hne)).snoc
      (P.nonempty_mem L₁ (List.getLast_mem hne)) Finset.sdiff_disjoint).cast
      (Finset.sdiff_union_of_subset (P.blocks_subset (List.getLast_mem hne))) := by
  intro L₁
  rw [involutionStretched, dite_eq_right (not_not.mpr ⟨hb, hr⟩), dite_eq_right hne,
    dite_eq_right hncard, dite_eq_right hnC1, dite_eq_right hnC2]
/-- Block-list form of Case D. -/
theorem blocks_involutionStretched_caseD {b r : ℕ} (A B : Set ℕ) (hb : 1 ≤ b) (hr : 2 ≤ r)
    {s : Finset ℕ} {P : OrderedSetPartition s} (hne : P.blocks ≠ [])
    (hncard : (P.blocks.getLast hne).card ≠ b)
    (hnC1 : ¬ ((P.blocks.getLast hne).card ∈ stretchedEvenSet b r ∧
      r * b ≤ (P.blocks.getLast hne).card ∧
      (P.blocks.getLast hne).card - (r - 1) * b ∈ A ∪ B))
    (hnC2 : ¬ ((P.blocks.getLast hne).card ∈ stretchedOddSet b r ∧
      b < (P.blocks.getLast hne).card ∧ (P.blocks.getLast hne).card - b ∈ A ∪ B)) :
    (involutionStretched b r A B P).blocks =
      (involutionStretched b r A B (P.dropLast hne)).blocks ++ [P.blocks.getLast hne] := by
  have h := involutionStretched_caseD A B hb hr hne hncard hnC1 hnC2; dsimp only at h; simp [h]
/-- Induction principle aligned with the cases of `involutionStretched` (`2 ≤ r`). -/
theorem involutionStretched_induct (b r : ℕ) (A B : Set ℕ) (hr : 2 ≤ r)
    {motive : ∀ s : Finset ℕ, OrderedSetPartition s → Prop}
    (nil : ∀ s (P : OrderedSetPartition s), P.blocks = [] → motive s P)
    (single : ∀ s (P : OrderedSetPartition s) (hne : P.blocks ≠ []),
      P.blocks.length = 1 → (P.blocks.getLast hne).card = b → motive s P)
    (caseA2 : ∀ s (P : OrderedSetPartition s) (h₂ : 2 ≤ P.blocks.length),
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = b →
      (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card ∈
        stretchedEvenSet b r →
      BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
        (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)) →
      (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card + b ∈ A ∪ B →
      motive s P)
    (caseA1 : ∀ s (P : OrderedSetPartition s) (h₂ : 2 ≤ P.blocks.length),
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = b →
      (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card ∈
        stretchedEvenSet b r →
      ¬ (BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
        (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)) ∧
        (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card + b ∈ A ∪ B) →
      motive _ (P.dropLast (P.blocks_ne_nil_of_two_le h₂)) → motive s P)
    (caseB2 : ∀ s (P : OrderedSetPartition s) (h₂ : 2 ≤ P.blocks.length),
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = b →
      (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card ∉
        stretchedEvenSet b r → (hG : CanRGroup b r P) →
      ((P.blocks.drop (P.blocks.length - r))[0]'(by
        have := hG.length_le; rw [List.length_drop]; omega)).card + (r - 1) * b ∈ A ∪ B →
      motive s P)
    (caseB3 : ∀ s (P : OrderedSetPartition s) (h₂ : 2 ≤ P.blocks.length),
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = b →
      (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card ∉
        stretchedEvenSet b r → (hG : CanRGroup b r P) →
      ((P.blocks.drop (P.blocks.length - r))[0]'(by
        have := hG.length_le; rw [List.length_drop]; omega)).card + (r - 1) * b ∉ A ∪ B →
      motive _ (dropLastR r P) → motive s P)
    (caseB_skip : ∀ s (P : OrderedSetPartition s) (h₂ : 2 ≤ P.blocks.length),
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = b →
      (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card ∉
        stretchedEvenSet b r → ¬ CanRGroup b r P →
      motive _ (P.dropLast (P.blocks_ne_nil_of_two_le h₂)) → motive s P)
    (caseC1 : ∀ s (P : OrderedSetPartition s) (hne : P.blocks ≠ []),
      (P.blocks.getLast hne).card ∈ stretchedEvenSet b r → r * b ≤ (P.blocks.getLast hne).card →
      (P.blocks.getLast hne).card - (r - 1) * b ∈ A ∪ B → motive s P)
    (caseC2 : ∀ s (P : OrderedSetPartition s) (hne : P.blocks ≠ []),
      (P.blocks.getLast hne).card ∈ stretchedOddSet b r → b < (P.blocks.getLast hne).card →
      (P.blocks.getLast hne).card - b ∈ A ∪ B → motive s P)
    (caseD : ∀ s (P : OrderedSetPartition s) (hne : P.blocks ≠ []),
      (P.blocks.getLast hne).card ≠ b →
      ¬ ((P.blocks.getLast hne).card ∈ stretchedEvenSet b r ∧
        r * b ≤ (P.blocks.getLast hne).card ∧
        (P.blocks.getLast hne).card - (r - 1) * b ∈ A ∪ B) →
      ¬ ((P.blocks.getLast hne).card ∈ stretchedOddSet b r ∧
        b < (P.blocks.getLast hne).card ∧ (P.blocks.getLast hne).card - b ∈ A ∪ B) →
      motive _ (P.dropLast hne) → motive s P)
    {s : Finset ℕ} (P : OrderedSetPartition s) : motive s P := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hne : P.blocks = []
    · exact nil s P hne
    · have hlt₁ : (s \ P.blocks.getLast hne).card < n := hn ▸ sdiff_card_lt
        (P.blocks_subset (List.getLast_mem hne)) (P.nonempty_mem _ (List.getLast_mem hne))
      by_cases hcard : (P.blocks.getLast hne).card = b
      · by_cases hlen : P.blocks.length = 1
        · exact single s P hne hlen hcard
        · have h₂ : 2 ≤ P.blocks.length := by have := List.length_pos_iff.mpr hne; omega
          have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
          by_cases heven : (P.blocks.dropLast.getLast hQne).card ∈ stretchedEvenSet b r
          · by_cases hA2 : BlockLt (P.blocks.dropLast.getLast hQne)
                (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)) ∧
                (P.blocks.dropLast.getLast hQne).card + b ∈ A ∪ B
            · exact caseA2 s P h₂ hcard heven hA2.1 hA2.2
            · exact caseA1 s P h₂ hcard heven hA2 (ih _ hlt₁ _ rfl)
          · by_cases hG : CanRGroup b r P
            · by_cases hB2 : ((P.blocks.drop (P.blocks.length - r))[0]'(by
                  have := hG.length_le; rw [List.length_drop]; omega)).card + (r - 1) * b ∈ A ∪ B
              · exact caseB2 s P h₂ hcard heven hG hB2
              · exact caseB3 s P h₂ hcard heven hG hB2
                  (ih _ (hn ▸ dropLastR_sdiff_card_lt P (by omega) hG.length_le) _ rfl)
            · exact caseB_skip s P h₂ hcard heven hG (ih _ hlt₁ _ rfl)
      · by_cases hC1 : (P.blocks.getLast hne).card ∈ stretchedEvenSet b r ∧
            r * b ≤ (P.blocks.getLast hne).card ∧
            (P.blocks.getLast hne).card - (r - 1) * b ∈ A ∪ B
        · exact caseC1 s P hne hC1.1 hC1.2.1 hC1.2.2
        · by_cases hC2 : (P.blocks.getLast hne).card ∈ stretchedOddSet b r ∧
              b < (P.blocks.getLast hne).card ∧ (P.blocks.getLast hne).card - b ∈ A ∪ B
          · exact caseC2 s P hne hC2.1 hC2.2.1 hC2.2.2
          · exact caseD s P hne hcard hC1 hC2 (ih _ hlt₁ _ rfl)

end StretchedInvolutionDef

/-! ### Word Invariance and Validity Preservation -/

section WordAndValidity

/-- Decomposition of `P.blocks.take (P.blocks.length - 2)` and `drop` when `2 ≤ P.blocks.length`.
-/
theorem drop_take_two_blocks {s : Finset ℕ} (P : OrderedSetPartition s)
    (h₂ : 2 ≤ P.blocks.length) :
    let hne := P.blocks_ne_nil_of_two_le h₂
    let hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    P.blocks.take (P.blocks.length - 2) = P.blocks.dropLast.dropLast ∧
      P.blocks.drop (P.blocks.length - 2) =
        [P.blocks.dropLast.getLast hQne, P.blocks.getLast hne] := by
  intro hne hQne
  set L₁ := P.blocks.getLast hne; set L₂ := P.blocks.dropLast.getLast hQne
  set pref := P.blocks.dropLast.dropLast
  have hblocks : P.blocks = pref ++ [L₂, L₁] := by
    calc P.blocks = P.blocks.dropLast ++ [L₁] := (List.dropLast_append_getLast hne).symm
      _ = (pref ++ [L₂]) ++ [L₁] := by rw [List.dropLast_append_getLast hQne]
      _ = pref ++ [L₂, L₁] := by simp
  have hk : P.blocks.length - 2 = pref.length := by rw [hblocks, List.length_append]; simp
  exact ⟨by rw [hk]; conv_lhs => rw [hblocks]; exact List.take_left,
    by rw [hk]; conv_lhs => rw [hblocks]; exact List.drop_left⟩
private lemma sortedUnderlying_dropLast_append {s : Finset ℕ}
    (P : OrderedSetPartition s) (hne : P.blocks ≠ []) :
    (P.dropLast hne).sortedUnderlying ++ (P.blocks.getLast hne).sort (· ≤ ·) =
      P.sortedUnderlying := by
  have h := congrArg OrderedSetPartition.sortedUnderlying (P.snoc_dropLast hne)
  rwa [OrderedSetPartition.sortedUnderlying_cast, OrderedSetPartition.sortedUnderlying_snoc] at h
private lemma sortedUnderlying_mergeLast_of_blockLt {s : Finset ℕ} (P : OrderedSetPartition s)
    (h₂ : 2 ≤ P.blocks.length)
    (hLt : BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂))) :
    (P.mergeLast h₂).sortedUnderlying = P.sortedUnderlying := by
  rw [← mergeLastR_two_eq_mergeLast P h₂]
  refine sortedUnderlying_mergeLastR 2 P (le_refl 2) h₂ ?_
  rw [(drop_take_two_blocks P h₂).2]; exact List.isChain_cons_cons.mpr ⟨hLt, .singleton _⟩

/-- `involutionStretched` preserves the sorted underlying word of every ordered set partition. -/
@[simp, grind =] theorem sortedUnderlying_involutionStretched (b r : ℕ) (A B : Set ℕ)
    {s : Finset ℕ} (P : OrderedSetPartition s) :
    (involutionStretched b r A B P).sortedUnderlying = P.sortedUnderlying := by
  by_cases hbr : ¬ (1 ≤ b ∧ 2 ≤ r)
  · rw [involutionStretched_of_not_valid b r A B hbr]
  · obtain ⟨hb, hr⟩ := not_not.mp hbr
    induction P using involutionStretched_induct b r A B hr with
    | nil s P hne => rw [involutionStretched_of_blocks_eq_nil b r A B hne]
    | single s P hne hlen hcard =>
      rw [involutionStretched_of_length_eq_one_card_eq A B hb hr hne hlen hcard]
    | caseA2 s P h₂ hcard heven hLt hmem =>
      rw [involutionStretched_caseA2 A B hb hr h₂ hcard heven hLt hmem,
        sortedUnderlying_mergeLast_of_blockLt P h₂ hLt]
    | caseA1 s P h₂ hcard heven hnot ih =>
      have h := involutionStretched_caseA1 A B hb hr h₂ hcard heven hnot; dsimp only at h
      rw [h, OrderedSetPartition.sortedUnderlying_cast, OrderedSetPartition.sortedUnderlying_snoc,
        ih, sortedUnderlying_dropLast_append P (P.blocks_ne_nil_of_two_le h₂)]
    | caseB2 s P h₂ hcard hneven hG hmem =>
      rw [involutionStretched_caseB2 A B hb hr h₂ hcard hneven hG hmem]
      obtain ⟨_, _, _, hch⟩ := (canRGroup_iff (by omega)).mp hG
      exact sortedUnderlying_mergeLastR r P hr hG.length_le hch
    | caseB3 s P h₂ hcard hneven hG hnmem ih =>
      rw [involutionStretched_caseB3 A B hb hr h₂ hcard hneven hG hnmem,
        OrderedSetPartition.sortedUnderlying_def, blocks_replacePrefixR, List.flatMap_append,
        ← OrderedSetPartition.sortedUnderlying_def, ih, OrderedSetPartition.sortedUnderlying_def,
        blocks_dropLastR, ← List.flatMap_append, List.take_append_drop,
        ← OrderedSetPartition.sortedUnderlying_def]
    | caseB_skip s P h₂ hcard hneven hnG ih =>
      have h := involutionStretched_caseB_skip A B hb hr h₂ hcard hneven hnG; dsimp only at h
      rw [h, OrderedSetPartition.sortedUnderlying_cast, OrderedSetPartition.sortedUnderlying_snoc,
        ih, sortedUnderlying_dropLast_append P (P.blocks_ne_nil_of_two_le h₂)]
    | caseC1 s P hne heven hrb hmem =>
      rw [involutionStretched_caseC1 A B hb hr hne heven hrb hmem, sortedUnderlying_splitLastR]
    | caseC2 s P hne hodd hcard hmem =>
      rw [involutionStretched_caseC2 A B hb hr hne hodd hcard hmem, sortedUnderlying_splitLastBlock]
    | caseD s P hne hncard hnC1 hnC2 ih =>
      have h := involutionStretched_caseD A B hb hr hne hncard hnC1 hnC2; dsimp only at h
      rw [h, OrderedSetPartition.sortedUnderlying_cast, OrderedSetPartition.sortedUnderlying_snoc,
        ih, sortedUnderlying_dropLast_append P hne]

/-- `involutionStretched` preserves the underlying permutation on `Finset.Icc 1 n`. -/
@[simp, grind =] theorem orderedSetPartitionUnderlyingPerm_involutionStretched
    (b r : ℕ) (A B : Set ℕ) {n : ℕ} (P : OrderedSetPartition (Finset.Icc 1 n)) :
    orderedSetPartitionUnderlyingPerm (involutionStretched b r A B P) =
      orderedSetPartitionUnderlyingPerm P :=
  orderedSetPartitionUnderlyingPerm_congr (sortedUnderlying_involutionStretched b r A B P)

/-- Dropping the last block preserves `validPartitions`. -/
theorem dropLast_mem_validPartitions {s : Finset ℕ} {A B : Set ℕ}
    {P : OrderedSetPartition s} (hP : P ∈ validPartitions s A B) (hne : P.blocks ≠ []) :
    P.dropLast hne ∈ validPartitions (s \ P.blocks.getLast hne) A B := by
  rw [mem_validPartitions_iff] at hP ⊢; exact fun C hC ↦ hP C (List.dropLast_subset _ hC)
/-- Dropping the last `r` blocks preserves `validPartitions`. -/
theorem dropLastR_mem_validPartitions {r : ℕ} {s : Finset ℕ} {A B : Set ℕ}
    {P : OrderedSetPartition s} (hP : P ∈ validPartitions s A B) :
    dropLastR r P ∈ validPartitions
      (s \ (P.blocks.drop (P.blocks.length - r)).foldr (· ∪ ·) (∅ : Finset ℕ)) A B := by
  rw [mem_validPartitions_iff] at hP ⊢
  exact fun C hC ↦ hP C (List.mem_of_mem_take (blocks_dropLastR r P ▸ hC))
private lemma snoc_cast_mem_validPartitions {s : Finset ℕ} {A B : Set ℕ}
    {P : OrderedSetPartition s} (hne : P.blocks ≠ [])
    {Q' : OrderedSetPartition (s \ P.blocks.getLast hne)}
    (hQ' : Q' ∈ validPartitions _ A B) (hL₁ : (P.blocks.getLast hne).card ∈ A ∪ B) :
    (Q'.snoc (P.nonempty_mem _ (List.getLast_mem hne)) Finset.sdiff_disjoint).cast
      (Finset.sdiff_union_of_subset (P.blocks_subset (List.getLast_mem hne))) ∈
      validPartitions s A B := by
  rw [cast_mem_validPartitions_iff, mem_validPartitions_iff]
  intro C hC; rcases List.mem_append.mp hC with hC | hC
  · exact mem_validPartitions_iff.mp hQ' C hC
  · rw [List.mem_singleton.mp hC]; exact hL₁

/-- When `b ∈ A ∪ B`, `involutionStretched b r A B` maps `validPartitions s A B` into itself. -/
theorem involutionStretched_mem_validPartitions {b r : ℕ} {A B : Set ℕ} (hbAB : b ∈ A ∪ B)
    {s : Finset ℕ} {P : OrderedSetPartition s} (hP : P ∈ validPartitions s A B) :
    involutionStretched b r A B P ∈ validPartitions s A B := by
  by_cases hbr : ¬ (1 ≤ b ∧ 2 ≤ r)
  · rwa [involutionStretched_of_not_valid b r A B hbr]
  · obtain ⟨hb, hr⟩ := not_not.mp hbr
    induction P using involutionStretched_induct b r A B hr with
    | nil s P hne => rwa [involutionStretched_of_blocks_eq_nil b r A B hne]
    | single s P hne hlen hcard =>
      rwa [involutionStretched_of_length_eq_one_card_eq A B hb hr hne hlen hcard]
    | caseA2 s P h₂ hcard heven hLt hmem =>
      rw [involutionStretched_caseA2 A B hb hr h₂ hcard heven hLt hmem, mem_validPartitions_iff]
      intro C hC; rw [P.blocks_mergeLast h₂, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC | rfl
      · exact mem_validPartitions_iff.mp hP C (List.dropLast_subset _ (List.dropLast_subset _ hC))
      · rw [Finset.card_union_of_disjoint (disjoint_of_blockLt hLt), hcard]; exact hmem
    | caseA1 s P h₂ hcard heven hnot ih =>
      have hne := P.blocks_ne_nil_of_two_le h₂
      have h := involutionStretched_caseA1 A B hb hr h₂ hcard heven hnot; dsimp only at h; rw [h]
      exact snoc_cast_mem_validPartitions hne (ih (dropLast_mem_validPartitions hP hne))
        (mem_validPartitions_iff.mp hP _ (List.getLast_mem hne))
    | caseB2 s P h₂ hcard hneven hG hmem =>
      rw [involutionStretched_caseB2 A B hb hr h₂ hcard hneven hG hmem, mem_validPartitions_iff]
      obtain ⟨hlenR, htail, _, hch⟩ := (canRGroup_iff (by omega)).mp hG
      intro C hC; rw [blocks_mergeLastR, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC | rfl
      · exact mem_validPartitions_iff.mp hP C (List.mem_of_mem_take hC)
      · have hcardU := card_getLast_blocks_mergeLastR b r P hr hlenR htail hch
        rw [getLast_blocks_mergeLastR] at hcardU; rw [hcardU]; exact hmem
    | caseB3 s P h₂ hcard hneven hG hnmem ih =>
      rw [involutionStretched_caseB3 A B hb hr h₂ hcard hneven hG hnmem, mem_validPartitions_iff]
      intro C hC; rw [blocks_replacePrefixR, List.mem_append] at hC
      exact hC.elim (mem_validPartitions_iff.mp (ih (dropLastR_mem_validPartitions hP)) C)
        fun h ↦ mem_validPartitions_iff.mp hP C (List.mem_of_mem_drop h)
    | caseB_skip s P h₂ hcard hneven hnG ih =>
      have hne := P.blocks_ne_nil_of_two_le h₂
      have h := involutionStretched_caseB_skip A B hb hr h₂ hcard hneven hnG
      dsimp only at h; rw [h]
      exact snoc_cast_mem_validPartitions hne (ih (dropLast_mem_validPartitions hP hne))
        (mem_validPartitions_iff.mp hP _ (List.getLast_mem hne))
    | caseC1 s P hne heven hrb hmem =>
      rw [involutionStretched_caseC1 A B hb hr hne heven hrb hmem, mem_validPartitions_iff]
      have ht := tail_blocks_splitLastR_props b r P hb hr hne hrb; dsimp only at ht
      set P' := splitLastR b r P hb hr hne hrb
      have hlen' : r ≤ P'.blocks.length := r_le_length_blocks_splitLastR b r P hb hr hne hrb
      have hsplit : P'.blocks.take (P'.blocks.length - r) ++
          P'.blocks.drop (P'.blocks.length - r) = P'.blocks := List.take_append_drop _ _
      intro C hC; rw [← hsplit, take_blocks_splitLastR, List.mem_append] at hC
      rcases hC with hC | hC
      · exact mem_validPartitions_iff.mp hP C (List.dropLast_subset _ hC)
      · have hne_t : P'.blocks.drop (P'.blocks.length - r) ≠ [] :=
          List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
        rw [← List.cons_head_tail hne_t, List.head_eq_getElem_zero, List.mem_cons] at hC
        rcases hC with rfl | hC
        · rw [ht.1]; exact hmem
        · rw [ht.2.1 C hC]; exact hbAB
    | caseC2 s P hne hodd hcard hmem =>
      rw [involutionStretched_caseC2 A B hb hr hne hodd hcard hmem, mem_validPartitions_iff]
      intro C hC
      rw [blocks_splitLastBlock, List.mem_append, List.mem_cons, List.mem_singleton] at hC
      rcases hC with hC | rfl | rfl
      · exact mem_validPartitions_iff.mp hP C (List.dropLast_subset _ hC)
      · rw [card_splitFinsetInit hcard.le]; exact hmem
      · rw [card_splitFinsetTop hcard.le]; exact hbAB
    | caseD s P hne hncard hnC1 hnC2 ih =>
      have h := involutionStretched_caseD A B hb hr hne hncard hnC1 hnC2; dsimp only at h; rw [h]
      exact snoc_cast_mem_validPartitions hne (ih (dropLast_mem_validPartitions hP hne))
        (mem_validPartitions_iff.mp hP _ (List.getLast_mem hne))

/-- Inside `A ∪ B`, membership in `B` is equivalent to membership in `stretchedEvenSet b r`. -/
theorem mem_B_iff_even_of_mem_AB {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {A B : Set ℕ} (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    {x : ℕ} (hx : x ∈ A ∪ B) : x ∈ B ↔ x ∈ stretchedEvenSet b r :=
  ⟨fun h ↦ hB h, fun hev ↦ hx.resolve_left fun hxA ↦
    Set.disjoint_left.mp (disjoint_stretchedOddSet_stretchedEvenSet hb hr) (hA hxA) hev⟩
/-- Elements of `stretchedOddSet b r` do not belong to `B`. -/
theorem notMem_B_of_mem_odd {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {B : Set ℕ} (hB : B ⊆ stretchedEvenSet b r) {x : ℕ} (hx : x ∈ stretchedOddSet b r) :
    x ∉ B := fun hxB ↦
  Set.disjoint_left.mp (disjoint_stretchedOddSet_stretchedEvenSet hb hr) hx (hB hxB)
/-- Adding `b` to an element of `stretchedEvenSet b r` yields an element of
`stretchedOddSet b r`. -/
theorem add_b_mem_stretchedOddSet {b r x : ℕ} (hx : x ∈ stretchedEvenSet b r) :
    x + b ∈ stretchedOddSet b r := by
  rcases mem_stretchedEvenSet_iff.mp hx with ⟨j, _, rfl⟩; exact ⟨j, by rw [add_mul, one_mul]⟩
/-- Adding `(r - 1) * b` to an element of `stretchedOddSet b r` yields an element of
`stretchedEvenSet b r`. -/
theorem add_rm1_b_mem_stretchedEvenSet {b r x : ℕ} (hr : 2 ≤ r)
    (hx : x ∈ stretchedOddSet b r) : x + (r - 1) * b ∈ stretchedEvenSet b r := by
  rcases mem_stretchedOddSet_iff.mp hx with ⟨j, rfl⟩
  refine ⟨j + 1, by omega, ?_⟩
  rw [← add_mul, add_assoc, add_comm 1 (r - 1), Nat.sub_add_cancel (by omega : 1 ≤ r), add_one_mul]
/-- Subtracting `(r - 1) * b` from an element of `stretchedEvenSet b r` yields an element of
`stretchedOddSet b r`. -/
theorem sub_rm1_b_mem_stretchedOddSet {b r x : ℕ} (hr : 2 ≤ r)
    (hx : x ∈ stretchedEvenSet b r) : x - (r - 1) * b ∈ stretchedOddSet b r := by
  rcases mem_stretchedEvenSet_iff.mp hx with ⟨j, hj, rfl⟩
  have hEq : j * r * b = ((j - 1) * r + 1) * b + (r - 1) * b := by
    rw [← add_mul, add_assoc, add_comm 1 (r - 1), Nat.sub_add_cancel (by omega : 1 ≤ r),
      ← add_one_mul, Nat.sub_add_cancel hj]
  exact ⟨j - 1, by rw [hEq, Nat.add_sub_cancel]⟩
/-- Subtracting `b` from an element `> b` of `stretchedOddSet b r` yields an element of
`stretchedEvenSet b r`. -/
theorem sub_b_mem_stretchedEvenSet {b r x : ℕ} (_hb : 1 ≤ b)
    (hx : x ∈ stretchedOddSet b r) (hgt : b < x) : x - b ∈ stretchedEvenSet b r := by
  rcases mem_stretchedOddSet_iff.mp hx with ⟨_ | j, rfl⟩
  · simp at hgt
  · exact ⟨j + 1, Nat.succ_pos j, by rw [add_mul, one_mul, Nat.add_sub_cancel]⟩

end WordAndValidity

end Papers.arxiv_2303_14057
