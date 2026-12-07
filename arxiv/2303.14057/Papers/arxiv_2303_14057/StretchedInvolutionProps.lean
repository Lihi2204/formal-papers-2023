module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Engbers, David Galvin, and Cliff Smyth (Clifford Smyth),
"Reciprocals of thinned exponential series", arXiv:2303.14057v2 (4-arxiv-submission-2.tex,
2023-03-24), https://arxiv.org/abs/2303.14057v2. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_14057.StretchedInvolution

/-!
# `(b, r)`-Stretched Involution: Involutivity and Sign-Reversal

Proof that `involutionStretched b r A B` (`1 ≤ b`, `2 ≤ r`) is an involution on
`validPartitions s A B` and reverses the parity of `negBlockCount B P` on every non-fixed
partition, following Section 4.2 of Engbers, Galvin, and Smyth, *"Reciprocals of thinned
exponential series"* ([arXiv:2303.14057v2](https://arxiv.org/abs/2303.14057v2),
`4-arxiv-submission-2.tex`), proved under standard Lean axioms.

## Main declarations & source correspondence (`4-arxiv-submission-2.tex`)
- **Sec. 4.2, `i_n` involutivity & sign-reversal (ll. 628–708; Cases A1, A2, B1–B5, C1, C2, D)**:
  `blockLt_congr`, `blocks_involutionStretched_of_not_blockLt`, `involutionStretched_involutive`,
  `negBlockCount_involutionStretched_eq_add_one_or_sub_one`,
  `even_negBlockCount_involutionStretched_iff`.
-/

public section
namespace Papers.arxiv_2303_14057
open Combinatorics

section StretchedInvolutionProperties

/-- Congruence lemma for `BlockLt`. -/
theorem blockLt_congr {C₁ C₂ D₁ D₂ : Finset ℕ} (hC : C₁ = C₂) (hD : D₁ = D₂) :
    BlockLt C₁ D₁ ↔ BlockLt C₂ D₂ := by subst hC hD; rfl
private lemma blockLt_getLast_iff_of_sortedUnderlying_eq {s₁ s₂ : Finset ℕ}
    {Q₁ : OrderedSetPartition s₁} {Q₂ : OrderedSetPartition s₂}
    (h₁ : Q₁.blocks ≠ []) (h₂ : Q₂.blocks ≠ [])
    (hsort : Q₁.sortedUnderlying = Q₂.sortedUnderlying) {C : Finset ℕ} (hC : C.Nonempty) :
    BlockLt (Q₁.blocks.getLast h₁) C ↔ BlockLt (Q₂.blocks.getLast h₂) C := by
  have hmax : (Q₁.blocks.getLast h₁).max' (Q₁.nonempty_mem _ (List.getLast_mem h₁)) =
      (Q₂.blocks.getLast h₂).max' (Q₂.nonempty_mem _ (List.getLast_mem h₂)) := by
    rw [← getLast_sortedUnderlying Q₁ h₁, ← getLast_sortedUnderlying Q₂ h₂]; simp [hsort]
  rw [blockLt_iff_max'_lt_min' (Q₁.nonempty_mem _ (List.getLast_mem h₁)) hC,
    blockLt_iff_max'_lt_min' (Q₂.nonempty_mem _ (List.getLast_mem h₂)) hC, hmax]
private lemma suffix_of_append_eq {α : Type*} {l₁ r₁ l₂ r₂ : List α}
    (h : l₁ ++ r₁ = l₂ ++ r₂) (hlen : r₁.length ≤ r₂.length) :
    r₁ = r₂.drop (r₂.length - r₁.length) := by
  have hlen_eq := congrArg List.length h
  rw [List.length_append, List.length_append] at hlen_eq
  have hk : l₁.length = l₂.length + (r₂.length - r₁.length) := by omega
  have hd := congrArg (List.drop l₁.length) h
  rw [List.drop_left, hk, List.drop_append,
    List.drop_eq_nil_of_le (Nat.le_add_right _ _)] at hd
  simpa using hd
private lemma isChain_drop {α : Type*} {R : α → α → Prop} :
    ∀ (k : ℕ) {l : List α}, l.IsChain R → (l.drop k).IsChain R
  | 0, _, h => h
  | _ + 1, [], _ => .nil
  | k + 1, [_], _ => by simp
  | k + 1, _ :: _ :: xs, h => isChain_drop k (List.isChain_cons_cons.mp h).2
private lemma isChain_append_of_getLast {α : Type*} {R : α → α → Prop} :
    ∀ {l₁ l₂ : List α} (h₁ : l₁ ≠ []),
      l₁.IsChain R → (l₁.getLast h₁ :: l₂).IsChain R → (l₁ ++ l₂).IsChain R
  | [_], _, _, _, h₂ => h₂
  | _ :: y :: xs, _, _, h₁, h₂ =>
    List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp h₁).1,
      isChain_append_of_getLast (List.cons_ne_nil y xs) (List.isChain_cons_cons.mp h₁).2 h₂⟩
private lemma canRGroupList_iff_exists {b r : ℕ} (hr : 1 ≤ r) {L : List (Finset ℕ)} :
    CanRGroupList b r L ↔ ∃ pref D rest, L = pref ++ D :: rest ∧ rest.length = r - 1 ∧
      (∀ M ∈ rest, M.card = b) ∧ D.card ∈ stretchedOddSet b r ∧ (D :: rest).IsChain BlockLt := by
  rw [canRGroupList_def]; constructor
  · rintro ⟨hlen, hmatch⟩
    have hne : L.drop (L.length - r) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
    rcases hd : L.drop (L.length - r) with _ | ⟨D, rest⟩
    · exact absurd hd hne
    · rw [hd] at hmatch
      have hdl : (D :: rest).length = r := by rw [← hd, List.length_drop]; omega
      exact ⟨L.take (L.length - r), D, rest, by rw [← hd, List.take_append_drop],
        by simp at hdl; omega, hmatch.1, hmatch.2.1, hmatch.2.2⟩
  · rintro ⟨pref, D, rest, rfl, hlen, hcard, hodd, hch⟩
    have hdr : (D :: rest).length = r := by simp [hlen]; omega
    have hk : (pref ++ D :: rest).length - r = pref.length := by
      rw [List.length_append, hdr, Nat.add_sub_cancel]
    refine ⟨by rw [List.length_append, hdr]; omega, ?_⟩
    rw [hk, List.drop_left]; exact ⟨hcard, hodd, hch⟩
private lemma not_canRGroupList_of_not_blockLt {b r : ℕ} (hr : 2 ≤ r)
    {pref : List (Finset ℕ)} {U V : Finset ℕ} {S : List (Finset ℕ)}
    (hS : S.length ≤ r - 2) (hnLt : ¬ BlockLt U V) :
    ¬ CanRGroupList b r (pref ++ (U :: V :: S)) := by
  rw [canRGroupList_iff_exists (by omega)]
  rintro ⟨pref₂, D, rest, hEq, hlen, _, _, hch⟩
  have hsuf := suffix_of_append_eq hEq
    (by simp; omega : (U :: V :: S).length ≤ (D :: rest).length)
  exact hnLt (List.isChain_cons_cons.mp (hsuf ▸ isChain_drop _ hch)).1
private lemma not_canRGroupList_of_card_ne {b r : ℕ} (hr : 2 ≤ r)
    {pref : List (Finset ℕ)} {U : Finset ℕ} {S : List (Finset ℕ)}
    (hS : S.length ≤ r - 2) (hne : U.card ≠ b) :
    ¬ CanRGroupList b r (pref ++ (U :: S)) := by
  rw [canRGroupList_iff_exists (by omega)]
  rintro ⟨pref₂, D, rest, hEq, hlen, hcard, _, _⟩
  have hEq' : pref ++ (U :: S) = (pref₂ ++ [D]) ++ rest := by simpa using hEq
  have hsuf := suffix_of_append_eq hEq' (by simp; omega : (U :: S).length ≤ rest.length)
  exact hne (hcard U (List.mem_of_mem_drop (hsuf ▸ List.mem_cons_self)))
private lemma not_canRGroupList_of_head_not_odd {b r : ℕ} (hr : 2 ≤ r)
    {pref : List (Finset ℕ)} {I : Finset ℕ} {rest' : List (Finset ℕ)}
    (hlen' : rest'.length = r - 1) (hnodd : I.card ∉ stretchedOddSet b r) :
    ¬ CanRGroupList b r (pref ++ (I :: rest')) := by
  rw [canRGroupList_iff_exists (by omega)]
  rintro ⟨pref₂, D, rest, hEq, hlen, _, hodd, _⟩
  have hsuf := suffix_of_append_eq hEq
    (by simp [hlen', hlen] : (I :: rest').length ≤ (D :: rest).length)
  rw [show (D :: rest).length - (I :: rest').length = 0 by simp [hlen', hlen],
    List.drop_zero] at hsuf
  exact hnodd ((List.cons.inj hsuf).1 ▸ hodd)
private lemma canRGroupList_append_of_canRGroup {b r : ℕ} (hr : 2 ≤ r) {s : Finset ℕ}
    {Q : OrderedSetPartition s} (hG : CanRGroup b r Q) (hQne : Q.blocks ≠ [])
    {S : List (Finset ℕ)} (hS1 : 1 ≤ S.length) (hS2 : S.length ≤ r - 2)
    (hScard : ∀ M ∈ S, M.card = b) (hSch : (Q.blocks.getLast hQne :: S).IsChain BlockLt) :
    CanRGroupList b r (Q.blocks ++ S) := by
  obtain ⟨pref, D, rest, hQeq, hlen, hrcard, _, hch⟩ :=
    (canRGroupList_iff_exists (by omega)).mp ((canRGroup_def b r Q).mp hG)
  set k := S.length - 1
  have hne_d : rest.drop k ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
  rcases hd : rest.drop k with _ | ⟨D', rest'⟩
  · exact absurd hd hne_d
  · have hrest_eq : rest = rest.take k ++ (D' :: rest') := by rw [← hd, List.take_append_drop]
    have hlen' : (D' :: rest').length = r - 1 - k := by rw [← hd, List.length_drop, hlen]
    have hQeq' : Q.blocks = (pref ++ D :: rest.take k) ++ (D' :: rest') := by
      conv_lhs => rw [hQeq, hrest_eq]
      simp [List.append_assoc]
    have hlast : Q.blocks.getLast hQne = (D' :: rest').getLast (List.cons_ne_nil _ _) := by
      have heq : Q.blocks = (pref ++ D :: rest.take k) ++ (D' :: rest') := hQeq'
      calc Q.blocks.getLast hQne
          = ((pref ++ D :: rest.take k) ++ (D' :: rest')).getLast (heq ▸ hQne) := by congr 1
        _ = (D' :: rest').getLast (List.cons_ne_nil D' rest') :=
            List.getLast_append_of_ne_nil _ (List.cons_ne_nil D' rest')
    have hch_d : (D' :: rest').IsChain BlockLt := by
      rw [← hd]; exact isChain_drop (k + 1) hch
    refine (canRGroupList_iff_exists (by omega)).mpr ⟨pref ++ D :: rest.take k, D', rest' ++ S,
      by rw [hQeq']; simp [List.append_assoc],
      by simp at hlen' ⊢; omega, fun M hM ↦ ?_, ?_,
      isChain_append_of_getLast (List.cons_ne_nil D' rest') hch_d (hlast ▸ hSch)⟩
    · exact (List.mem_append.mp hM).elim
        (fun h ↦ hrcard M (List.mem_of_mem_drop (hd ▸ List.mem_cons_of_mem D' h))) (hScard M)
    · have hDk : rest.take k ++ D' :: rest' = rest := by rw [← hd, List.take_append_drop]
      have hD'mem : D' ∈ rest := hDk ▸ List.mem_append_right _ List.mem_cons_self
      rw [hrcard D' hD'mem]; exact left_mem_stretchedOddSet b r

/-- Unified `b`-singleton skip when `¬ BlockLt L₂ L₁` (covers Case A1 and out-of-order B-skips). -/
theorem blocks_involutionStretched_of_not_blockLt {b r : ℕ} (A B : Set ℕ)
    (hb : 1 ≤ b) (hr : 2 ≤ r) {s : Finset ℕ} {P : OrderedSetPartition s}
    (h₂ : 2 ≤ P.blocks.length)
    (hcard : (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = b)
    (hnLt : ¬ BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂))) :
    (involutionStretched b r A B P).blocks =
      (involutionStretched b r A B (P.dropLast (P.blocks_ne_nil_of_two_le h₂))).blocks ++
        [P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)] := by
  by_cases heven :
      (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).card ∈
        stretchedEvenSet b r
  · exact blocks_involutionStretched_caseA1 A B hb hr h₂ hcard heven fun h ↦ hnLt h.1
  · refine blocks_involutionStretched_caseB_skip A B hb hr h₂ hcard heven fun hG ↦ ?_
    have hdt := (drop_take_two_blocks P h₂).2
    have hblocks : P.blocks = P.blocks.take (P.blocks.length - 2) ++
        [P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂),
          P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)] := by
      rw [← hdt, List.take_append_drop]
    have hGL : CanRGroupList b r P.blocks := (canRGroup_def b r P).mp hG
    rw [hblocks] at hGL
    exact not_canRGroupList_of_not_blockLt (S := []) hr (by simp) hnLt hGL

private lemma involutionStretched_odd_last_not_canRGroupList {b r : ℕ}
    (hb : 1 ≤ b) (hr : 2 ≤ r) {A B : Set ℕ}
    (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) {s : Finset ℕ} (Q : OrderedSetPartition s) :
    ∀ (_hQ : Q ∈ validPartitions s A B) (hQne : Q.blocks ≠ []) (S : List (Finset ℕ)),
      1 ≤ S.length → S.length ≤ r - 2 → (∀ M ∈ S, M.card = b) →
      (Q.blocks.getLast hQne :: S).IsChain BlockLt →
      (Q.blocks.getLast hQne).card ∈ stretchedOddSet b r →
      ¬ CanRGroupList b r (Q.blocks ++ S) →
      let Q' := involutionStretched b r A B Q
      ∃ hQ'ne : Q'.blocks ≠ [], (Q'.blocks.getLast hQ'ne).card ∈ stretchedOddSet b r ∧
        ¬ CanRGroupList b r (Q'.blocks ++ S) := by
  induction Q using involutionStretched_induct b r A B hr with
  | nil _ _ hnil => intro _ hQne; exact absurd hnil hQne
  | single s Q hne hlen hcard =>
    intro _ _ S _ _ _ _ hodd hnG
    simpa [involutionStretched_of_length_eq_one_card_eq A B hb hr hne hlen hcard, hne] using
      ⟨hodd, hnG⟩
  | caseA2 s Q h₂ hcard heven hLt hmem =>
    intro _ _ S _ hS2 _ _ _ _
    have hne' := Q.blocks_mergeLast_ne_nil h₂
    have hcardU : ((Q.mergeLast h₂).blocks.getLast hne').card =
        (Q.blocks.dropLast.getLast (Q.dropLast_blocks_ne_nil_of_two_le h₂)).card + b := by
      rw [Q.getLast_blocks_mergeLast h₂ hne',
        Finset.card_union_of_disjoint (disjoint_of_blockLt hLt), hcard]
    have hpos : 0 < (Q.blocks.dropLast.getLast (Q.dropLast_blocks_ne_nil_of_two_le h₂)).card :=
      Q.card_pos_of_mem_blocks (List.dropLast_subset _ (List.getLast_mem _))
    rw [involutionStretched_caseA2 A B hb hr h₂ hcard heven hLt hmem]
    refine ⟨hne', hcardU ▸ add_b_mem_stretchedOddSet heven, ?_⟩
    rw [← List.dropLast_append_getLast hne', List.append_assoc]
    exact not_canRGroupList_of_card_ne hr hS2 (by omega)
  | caseA1 s Q h₂ hcard heven hnot _ =>
    intro hQ _ S _ hS2 _ _ hodd _
    have hne := Q.blocks_ne_nil_of_two_le h₂; have hQne2 := Q.dropLast_blocks_ne_nil_of_two_le h₂
    have hM₂_ab := mem_validPartitions_iff.mp hQ _ (List.dropLast_subset _ (List.getLast_mem hQne2))
    have hnLt : ¬ BlockLt (Q.blocks.dropLast.getLast hQne2) (Q.blocks.getLast hne) :=
      fun hLt ↦ hnot ⟨hLt, (hOE _ hM₂_ab heven).2⟩
    have hbl := blocks_involutionStretched_caseA1 A B hb hr h₂ hcard heven hnot
    set R := Q.dropLast hne; set R' := involutionStretched b r A B R
    have hRne : R.blocks ≠ [] := blocks_dropLast_ne_nil h₂
    have hR'ne : R'.blocks ≠ [] := mt (blocks_involutionStretched_eq_nil_iff b r A B R).mp hRne
    have hnLt' : ¬ BlockLt (R'.blocks.getLast hR'ne) (Q.blocks.getLast hne) := by
      rwa [blockLt_getLast_iff_of_sortedUnderlying_eq hR'ne hRne
        (sortedUnderlying_involutionStretched b r A B R)
        (Q.nonempty_mem _ (List.getLast_mem hne))]
    refine ⟨by simp [hbl], by simpa [hbl] using hodd, ?_⟩
    rw [hbl, ← List.dropLast_append_getLast hR'ne]
    simpa [List.append_assoc] using not_canRGroupList_of_not_blockLt hr hS2 hnLt'
  | caseB2 _ Q _ _ _ hG _ =>
    intro _ hQne S hS1 hS2 hScard hSch _ hnGS
    exact absurd (canRGroupList_append_of_canRGroup hr hG hQne hS1 hS2 hScard hSch) hnGS
  | caseB3 _ Q _ _ _ hG _ _ =>
    intro _ hQne S hS1 hS2 hScard hSch _ hnGS
    exact absurd (canRGroupList_append_of_canRGroup hr hG hQne hS1 hS2 hScard hSch) hnGS
  | caseB_skip s Q h₂ hcard hneven hnG ih =>
    intro hQ _ S _ hS2 hScard hSch hodd hnGS
    have hne := Q.blocks_ne_nil_of_two_le h₂; have hQne2 := Q.dropLast_blocks_ne_nil_of_two_le h₂
    have hbl := blocks_involutionStretched_caseB_skip A B hb hr h₂ hcard hneven hnG
    set R := Q.dropLast hne; set R' := involutionStretched b r A B R
    have hRne : R.blocks ≠ [] := blocks_dropLast_ne_nil h₂
    have hR'ne : R'.blocks ≠ [] := mt (blocks_involutionStretched_eq_nil_iff b r A B R).mp hRne
    refine ⟨by simp [hbl], by simpa [hbl] using hodd, ?_⟩
    by_cases hLt : BlockLt (R.blocks.getLast hRne) (Q.blocks.getLast hne)
    · have hR_ab := mem_validPartitions_iff.mp hQ _
        (List.dropLast_subset _ (List.getLast_mem hQne2))
      have hR_odd : (R.blocks.getLast hRne).card ∈ stretchedOddSet b r := by
        have hEq : R.blocks.getLast hRne = Q.blocks.dropLast.getLast hQne2 := by simp [R]
        rw [hEq]; exact hR_ab.elim (fun h ↦ hA h) fun h ↦ absurd (hB h) hneven
      have hQS_eq : Q.blocks ++ S = R.blocks ++ (Q.blocks.getLast hne :: S) := by
        rw [OrderedSetPartition.blocks_dropLast]
        conv_lhs => rw [← List.dropLast_append_getLast hne]
        simp
      have hScard' : ∀ M ∈ Q.blocks.getLast hne :: S, M.card = b :=
        fun M hM ↦ (List.mem_cons.mp hM).elim (· ▸ hcard) (hScard M)
      have hSch' : (R.blocks.getLast hRne :: Q.blocks.getLast hne :: S).IsChain BlockLt :=
        List.isChain_cons_cons.mpr ⟨hLt, hSch⟩
      have hSlen_ne : (Q.blocks.getLast hne :: S).length ≠ r - 1 := fun hlen_eq ↦ hnGS <| by
        rw [hQS_eq, ← List.dropLast_append_getLast hRne, List.append_assoc]
        exact (canRGroupList_iff_exists (by omega)).mpr
          ⟨R.blocks.dropLast, R.blocks.getLast hRne, Q.blocks.getLast hne :: S,
            rfl, hlen_eq, hScard', hR_odd, hSch'⟩
      obtain ⟨_, _, hnG'⟩ := ih (dropLast_mem_validPartitions hQ hne) hRne
        (Q.blocks.getLast hne :: S) (by simp) (by simp at hSlen_ne ⊢; omega) hScard' hSch' hR_odd
        (hQS_eq ▸ hnGS)
      simpa [hbl, List.append_assoc] using hnG'
    · have hnLt' : ¬ BlockLt (R'.blocks.getLast hR'ne) (Q.blocks.getLast hne) := by
        rwa [blockLt_getLast_iff_of_sortedUnderlying_eq hR'ne hRne
          (sortedUnderlying_involutionStretched b r A B R)
          (Q.nonempty_mem _ (List.getLast_mem hne))]
      rw [hbl, ← List.dropLast_append_getLast hR'ne]
      simpa [List.append_assoc] using not_canRGroupList_of_not_blockLt hr hS2 hnLt'
  | caseC1 _ _ _ heven _ _ =>
    intro _ _ _ _ _ _ _ hodd _
    exact absurd heven (Set.disjoint_left.mp (disjoint_stretchedOddSet_stretchedEvenSet hb hr) hodd)
  | caseC2 s Q hne hodd hcard hmem =>
    intro _ _ S hS1 hS2 _ _ _ _
    rw [involutionStretched_caseC2 A B hb hr hne hodd hcard hmem]
    set P' := splitLastBlock b Q hb hne hcard
    have hsp := blocks_splitLastBlock b Q hb hne hcard
    have hne' : P'.blocks ≠ [] := by simp [P', hsp]
    have hlast' : (P'.blocks.getLast hne').card ∈ stretchedOddSet b r := by
      rw [show P'.blocks.getLast hne' = splitFinsetTop b (Q.blocks.getLast hne) by simp [P', hsp],
        card_splitFinsetTop hcard.le]
      exact left_mem_stretchedOddSet b r
    have hI_even : (splitFinsetInit b (Q.blocks.getLast hne)).card ∈ stretchedEvenSet b r := by
      rw [card_splitFinsetInit hcard.le]; exact sub_b_mem_stretchedEvenSet hb hodd hcard
    have hI_nodd : (splitFinsetInit b (Q.blocks.getLast hne)).card ∉ stretchedOddSet b r :=
      Set.disjoint_right.mp (disjoint_stretchedOddSet_stretchedEvenSet hb hr) hI_even
    have hT_card : (splitFinsetTop b (Q.blocks.getLast hne)).card = b :=
      card_splitFinsetTop hcard.le
    have hI_ne : (splitFinsetInit b (Q.blocks.getLast hne)).card ≠ b :=
      fun hEq ↦ hI_nodd (by rw [hEq]; exact left_mem_stretchedOddSet b r)
    refine ⟨hne', hlast', ?_⟩
    rw [hsp, show (Q.blocks.dropLast ++
        [splitFinsetInit b (Q.blocks.getLast hne), splitFinsetTop b (Q.blocks.getLast hne)]) ++ S =
        Q.blocks.dropLast ++ (splitFinsetInit b (Q.blocks.getLast hne) ::
          splitFinsetTop b (Q.blocks.getLast hne) :: S) by simp]
    by_cases hS_eq : S.length = r - 2
    · exact not_canRGroupList_of_head_not_odd hr (by simp [hS_eq]; omega) hI_nodd
    · exact not_canRGroupList_of_card_ne hr (by simp; omega) hI_ne
  | caseD s Q hne hncard hnC1 hnC2 _ =>
    intro _ _ S _ hS2 _ _ hodd _
    have hbl := blocks_involutionStretched_caseD A B hb hr hne hncard hnC1 hnC2
    refine ⟨by simp [hbl], by simpa [hbl] using hodd, ?_⟩
    simpa [hbl, List.append_assoc] using not_canRGroupList_of_card_ne hr hS2 hncard

private lemma involutive_b_skip_of_not_blockLt {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) {A B : Set ℕ}
    {s : Finset ℕ} {P : OrderedSetPartition s} (h₂ : 2 ≤ P.blocks.length)
    (hcard : (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = b)
    (hnLt : ¬ BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)))
    (ihQ : involutionStretched b r A B
      (involutionStretched b r A B (P.dropLast (P.blocks_ne_nil_of_two_le h₂))) =
      P.dropLast (P.blocks_ne_nil_of_two_le h₂)) :
    involutionStretched b r A B (involutionStretched b r A B P) = P := by
  have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := blocks_dropLast_ne_nil h₂
  set Q := P.dropLast hne; set Q' := involutionStretched b r A B Q
  set P' := involutionStretched b r A B P
  have hp' : P'.blocks = Q'.blocks ++ [P.blocks.getLast hne] :=
    blocks_involutionStretched_of_not_blockLt A B hb hr h₂ hcard hnLt
  have hQ'ne : Q'.blocks ≠ [] := mt (blocks_involutionStretched_eq_nil_iff b r A B Q).mp hQne
  have h₂' : 2 ≤ P'.blocks.length := by have := List.length_pos_iff.mpr hQ'ne; simp [hp']; omega
  have hne' := P'.blocks_ne_nil_of_two_le h₂'
  have hQne' := P'.dropLast_blocks_ne_nil_of_two_le h₂'
  have hlast₁ : P'.blocks.getLast hne' = P.blocks.getLast hne := by simp [hp']
  have hlast₂ : P'.blocks.dropLast.getLast hQne' = Q'.blocks.getLast hQ'ne := by simp [hp']
  have hnLt' : ¬ BlockLt (P'.blocks.dropLast.getLast hQne') (P'.blocks.getLast hne') := by
    rw [blockLt_congr hlast₂ hlast₁, blockLt_getLast_iff_of_sortedUnderlying_eq hQ'ne hQne
      (sortedUnderlying_involutionStretched b r A B Q) (P.nonempty_mem _ (List.getLast_mem hne))]
    simpa [Q] using hnLt
  have hdl : P'.dropLast hne' = Q'.cast (by rw [hlast₁]) := by ext1; simp [hp']
  ext1; rw [blocks_involutionStretched_of_not_blockLt A B hb hr h₂' (hlast₁ ▸ hcard) hnLt', hdl,
    involutionStretched_cast, OrderedSetPartition.blocks_cast, ihQ, hlast₁]
  exact List.dropLast_append_getLast hne

/-- Under stretched odd-endedness (`1 ≤ b`, `2 ≤ r`, `A ⊆ stretchedOddSet b r`,
`B ⊆ stretchedEvenSet b r`, `IsStretchedOddEnded b r A B`), `involutionStretched b r A B` is an
involution on `validPartitions s A B`. -/
theorem involutionStretched_involutive {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) {A B : Set ℕ}
    (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) {s : Finset ℕ} {P : OrderedSetPartition s}
    (hP : P ∈ validPartitions s A B) :
    involutionStretched b r A B (involutionStretched b r A B P) = P := by
  induction P using involutionStretched_induct b r A B hr with
  | nil s P hne =>
    rw [involutionStretched_of_blocks_eq_nil b r A B hne,
      involutionStretched_of_blocks_eq_nil b r A B hne]
  | single s P hne hlen hcard =>
    rw [involutionStretched_of_length_eq_one_card_eq A B hb hr hne hlen hcard,
      involutionStretched_of_length_eq_one_card_eq A B hb hr hne hlen hcard]
  | caseA2 s P h₂ hcard heven hLt hmem =>
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    rw [involutionStretched_caseA2 A B hb hr h₂ hcard heven hLt hmem]
    have hne' := P.blocks_mergeLast_ne_nil h₂
    have hcardU : ((P.mergeLast h₂).blocks.getLast hne').card =
        (P.blocks.dropLast.getLast hQne).card + b := by
      rw [P.getLast_blocks_mergeLast h₂ hne',
        Finset.card_union_of_disjoint (disjoint_of_blockLt hLt), hcard]
    have hpos := P.card_pos_of_mem_blocks (List.dropLast_subset _ (List.getLast_mem hQne))
    have hmem' : ((P.mergeLast h₂).blocks.getLast hne').card - b ∈ A ∪ B := by
      rw [hcardU, Nat.add_sub_cancel]
      exact mem_validPartitions_iff.mp hP _ (List.dropLast_subset _ (List.getLast_mem hQne))
    rw [involutionStretched_caseC2 A B hb hr hne' (hcardU ▸ add_b_mem_stretchedOddSet heven)
      (by omega) hmem']
    exact splitLastBlock_mergeLast P hb h₂ hcard hLt hne' _
  | caseA1 s P h₂ hcard heven hnot ih =>
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    have hL₂_ab := mem_validPartitions_iff.mp hP _ (List.dropLast_subset _ (List.getLast_mem hQne))
    exact involutive_b_skip_of_not_blockLt hb hr h₂ hcard
      (fun hLt ↦ hnot ⟨hLt, (hOE _ hL₂_ab heven).2⟩) (ih (dropLast_mem_validPartitions hP hne))
  | caseB2 s P h₂ hcard hneven hG hmem =>
    rw [involutionStretched_caseB2 A B hb hr h₂ hcard hneven hG hmem]
    obtain ⟨hlenR, htail, hDodd, hch⟩ := (canRGroup_iff (by omega)).mp hG
    have hne' := blocks_mergeLastR_ne_nil r P hr hlenR
    have hcardU := card_getLast_blocks_mergeLastR b r P hr hlenR htail hch hne'
    have hDge := le_of_mem_stretchedOddSet hDodd
    have hrb' : r * b ≤ ((mergeLastR r P hr hlenR).blocks.getLast hne').card := by
      rw [hcardU]; calc r * b = (1 + (r - 1)) * b := by rw [Nat.add_sub_of_le (by omega)]
        _ = b + (r - 1) * b := by rw [add_mul, one_mul]
        _ ≤ _ + (r - 1) * b := Nat.add_le_add_right hDge _
    have hmem' : ((mergeLastR r P hr hlenR).blocks.getLast hne').card - (r - 1) * b ∈ A ∪ B := by
      rw [hcardU, Nat.add_sub_cancel]
      exact mem_validPartitions_iff.mp hP _ (List.mem_of_mem_drop (List.getElem_mem _))
    rw [involutionStretched_caseC1 A B hb hr hne'
      (hcardU ▸ add_rm1_b_mem_stretchedEvenSet hr hDodd) hrb' hmem']
    exact splitLastR_mergeLastR b r P hb hr hlenR hDge htail hch hne' hrb'
  | caseB3 s P h₂ hcard hneven hG hnmem ih =>
    set P' := involutionStretched b r A B P
    have hb3 := involutionStretched_caseB3 A B hb hr h₂ hcard hneven hG hnmem
    have hp' : P'.blocks =
        (involutionStretched b r A B (dropLastR r P)).blocks ++
          P.blocks.drop (P.blocks.length - r) := by
      rw [show P' = _ from hb3, blocks_replacePrefixR]
    have hlenR := hG.length_le
    have htr_len : (P.blocks.drop (P.blocks.length - r)).length = r := by
      rw [List.length_drop]; omega
    have hlenR' : r ≤ P'.blocks.length := by rw [hp', List.length_append, htr_len]; omega
    have h₂' : 2 ≤ P'.blocks.length := by omega
    have hdrop' : P'.blocks.drop (P'.blocks.length - r) = P.blocks.drop (P.blocks.length - r) := by
      rw [hp', List.length_append, htr_len, Nat.add_sub_cancel, List.drop_left]
    have hG' : CanRGroup b r P' := by
      obtain ⟨_, htail, hDodd, hch⟩ := (canRGroup_iff (by omega)).mp hG
      refine (canRGroup_iff (by omega)).mpr ⟨hlenR', ?_⟩
      dsimp only
      refine ⟨by rwa [hdrop'], ?_, by rwa [hdrop']⟩
      have hhd : (P'.blocks.drop (P'.blocks.length - r))[0]'(by
          rw [List.length_drop]; omega) =
          (P.blocks.drop (P.blocks.length - r))[0]'(by rw [List.length_drop]; omega) := by
        simp [hdrop']
      rwa [hhd]
    have hne := P.blocks_ne_nil_of_two_le h₂; have hne' := P'.blocks_ne_nil_of_two_le h₂'
    have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    have hQne' := P'.dropLast_blocks_ne_nil_of_two_le h₂'
    have hne_tr : P.blocks.drop (P.blocks.length - r) ≠ [] :=
      List.ne_nil_of_length_pos (by omega)
    have hne_trdl : (P.blocks.drop (P.blocks.length - r)).dropLast ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_dropLast, htr_len]; omega)
    have hP_split : P.blocks.take (P.blocks.length - r) ++ P.blocks.drop (P.blocks.length - r) =
        P.blocks := List.take_append_drop _ _
    have hlast₁ : P'.blocks.getLast hne' = P.blocks.getLast hne := by
      have h1 : P'.blocks.getLast hne' = (P.blocks.drop (P.blocks.length - r)).getLast hne_tr := by
        rw [show P'.blocks.getLast hne' = ((involutionStretched b r A B (dropLastR r P)).blocks ++
            P.blocks.drop (P.blocks.length - r)).getLast (hp' ▸ hne') from by congr 1]
        exact List.getLast_append_of_ne_nil _ hne_tr
      have h2 : P.blocks.getLast hne = (P.blocks.drop (P.blocks.length - r)).getLast hne_tr := by
        rw [show P.blocks.getLast hne = (P.blocks.take (P.blocks.length - r) ++
            P.blocks.drop (P.blocks.length - r)).getLast (hP_split.symm ▸ hne) from by
              congr 1; exact hP_split.symm]
        exact List.getLast_append_of_ne_nil _ hne_tr
      exact h1.trans h2.symm
    have hlast₂ : P'.blocks.dropLast.getLast hQne' = P.blocks.dropLast.getLast hQne := by
      have hdl1 : P'.blocks.dropLast = (involutionStretched b r A B (dropLastR r P)).blocks ++
          (P.blocks.drop (P.blocks.length - r)).dropLast := by
        rw [hp', List.dropLast_append_of_ne_nil hne_tr]
      have hdl2 : P.blocks.dropLast = P.blocks.take (P.blocks.length - r) ++
          (P.blocks.drop (P.blocks.length - r)).dropLast := by
        conv_lhs => rw [← hP_split]
        exact List.dropLast_append_of_ne_nil hne_tr
      have g1 : P'.blocks.dropLast.getLast hQne' =
          (P.blocks.drop (P.blocks.length - r)).dropLast.getLast hne_trdl := by
        rw [show P'.blocks.dropLast.getLast hQne' =
            ((involutionStretched b r A B (dropLastR r P)).blocks ++
              (P.blocks.drop (P.blocks.length - r)).dropLast).getLast (hdl1 ▸ hQne') from by
              congr 1]
        exact List.getLast_append_of_ne_nil _ hne_trdl
      have g2 : P.blocks.dropLast.getLast hQne =
          (P.blocks.drop (P.blocks.length - r)).dropLast.getLast hne_trdl := by
        rw [show P.blocks.dropLast.getLast hQne =
            (P.blocks.take (P.blocks.length - r) ++
              (P.blocks.drop (P.blocks.length - r)).dropLast).getLast (hdl2 ▸ hQne) from by
              congr 1]
        exact List.getLast_append_of_ne_nil _ hne_trdl
      exact g1.trans g2.symm
    have hdr_cast : dropLastR r P' =
        (involutionStretched b r A B (dropLastR r P)).cast (by rw [hdrop']) := by
      ext1; rw [blocks_dropLastR, OrderedSetPartition.blocks_cast, hp', List.length_append,
        htr_len, Nat.add_sub_cancel, List.take_left]
    have hhead_eq : ((P'.blocks.drop (P'.blocks.length - r))[0]'(by
        rw [List.length_drop]; omega)) =
        (P.blocks.drop (P.blocks.length - r))[0]'(by rw [List.length_drop]; omega) := by
      simp [hdrop']
    have hnmem' : ((P'.blocks.drop (P'.blocks.length - r))[0]'(by
        rw [List.length_drop]; omega)).card + (r - 1) * b ∉ A ∪ B := by
      rw [hhead_eq]; exact hnmem
    ext1
    rw [involutionStretched_caseB3 A B hb hr h₂' (hlast₁ ▸ hcard) (hlast₂ ▸ hneven) hG' hnmem',
      blocks_replacePrefixR, hdr_cast, involutionStretched_cast, OrderedSetPartition.blocks_cast,
      ih (dropLastR_mem_validPartitions hP), hdrop', blocks_dropLastR, List.take_append_drop]
  | caseB_skip s P h₂ hcard hneven hnG ih =>
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    have hQne₁ := blocks_dropLast_ne_nil h₂
    by_cases hLt : BlockLt (P.blocks.dropLast.getLast hQne) (P.blocks.getLast hne)
    · have hL₂_ab :=
        mem_validPartitions_iff.mp hP _ (List.dropLast_subset _ (List.getLast_mem hQne))
      have hL₂_odd : ((P.dropLast hne).blocks.getLast hQne₁).card ∈ stretchedOddSet b r := by
        rw [show ((P.dropLast hne).blocks.getLast hQne₁).card =
          (P.blocks.dropLast.getLast hQne).card by simp]
        exact hL₂_ab.elim (fun h ↦ hA h) fun h ↦ absurd (hB h) hneven
      have hQS : (P.dropLast hne).blocks ++ [P.blocks.getLast hne] = P.blocks :=
        List.dropLast_append_getLast hne
      have hr3 : 3 ≤ r := by
        by_contra hr2; have hreq : r = 2 := by omega
        subst hreq
        have hP2 : P.blocks = P.blocks.dropLast.dropLast ++
            [P.blocks.dropLast.getLast hQne, P.blocks.getLast hne] := by
          calc P.blocks = P.blocks.dropLast ++ [P.blocks.getLast hne] :=
                (List.dropLast_append_getLast hne).symm
            _ = (P.blocks.dropLast.dropLast ++ [P.blocks.dropLast.getLast hQne]) ++
                [P.blocks.getLast hne] := by rw [List.dropLast_append_getLast hQne]
            _ = _ := by simp
        exact hnG ((canRGroup_def b 2 P).mpr ((canRGroupList_iff_exists (by omega)).mpr
          ⟨P.blocks.dropLast.dropLast, P.blocks.dropLast.getLast hQne, [P.blocks.getLast hne],
            hP2, rfl, fun M hM ↦ List.mem_singleton.mp hM ▸ hcard,
            by simpa using hL₂_odd, List.isChain_cons_cons.mpr ⟨hLt, .singleton _⟩⟩))
      have hLt₁ : BlockLt ((P.dropLast hne).blocks.getLast hQne₁) (P.blocks.getLast hne) := by
        simpa using hLt
      obtain ⟨hQ'ne, hQ'odd, hnG'⟩ := involutionStretched_odd_last_not_canRGroupList hb hr hA hB
        hOE (P.dropLast hne) (dropLast_mem_validPartitions hP hne) hQne₁ [P.blocks.getLast hne]
        (by simp) (by simp; omega) (fun M hM ↦ List.mem_singleton.mp hM ▸ hcard)
        (List.isChain_cons_cons.mpr ⟨hLt₁, .singleton _⟩) hL₂_odd
        (fun h ↦ hnG ((canRGroup_def b r P).mpr (hQS ▸ h)))
      set Q' := involutionStretched b r A B (P.dropLast hne)
      set P' := involutionStretched b r A B P
      have hp' : P'.blocks = Q'.blocks ++ [P.blocks.getLast hne] :=
        blocks_involutionStretched_caseB_skip A B hb hr h₂ hcard hneven hnG
      have h₂' : 2 ≤ P'.blocks.length := by have := List.length_pos_iff.mpr hQ'ne; simp [hp']; omega
      have hne' := P'.blocks_ne_nil_of_two_le h₂'
      have hQne' := P'.dropLast_blocks_ne_nil_of_two_le h₂'
      have hlast₁ : P'.blocks.getLast hne' = P.blocks.getLast hne := by simp [hp']
      have hlast₂ : P'.blocks.dropLast.getLast hQne' = Q'.blocks.getLast hQ'ne := by simp [hp']
      have hneven' : (P'.blocks.dropLast.getLast hQne').card ∉ stretchedEvenSet b r :=
        hlast₂ ▸ Set.disjoint_left.mp (disjoint_stretchedOddSet_stretchedEvenSet hb hr) hQ'odd
      have hnG_P' : ¬ CanRGroup b r P' := by rw [canRGroup_def, hp']; exact hnG'
      have hdl : P'.dropLast hne' = Q'.cast (by rw [hlast₁]) := by ext1; simp [hp']
      ext1; rw [blocks_involutionStretched_caseB_skip A B hb hr h₂' (hlast₁ ▸ hcard) hneven' hnG_P',
        hdl, involutionStretched_cast, OrderedSetPartition.blocks_cast,
        ih (dropLast_mem_validPartitions hP hne), hlast₁]
      exact List.dropLast_append_getLast hne
    · exact involutive_b_skip_of_not_blockLt hb hr h₂ hcard hLt
        (ih (dropLast_mem_validPartitions hP hne))
  | caseC1 s P hne heven hrb hmem =>
    rw [involutionStretched_caseC1 A B hb hr hne heven hrb hmem]
    set P' := splitLastR b r P hb hr hne hrb
    have hlenR' : r ≤ P'.blocks.length := r_le_length_blocks_splitLastR b r P hb hr hne hrb
    have h₂' : 2 ≤ P'.blocks.length := by omega
    have hne' := P'.blocks_ne_nil_of_two_le h₂'
    have hQne' := P'.dropLast_blocks_ne_nil_of_two_le h₂'
    have ht := tail_blocks_splitLastR_props b r P hb hr hne hrb; dsimp only at ht
    set tailR' := P'.blocks.drop (P'.blocks.length - r)
    have htr_len : tailR'.length = r := by dsimp [tailR']; rw [List.length_drop]; omega
    have hne_tr : tailR' ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hcons : tailR' = tailR'[0]'(by omega) :: tailR'.tail :=
      (List.head_eq_getElem_zero hne_tr ▸ List.cons_head_tail hne_tr).symm
    have htail_ne : tailR'.tail ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_tail, htr_len]; omega)
    have hDodd : (tailR'[0]'(by omega)).card ∈ stretchedOddSet b r := by
      rw [ht.1]; exact sub_rm1_b_mem_stretchedOddSet hr heven
    have hG' : CanRGroup b r P' :=
      (canRGroup_iff (by omega)).mpr ⟨hlenR', ht.2.1, hDodd, ht.2.2.1⟩
    have hcard₁' : (P'.blocks.getLast hne').card = b := by
      have hgl : P'.blocks.getLast hne' = tailR'.getLast hne_tr := by
        have hP'sp : P'.blocks.take (P'.blocks.length - r) ++ tailR' = P'.blocks :=
          List.take_append_drop _ _
        rw [show P'.blocks.getLast hne' =
            (P'.blocks.take (P'.blocks.length - r) ++ tailR').getLast (hP'sp.symm ▸ hne') from by
              congr 1; exact hP'sp.symm]
        exact List.getLast_append_of_ne_nil _ hne_tr
      have hgl_t : tailR'.getLast hne_tr = tailR'.tail.getLast htail_ne := by
        rw [show tailR'.getLast hne_tr = (tailR'[0] :: tailR'.tail).getLast (hcons ▸ hne_tr) from by
          congr 1]
        exact List.getLast_cons htail_ne
      rw [hgl, hgl_t]; exact ht.2.1 _ (List.getLast_mem htail_ne)
    have hneven' : (P'.blocks.dropLast.getLast hQne').card ∉ stretchedEvenSet b r := by
      have hne_trdl : tailR'.dropLast ≠ [] :=
        List.ne_nil_of_length_pos (by rw [List.length_dropLast, htr_len]; omega)
      have hdl : P'.blocks.dropLast = P'.blocks.take (P'.blocks.length - r) ++ tailR'.dropLast := by
        conv_lhs => rw [← List.take_append_drop (P'.blocks.length - r) P'.blocks]
        exact List.dropLast_append_of_ne_nil hne_tr
      have hgl2 : P'.blocks.dropLast.getLast hQne' = tailR'.dropLast.getLast hne_trdl := by
        rw [show P'.blocks.dropLast.getLast hQne' =
            (P'.blocks.take (P'.blocks.length - r) ++ tailR'.dropLast).getLast (hdl ▸ hQne')
          from by congr 1]
        exact List.getLast_append_of_ne_nil _ hne_trdl
      have hmem_tr : tailR'.dropLast.getLast hne_trdl ∈ tailR' :=
        List.dropLast_subset _ (List.getLast_mem hne_trdl)
      have hodd2 : (tailR'.dropLast.getLast hne_trdl).card ∈ stretchedOddSet b r := by
        have hmem_c : tailR'.dropLast.getLast hne_trdl ∈ tailR'[0]'(by omega) :: tailR'.tail :=
          hcons ▸ hmem_tr
        exact (List.mem_cons.mp hmem_c).elim (· ▸ hDodd)
          fun h ↦ ht.2.1 _ h ▸ left_mem_stretchedOddSet b r
      exact hgl2 ▸ Set.disjoint_left.mp (disjoint_stretchedOddSet_stretchedEvenSet hb hr) hodd2
    have hmem' : (tailR'[0]'(by omega)).card + (r - 1) * b ∈ A ∪ B := by
      rw [ht.1, Nat.sub_add_cancel (sub_one_mul_lt_of_le_mul hb hr hrb).le]
      exact mem_validPartitions_iff.mp hP _ (List.getLast_mem hne)
    rw [involutionStretched_caseB2 A B hb hr h₂' hcard₁' hneven' hG' hmem']
    exact mergeLastR_splitLastR b r P hb hr hne hrb _
  | caseC2 s P hne hodd hcard hmem =>
    rw [involutionStretched_caseC2 A B hb hr hne hodd hcard hmem]
    set P' := splitLastBlock b P hb hne hcard
    have h₂' := two_le_length_blocks_splitLastBlock b P hb hne hcard
    have hne' := P'.blocks_ne_nil_of_two_le h₂'
    have hQne' := P'.dropLast_blocks_ne_nil_of_two_le h₂'
    have hsp := blocks_splitLastBlock b P hb hne hcard
    set I := splitFinsetInit b (P.blocks.getLast hne)
    set T := splitFinsetTop b (P.blocks.getLast hne)
    have hdl : P'.blocks.dropLast = P.blocks.dropLast ++ [I] := by
      rw [hsp, show P.blocks.dropLast ++ [I, T] = (P.blocks.dropLast ++ [I]) ++ [T] by simp,
        List.dropLast_concat]
    have hlast₁ : P'.blocks.getLast hne' = T := by simp [P', hsp, T]
    have hlast₂ : P'.blocks.dropLast.getLast hQne' = I := by simp [hdl]
    have hcard₁' : (P'.blocks.getLast hne').card = b := by
      rw [hlast₁]; exact card_splitFinsetTop hcard.le
    have heven' : (P'.blocks.dropLast.getLast hQne').card ∈ stretchedEvenSet b r := by
      rw [hlast₂, card_splitFinsetInit hcard.le]; exact sub_b_mem_stretchedEvenSet hb hodd hcard
    have hLt' : BlockLt (P'.blocks.dropLast.getLast hQne') (P'.blocks.getLast hne') := by
      rw [blockLt_congr hlast₂ hlast₁]; exact blockLt_splitFinsetInit_splitFinsetTop b _
    have hmem' : (P'.blocks.dropLast.getLast hQne').card + b ∈ A ∪ B := by
      rw [hlast₂, card_splitFinsetInit hcard.le, Nat.sub_add_cancel hcard.le]
      exact mem_validPartitions_iff.mp hP _ (List.getLast_mem hne)
    rw [involutionStretched_caseA2 A B hb hr h₂' hcard₁' heven' hLt' hmem']
    exact mergeLast_splitLastBlock b P hb hne hcard h₂'
  | caseD s P hne hncard hnC1 hnC2 ih =>
    set Q' := involutionStretched b r A B (P.dropLast hne)
    set P' := involutionStretched b r A B P
    have hp' : P'.blocks = Q'.blocks ++ [P.blocks.getLast hne] :=
      blocks_involutionStretched_caseD A B hb hr hne hncard hnC1 hnC2
    have hne' : P'.blocks ≠ [] := by simp [hp']
    have hlast₁ : P'.blocks.getLast hne' = P.blocks.getLast hne := by simp [hp']
    have hdl : P'.dropLast hne' = Q'.cast (by rw [hlast₁]) := by ext1; simp [hp']
    ext1; rw [blocks_involutionStretched_caseD A B hb hr hne' (hlast₁ ▸ hncard)
      (hlast₁ ▸ hnC1) (hlast₁ ▸ hnC2), hdl, involutionStretched_cast,
      OrderedSetPartition.blocks_cast, ih (dropLast_mem_validPartitions hP hne), hlast₁]
    exact List.dropLast_append_getLast hne

private noncomputable def listNegCount (B : Set ℕ) (L : List (Finset ℕ)) : ℕ := by
  classical exact (L.filter fun C ↦ C.card ∈ B).length
private lemma negBlockCount_eq_listNegCount (B : Set ℕ) {s : Finset ℕ}
    (P : OrderedSetPartition s) : negBlockCount B P = listNegCount B P.blocks := by rfl
private lemma listNegCount_append (B : Set ℕ) (l₁ l₂ : List (Finset ℕ)) :
    listNegCount B (l₁ ++ l₂) = listNegCount B l₁ + listNegCount B l₂ := by
  classical simp [listNegCount, List.filter_append]
private lemma listNegCount_singleton_of_mem {B : Set ℕ} {C : Finset ℕ} (h : C.card ∈ B) :
    listNegCount B [C] = 1 := by classical simp [listNegCount, h]
private lemma listNegCount_singleton_of_notMem {B : Set ℕ} {C : Finset ℕ} (h : C.card ∉ B) :
    listNegCount B [C] = 0 := by classical simp [listNegCount, h]
private lemma listNegCount_eq_zero {B : Set ℕ} {L : List (Finset ℕ)}
    (h : ∀ C ∈ L, C.card ∉ B) : listNegCount B L = 0 := by
  classical rw [listNegCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]; simpa using h
private lemma negBlockCount_snoc_step {b r : ℕ} {A B : Set ℕ} {s : Finset ℕ}
    {P : OrderedSetPartition s} (hne : P.blocks ≠ [])
    (hEq : involutionStretched b r A B P =
      ((involutionStretched b r A B (P.dropLast hne)).snoc
        (P.nonempty_mem _ (List.getLast_mem hne)) Finset.sdiff_disjoint).cast
        (Finset.sdiff_union_of_subset (P.blocks_subset (List.getLast_mem hne))))
    (hmove : involutionStretched b r A B P ≠ P)
    (ih : involutionStretched b r A B (P.dropLast hne) ≠ P.dropLast hne →
      negBlockCount B (involutionStretched b r A B (P.dropLast hne)) =
        negBlockCount B (P.dropLast hne) + 1 ∨
      negBlockCount B (P.dropLast hne) =
        negBlockCount B (involutionStretched b r A B (P.dropLast hne)) + 1) :
    negBlockCount B (involutionStretched b r A B P) = negBlockCount B P + 1 ∨
      negBlockCount B P = negBlockCount B (involutionStretched b r A B P) + 1 := by
  have hQmove : involutionStretched b r A B (P.dropLast hne) ≠ P.dropLast hne := fun hQ ↦
    hmove (by rw [hEq, hQ, OrderedSetPartition.snoc_dropLast])
  rw [hEq, negBlockCount_cast, negBlockCount_snoc, ← negBlockCount_dropLast_add B P hne]
  rcases ih hQmove with hih | hih <;> omega

/-- When `involutionStretched b r A B P ≠ P` on a valid partition, `negBlockCount B` changes by
`±1` (holds without assuming `IsStretchedOddEnded b r A B`). -/
theorem negBlockCount_involutionStretched_eq_add_one_or_sub_one {b r : ℕ}
    (hb : 1 ≤ b) (hr : 2 ≤ r) {A B : Set ℕ}
    (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    {s : Finset ℕ} {P : OrderedSetPartition s} (hP : P ∈ validPartitions s A B)
    (hmove : involutionStretched b r A B P ≠ P) :
    negBlockCount B (involutionStretched b r A B P) = negBlockCount B P + 1 ∨
      negBlockCount B P = negBlockCount B (involutionStretched b r A B P) + 1 := by
  have hbnotB : b ∉ B := notMem_B_of_mem_odd hb hr hB (left_mem_stretchedOddSet b r)
  induction P using involutionStretched_induct b r A B hr with
  | nil s P hne => exact absurd (involutionStretched_of_blocks_eq_nil b r A B hne) hmove
  | single s P hne hlen hcard =>
    exact absurd (involutionStretched_of_length_eq_one_card_eq A B hb hr hne hlen hcard) hmove
  | caseA2 s P h₂ hcard heven hLt hmem =>
    have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
    rw [involutionStretched_caseA2 A B hb hr h₂ hcard heven hLt hmem]
    set L₁ := P.blocks.getLast hne; set L₂ := P.blocks.dropLast.getLast hQne
    have hblocks : P.blocks = P.blocks.dropLast.dropLast ++ [L₂] ++ [L₁] := by
      have h1 : P.blocks = P.blocks.dropLast ++ [L₁] := (List.dropLast_append_getLast hne).symm
      have h2 : P.blocks.dropLast = P.blocks.dropLast.dropLast ++ [L₂] :=
        (List.dropLast_append_getLast hQne).symm
      calc P.blocks = P.blocks.dropLast ++ [L₁] := h1
        _ = (P.blocks.dropLast.dropLast ++ [L₂]) ++ [L₁] := congrArg (· ++ [L₁]) h2
    have h₂B : L₂.card ∈ B := (mem_B_iff_even_of_mem_AB hb hr hA hB
      (mem_validPartitions_iff.mp hP _ (List.dropLast_subset _ (List.getLast_mem hQne)))).mpr heven
    have h₁notB : L₁.card ∉ B := hcard ▸ hbnotB
    have hunotB : (L₂ ∪ L₁).card ∉ B := by
      rw [Finset.card_union_of_disjoint (disjoint_of_blockLt hLt), hcard]
      exact notMem_B_of_mem_odd hb hr hB (add_b_mem_stretchedOddSet heven)
    have hcnt₁ : listNegCount B (P.mergeLast h₂).blocks =
        listNegCount B P.blocks.dropLast.dropLast := by
      rw [P.blocks_mergeLast h₂, listNegCount_append, listNegCount_singleton_of_notMem hunotB,
        add_zero]
    have hcnt₂ : listNegCount B P.blocks =
        listNegCount B P.blocks.dropLast.dropLast + 1 := by
      conv_lhs => rw [hblocks]
      rw [listNegCount_append, listNegCount_append, listNegCount_singleton_of_mem h₂B,
        listNegCount_singleton_of_notMem h₁notB, add_zero]
    rw [negBlockCount_eq_listNegCount, negBlockCount_eq_listNegCount, hcnt₁, hcnt₂]; omega
  | caseA1 s P h₂ hcard heven hnot ih =>
    exact negBlockCount_snoc_step (P.blocks_ne_nil_of_two_le h₂)
      (involutionStretched_caseA1 A B hb hr h₂ hcard heven hnot) hmove
      (ih (dropLast_mem_validPartitions hP _))
  | caseB2 s P h₂ hcard hneven hG hmem =>
    rw [involutionStretched_caseB2 A B hb hr h₂ hcard hneven hG hmem]
    obtain ⟨hlenR, htail, hDodd, hch⟩ := (canRGroup_iff (by omega)).mp hG
    have hne_t : P.blocks.drop (P.blocks.length - r) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
    have htail_zero : listNegCount B (P.blocks.drop (P.blocks.length - r)) = 0 :=
      listNegCount_eq_zero fun C hC ↦ by
        rw [← List.cons_head_tail hne_t, List.head_eq_getElem_zero, List.mem_cons] at hC
        rcases hC with rfl | hCt
        · exact notMem_B_of_mem_odd hb hr hB hDodd
        · exact htail C hCt ▸ hbnotB
    have hcardU := card_getLast_blocks_mergeLastR b r P hr hlenR htail hch
    rw [getLast_blocks_mergeLastR] at hcardU
    have hUB : ((P.blocks.drop (P.blocks.length - r)).foldr (· ∪ ·) (∅ : Finset ℕ)).card ∈ B := by
      rw [hcardU]; exact (mem_B_iff_even_of_mem_AB hb hr hA hB hmem).mpr
        (add_rm1_b_mem_stretchedEvenSet hr hDodd)
    have hcnt₁ : listNegCount B (mergeLastR r P hr hlenR).blocks =
        listNegCount B (P.blocks.take (P.blocks.length - r)) + 1 := by
      rw [blocks_mergeLastR, listNegCount_append, listNegCount_singleton_of_mem hUB]
    have hcnt₂ : listNegCount B P.blocks =
        listNegCount B (P.blocks.take (P.blocks.length - r)) := by
      conv_lhs => rw [← List.take_append_drop (P.blocks.length - r) P.blocks]
      rw [listNegCount_append, htail_zero, add_zero]
    rw [negBlockCount_eq_listNegCount, negBlockCount_eq_listNegCount, hcnt₁, hcnt₂]; omega
  | caseB3 s P h₂ hcard hneven hG hnmem ih =>
    have hb3 := involutionStretched_caseB3 A B hb hr h₂ hcard hneven hG hnmem
    have hRmove : involutionStretched b r A B (dropLastR r P) ≠ dropLastR r P := fun hEq ↦
      hmove (by ext1; rw [hb3, blocks_replacePrefixR, hEq, blocks_dropLastR, List.take_append_drop])
    have hcnt₁ : negBlockCount B (involutionStretched b r A B P) =
        negBlockCount B (involutionStretched b r A B (dropLastR r P)) +
          listNegCount B (P.blocks.drop (P.blocks.length - r)) := by
      rw [hb3, negBlockCount_eq_listNegCount, blocks_replacePrefixR, listNegCount_append,
        ← negBlockCount_eq_listNegCount]
    have hcnt₂ : negBlockCount B P =
        negBlockCount B (dropLastR r P) + listNegCount B (P.blocks.drop (P.blocks.length - r)) := by
      rw [negBlockCount_eq_listNegCount, negBlockCount_eq_listNegCount, blocks_dropLastR]
      conv_lhs => rw [← List.take_append_drop (P.blocks.length - r) P.blocks]
      rw [listNegCount_append]
    rw [hcnt₁, hcnt₂]
    rcases ih (dropLastR_mem_validPartitions hP) hRmove with hih | hih <;> omega
  | caseB_skip s P h₂ hcard hneven hnG ih =>
    exact negBlockCount_snoc_step (P.blocks_ne_nil_of_two_le h₂)
      (involutionStretched_caseB_skip A B hb hr h₂ hcard hneven hnG) hmove
      (ih (dropLast_mem_validPartitions hP _))
  | caseC1 s P hne heven hrb hmem =>
    rw [involutionStretched_caseC1 A B hb hr hne heven hrb hmem]
    have ht := tail_blocks_splitLastR_props b r P hb hr hne hrb; dsimp only at ht
    set P' := splitLastR b r P hb hr hne hrb
    have hlen' : r ≤ P'.blocks.length := r_le_length_blocks_splitLastR b r P hb hr hne hrb
    have hne_t : P'.blocks.drop (P'.blocks.length - r) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
    have htail_zero : listNegCount B (P'.blocks.drop (P'.blocks.length - r)) = 0 :=
      listNegCount_eq_zero fun C hC ↦ by
        rw [← List.cons_head_tail hne_t, List.head_eq_getElem_zero, List.mem_cons] at hC
        rcases hC with rfl | hCt
        · rw [ht.1]; exact notMem_B_of_mem_odd hb hr hB (sub_rm1_b_mem_stretchedOddSet hr heven)
        · rw [ht.2.1 C hCt]; exact hbnotB
    have h₁B : (P.blocks.getLast hne).card ∈ B := (mem_B_iff_even_of_mem_AB hb hr hA hB
      (mem_validPartitions_iff.mp hP _ (List.getLast_mem hne))).mpr heven
    have hcnt₁ : listNegCount B P'.blocks = listNegCount B P.blocks.dropLast := by
      conv_lhs => rw [← List.take_append_drop (P'.blocks.length - r) P'.blocks]
      rw [take_blocks_splitLastR, listNegCount_append, htail_zero, add_zero]
    have hcnt₂ : listNegCount B P.blocks = listNegCount B P.blocks.dropLast + 1 := by
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      rw [listNegCount_append, listNegCount_singleton_of_mem h₁B]
    rw [negBlockCount_eq_listNegCount, negBlockCount_eq_listNegCount, hcnt₁, hcnt₂]; omega
  | caseC2 s P hne hodd hcard hmem =>
    rw [involutionStretched_caseC2 A B hb hr hne hodd hcard hmem]
    have h₁notB : (P.blocks.getLast hne).card ∉ B := notMem_B_of_mem_odd hb hr hB hodd
    have hinitB : (splitFinsetInit b (P.blocks.getLast hne)).card ∈ B := by
      rw [card_splitFinsetInit hcard.le]
      exact (mem_B_iff_even_of_mem_AB hb hr hA hB hmem).mpr
        (sub_b_mem_stretchedEvenSet hb hodd hcard)
    have htopnotB : (splitFinsetTop b (P.blocks.getLast hne)).card ∉ B := by
      rw [card_splitFinsetTop hcard.le]; exact hbnotB
    have hcnt₁ : listNegCount B (splitLastBlock b P hb hne hcard).blocks =
        listNegCount B P.blocks.dropLast + 1 := by
      rw [blocks_splitLastBlock, show P.blocks.dropLast ++
          [splitFinsetInit b (P.blocks.getLast hne), splitFinsetTop b (P.blocks.getLast hne)] =
          P.blocks.dropLast ++ [splitFinsetInit b (P.blocks.getLast hne)] ++
            [splitFinsetTop b (P.blocks.getLast hne)] by simp,
        listNegCount_append, listNegCount_append, listNegCount_singleton_of_mem hinitB,
        listNegCount_singleton_of_notMem htopnotB, add_zero]
    have hcnt₂ : listNegCount B P.blocks = listNegCount B P.blocks.dropLast := by
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      rw [listNegCount_append, listNegCount_singleton_of_notMem h₁notB, add_zero]
    rw [negBlockCount_eq_listNegCount, negBlockCount_eq_listNegCount, hcnt₁, hcnt₂]; omega
  | caseD s P hne hncard hnC1 hnC2 ih =>
    exact negBlockCount_snoc_step hne
      (involutionStretched_caseD A B hb hr hne hncard hnC1 hnC2) hmove
      (ih (dropLast_mem_validPartitions hP hne))

/-- **Sign-reversal of `involutionStretched`** (`1 ≤ b`, `2 ≤ r`). -/
theorem even_negBlockCount_involutionStretched_iff {b r : ℕ}
    (hb : 1 ≤ b) (hr : 2 ≤ r) {A B : Set ℕ}
    (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    {s : Finset ℕ} {P : OrderedSetPartition s} (hP : P ∈ validPartitions s A B)
    (hmove : involutionStretched b r A B P ≠ P) :
    Even (negBlockCount B P) ↔ Odd (negBlockCount B (involutionStretched b r A B P)) := by
  rcases negBlockCount_involutionStretched_eq_add_one_or_sub_one hb hr hA hB hP hmove with h | h
  · rw [h]; exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩⟩
  · rw [h]; exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩


end StretchedInvolutionProperties

end Papers.arxiv_2303_14057
