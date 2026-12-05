module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Fernando Afra Brito, Marcelo Keese
   Albertini, Bruno Augusto Nassif Travençolo, Gonzalo Navarro, "Dynamic Compact Data Structure
   for Temporal Reachability with Unsorted Contact Insertions", arXiv:2308.11734,
   https://arxiv.org/abs/2308.11734. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11734.SparseBV

/-!
# Sparse Dynamic B+-Tree Bit-Vector: Single-Bit Update Operations

This module implements `update1M` (setting bit `i` to `1` with B+-tree node splitting) and
`update0M` (clearing bit `i` to `0` with B+-tree sibling sharing/merging and root collapse)
on `SparseBVTree` (Prezza 2017; Brito et al., `arXiv:2308.11734`, Section 2.2), proving exact
functional correctness, `RootValid` preservation, and `O(height)` worst-case time bounds.

## Main definitions

- `SparseBVTree.update1M`: timed 1-indexed `update₁(B, i)` setting bit `i` to `true`.
- `SparseBVTree.update0M`: timed 1-indexed `update₀(B, i)` clearing bit `i` to `false`.

## Main results

- `SparseBVTree.update1M_spec`, `update1M_time_le`: exactness, `RootValid` preservation, and
  `O(height)` worst-case time bound for `update1M`.
- `SparseBVTree.update0M_spec`, `update0M_time_le`: exactness, `RootValid` preservation, and
  `O(height)` worst-case time bound for `update0M`.
-/

public section

namespace Papers.arxiv_2308_11734

open Cslib.Algorithms.Lean

namespace SparseBVTree

/-! ### Bit-Vector Update Append Helpers -/

private theorem bvUpdate_append_left {bs₁ bs₂ : List Bool} {i : ℕ} {b : Bool}
    (hi1 : 1 ≤ i) (hi2 : i ≤ bs₁.length) :
    bvUpdate bs₁ i b ++ bs₂ = bvUpdate (bs₁ ++ bs₂) i b := by
  apply List.ext_getElem
  · simp [bvLength_bvUpdate]
  · intro idx h1 h2
    have h1' : idx + 1 ≤ (bvUpdate bs₁ i b ++ bs₂).length := by omega
    have h2' : idx + 1 ≤ (bvUpdate (bs₁ ++ bs₂) i b).length := by omega
    have ha1 := bvAccess_eq_getElem (by omega : 1 ≤ idx + 1) h1'
    have ha2 := bvAccess_eq_getElem (by omega : 1 ≤ idx + 1) h2'
    simp only [Nat.add_sub_cancel] at ha1 ha2
    rw [← ha1, ← ha2]
    by_cases hidx : idx + 1 ≤ bs₁.length
    · rw [bvAccess_append_left (by rw [bvLength_bvUpdate]; exact hidx)]
      by_cases heq : idx + 1 = i
      · rw [heq, bvAccess_bvUpdate_self hi1 hi2,
          bvAccess_bvUpdate_self hi1 (by simp; omega)]
      · rw [bvAccess_bvUpdate_ne heq, bvAccess_bvUpdate_ne heq, bvAccess_append_left hidx]
    · rw [bvAccess_append_right (by rw [bvLength_bvUpdate]; omega),
        bvAccess_bvUpdate_ne (by omega : idx + 1 ≠ i),
        bvAccess_append_right (by omega), bvLength_bvUpdate]

private theorem bvUpdate_append_right {bs₁ bs₂ : List Bool} {i : ℕ} {b : Bool}
    (hgt : bs₁.length < i) (hle : i ≤ bs₁.length + bs₂.length) :
    bs₁ ++ bvUpdate bs₂ (i - bs₁.length) b = bvUpdate (bs₁ ++ bs₂) i b := by
  apply List.ext_getElem
  · simp [bvLength_bvUpdate]
  · intro idx h1 h2
    have h1' : idx + 1 ≤ (bs₁ ++ bvUpdate bs₂ (i - bs₁.length) b).length := by omega
    have h2' : idx + 1 ≤ (bvUpdate (bs₁ ++ bs₂) i b).length := by omega
    have ha1 := bvAccess_eq_getElem (by omega : 1 ≤ idx + 1) h1'
    have ha2 := bvAccess_eq_getElem (by omega : 1 ≤ idx + 1) h2'
    simp only [Nat.add_sub_cancel] at ha1 ha2
    rw [← ha1, ← ha2]
    by_cases hidx : idx + 1 ≤ bs₁.length
    · rw [bvAccess_append_left hidx, bvAccess_bvUpdate_ne (by omega : idx + 1 ≠ i),
        bvAccess_append_left hidx]
    · rw [bvAccess_append_right (by omega)]
      by_cases heq : idx + 1 = i
      · rw [heq, bvAccess_bvUpdate_self (by omega) (by omega),
          bvAccess_bvUpdate_self (by omega) (by simp; omega)]
      · rw [bvAccess_bvUpdate_ne (by omega : idx + 1 - bs₁.length ≠ i - bs₁.length),
          bvAccess_bvUpdate_ne heq, bvAccess_append_right (by omega)]

private theorem toBitsList_length_eq_sum {m l : ℕ} {es : List Entry}
    (hall : ∀ e ∈ es, Occupied m l e.2 ∧ e.1.num = e.2.bitLen) :
    (toBits.toBitsList es).length = (es.map (·.1.num)).sum := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have he := hall e List.mem_cons_self
    simp only [toBitsList_cons, List.length_append, List.map_cons, List.sum_cons,
      he.1.toBits_length, ← he.2, ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]

/-! ### `update1M`: Setting a Single Bit to `1` with B+-Tree Splitting -/

/-- Recursive helper for `update1M`: sets position `i` (`1 ≤ i ≤ t.bitLen`) to `1`,
returning either a single updated node or two `Occupied` nodes if a split occurred. -/
@[expose] def update1RecM (m l : ℕ) : SparseBVTree → ℕ → TimeM ℕ MergeSplitRes
  | leaf len ones, i =>
    let ones' := insertSorted ones i
    let cost := ones.length + 1
    if ones'.length ≤ l then
      ⟨.single (leaf len ones'), cost⟩
    else
      let mid := ones'.length / 2
      let ((l₁, o₁), (l₂, o₂)) := splitSparseLeaf len ones' mid
      ⟨.split (leaf l₁ o₁) (leaf l₂ o₂), cost + ones'.length⟩
  | node entries, i => do
    let es' ← update1ListM m l entries i
    if es'.length ≤ m then
      pure (.single (node es'))
    else
      let mid := es'.length / 2
      TimeM.tick es'.length
      pure (.split (node (es'.take mid)) (node (es'.drop mid)))
where
  /-- Scan children left-to-right to locate and update the child containing local position `pos`. -/
  update1ListM (m l : ℕ) : List Entry → ℕ → TimeM ℕ (List Entry)
    | [], _ => ⟨[], 1⟩
    | e :: rest, pos => do
      TimeM.tick 1
      if pos ≤ e.1.num then
        let res ← update1RecM m l e.2 pos
        match res with
        | .single c' => pure (mkEntry c' :: rest)
        | .split c₁ c₂ => pure (mkEntry c₁ :: mkEntry c₂ :: rest)
      else
        let rest' ← update1ListM m l rest (pos - e.1.num)
        pure (e :: rest')

/-- Timed 1-indexed `update₁(B, i)` on a sparse dynamic bit-vector B+-tree
(Section 2.2, `main.tex:426-441`). -/
@[expose] def update1M (m l : ℕ) (t : SparseBVTree) (i : ℕ) : TimeM ℕ SparseBVTree := do
  let res ← update1RecM m l t i
  match res with
  | .single t' => pure t'
  | .split t₁ t₂ =>
    TimeM.tick 1
    pure (node [mkEntry t₁, mkEntry t₂])

private theorem update1ListM_spec {m l : ℕ} (es : List Entry) (i h0 : ℕ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ (es.map (·.1.num)).sum)
    (hall : ∀ e ∈ es, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount)
    (hht : ∀ e ∈ es, e.2.height = h0)
    (hrec : ∀ e ∈ es, ∀ k, 1 ≤ k → k ≤ e.2.bitLen →
      match (update1RecM m l e.2 k).ret with
      | .single c' =>
        Occupied m l c' ∧ c'.height = e.2.height ∧ c'.toBits = bvUpdate e.2.toBits k true
      | .split c₁ c₂ =>
        Occupied m l c₁ ∧ Occupied m l c₂ ∧ c₁.height = e.2.height ∧ c₂.height = e.2.height ∧
          c₁.toBits ++ c₂.toBits = bvUpdate e.2.toBits k true) :
    let es' := (update1RecM.update1ListM m l es i).ret
    es.length ≤ es'.length ∧ es'.length ≤ es.length + 1 ∧
    (∀ e ∈ es', Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount) ∧
    (∀ e ∈ es', e.2.height = h0) ∧
    toBits.toBitsList es' = bvUpdate (toBits.toBitsList es) i true := by
  induction es generalizing i with
  | nil => simp at hi2; omega
  | cons e rest ih =>
    have he := hall e List.mem_cons_self
    have he_ht := hht e List.mem_cons_self
    have he_len : e.2.toBits.length = e.1.num := by rw [he.1.toBits_length, ← he.2.1]
    dsimp only [update1RecM.update1ListM, TimeM.ret_bind]
    by_cases hle : i ≤ e.1.num
    · simp only [hle, ↓reduceIte, TimeM.ret_bind]
      have hr := hrec e List.mem_cons_self i hi1 (by rw [← he.2.1]; exact hle)
      cases hres : (update1RecM m l e.2 i).ret with
      | single c' =>
        rw [hres] at hr
        simp only [TimeM.ret_pure, List.length_cons, toBitsList_cons, mkEntry_snd]
        refine ⟨le_rfl, by omega, ?_, ?_, ?_⟩
        · intro x hx
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact ⟨hr.1, rfl, rfl⟩
          · exact hall x (List.mem_cons_of_mem _ hx')
        · intro x hx
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact hr.2.1.trans he_ht
          · exact hht x (List.mem_cons_of_mem _ hx')
        · rw [hr.2.2, bvUpdate_append_left hi1 (by omega)]
      | split c₁ c₂ =>
        rw [hres] at hr
        simp only [TimeM.ret_pure, List.length_cons, toBitsList_cons, mkEntry_snd,
          ← List.append_assoc]
        refine ⟨by omega, le_rfl, ?_, ?_, ?_⟩
        · intro x hx
          rw [List.mem_cons, List.mem_cons] at hx
          rcases hx with rfl | rfl | hx'
          · exact ⟨hr.1, rfl, rfl⟩
          · exact ⟨hr.2.1, rfl, rfl⟩
          · exact hall x (List.mem_cons_of_mem _ hx')
        · intro x hx
          rw [List.mem_cons, List.mem_cons] at hx
          rcases hx with rfl | rfl | hx'
          · exact hr.2.2.1.trans he_ht
          · exact hr.2.2.2.1.trans he_ht
          · exact hht x (List.mem_cons_of_mem _ hx')
        · rw [hr.2.2.2.2, bvUpdate_append_left hi1 (by omega)]
    · simp only [hle, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, List.length_cons, toBitsList_cons]
      simp only [List.map_cons, List.sum_cons] at hi2
      have hsub := ih (i - e.1.num) (by omega) (by omega)
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        (fun x hx => hht x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrec x (List.mem_cons_of_mem _ hx))
      have hlen_r : (toBits.toBitsList rest).length = (rest.map (·.1.num)).sum :=
        toBitsList_length_eq_sum (fun x hx =>
          ⟨(hall x (List.mem_cons_of_mem _ hx)).1, (hall x (List.mem_cons_of_mem _ hx)).2.1⟩)
      refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact he
        · exact hsub.2.2.1 x hx'
      · intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact he_ht
        · exact hsub.2.2.2.1 x hx'
      · rw [hsub.2.2.2.2, ← he_len, bvUpdate_append_right (by omega) (by omega)]

theorem update1RecM_occupied {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l) {t : SparseBVTree}
    (h : Occupied m l t) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ t.bitLen) :
    match (update1RecM m l t i).ret with
    | .single t' =>
      Occupied m l t' ∧ t'.height = t.height ∧ t'.toBits = bvUpdate t.toBits i true
    | .split t₁ t₂ =>
      Occupied m l t₁ ∧ Occupied m l t₂ ∧ t₁.height = t.height ∧ t₂.height = t.height ∧
        t₁.toBits ++ t₂.toBits = bvUpdate t.toBits i true := by
  match t with
  | leaf len ones =>
    rw [occupied_leaf_iff] at h
    dsimp only [update1RecM]
    set ones' := insertSorted ones i
    have hpw : ones'.Pairwise (· < ·) := pairwise_insertSorted h.1.1 i
    have hb : ∀ p ∈ ones', 1 ≤ p ∧ p ≤ len := by
      intro p hp
      rw [mem_insertSorted] at hp
      rcases hp with rfl | hp'
      · exact ⟨hi1, hi2⟩
      · exact h.1.2.1 p hp'
    have hbits : sparseLeafToBits len ones' = bvUpdate (sparseLeafToBits len ones) i true :=
      sparseLeafToBits_insertSorted hi1 hi2
    have hge : ones.length ≤ ones'.length := length_insertSorted_ge ones i
    have hle : ones'.length ≤ l + 1 :=
      (length_insertSorted_le ones i).trans (Nat.add_le_add_right h.1.2.2 1)
    by_cases hfit : ones'.length ≤ l
    · simp only [hfit, ↓reduceIte]
      rw [occupied_leaf_iff]
      exact ⟨⟨⟨hpw, hb, hfit⟩, h.2.trans hge⟩, rfl, hbits⟩
    · simp only [hfit, ↓reduceIte]
      have hsp := splitSparseLeaf_spec hpw hb (mid := ones'.length / 2) (by omega) (by omega)
      cases hsp_eq : splitSparseLeaf len ones' (ones'.length / 2) with
      | mk p₁ p₂ =>
        cases p₁ with
        | mk l₁ o₁ =>
          cases p₂ with
          | mk l₂ o₂ =>
            rw [hsp_eq] at hsp
            rcases hsp with ⟨lpw, lb, llen, rpw, rb, rlen, hcat⟩
            dsimp only at lpw lb llen rpw rb rlen hcat ⊢
            rw [occupied_leaf_iff, occupied_leaf_iff]
            refine ⟨⟨⟨lpw, lb, by omega⟩, by omega⟩, ⟨⟨rpw, rb, by omega⟩, by omega⟩,
              rfl, rfl, hcat.trans hbits⟩
  | node [] =>
    rw [occupied_node_iff] at h
    simp at h; omega
  | node (e₀ :: rest) =>
    rw [occupied_node_iff] at h
    have hne : e₀ :: rest ≠ [] := List.cons_ne_nil _ _
    have hht : (node (e₀ :: rest)).height = e₀.2.height + 1 :=
      height_node_of_const hne (fun x hx => h.2.2.2 x hx e₀ List.mem_cons_self)
    have hsub := update1ListM_spec (e₀ :: rest) i e₀.2.height hi1 hi2 h.2.2.1
      (fun x hx => h.2.2.2 x hx e₀ List.mem_cons_self)
      (fun x hx k hk1 hk2 => update1RecM_occupied hm hl (h.2.2.1 x hx).1 hk1 hk2)
    have hret : (update1RecM m l (node (e₀ :: rest)) i).ret =
        let es' := (update1RecM.update1ListM m l (e₀ :: rest) i).ret
        if es'.length ≤ m then .single (node es')
        else
          let mid := es'.length / 2
          .split (node (es'.take mid)) (node (es'.drop mid)) := by
      dsimp only [update1RecM, TimeM.ret_bind]
      split_ifs <;> rfl
    rw [hret]
    set es' := (update1RecM.update1ListM m l (e₀ :: rest) i).ret
    by_cases hfit : es'.length ≤ m
    · simp only [hfit, ↓reduceIte]
      have hne' : es' ≠ [] := by intro h0; rw [h0] at hsub; simp at hsub
      rw [occupied_node_iff]
      refine ⟨⟨by omega, hfit, hsub.2.2.1,
        fun a ha b hb => (hsub.2.2.2.1 a ha).trans (hsub.2.2.2.1 b hb).symm⟩,
        by rw [height_node_of_const hne' hsub.2.2.2.1, hht], hsub.2.2.2.2⟩
    · simp only [hfit, ↓reduceIte]
      set mid := es'.length / 2
      have hlen_le : es'.length ≤ m + 1 := by have := h.2.1; omega
      have hneL : es'.take mid ≠ [] := by
        intro h0; have := congrArg List.length h0
        simp only [List.length_take, List.length_nil] at this; omega
      have hneR : es'.drop mid ≠ [] := by
        intro h0; have := congrArg List.length h0; simp at this; omega
      have hhtL : (node (es'.take mid)).height = e₀.2.height + 1 :=
        height_node_of_const hneL (fun e he => hsub.2.2.2.1 e (List.mem_of_mem_take he))
      have hhtR : (node (es'.drop mid)).height = e₀.2.height + 1 :=
        height_node_of_const hneR (fun e he => hsub.2.2.2.1 e (List.mem_of_mem_drop he))
      rw [occupied_node_iff, occupied_node_iff]
      refine ⟨⟨by simp; omega, by simp; omega,
        fun e he => hsub.2.2.1 e (List.mem_of_mem_take he),
        fun a ha b hb => (hsub.2.2.2.1 a (List.mem_of_mem_take ha)).trans
          (hsub.2.2.2.1 b (List.mem_of_mem_take hb)).symm⟩,
        ⟨by simp; omega, by simp; omega,
        fun e he => hsub.2.2.1 e (List.mem_of_mem_drop he),
        fun a ha b hb => (hsub.2.2.2.1 a (List.mem_of_mem_drop ha)).trans
          (hsub.2.2.2.1 b (List.mem_of_mem_drop hb)).symm⟩,
        by rw [hhtL, hht], by rw [hhtR, hht], ?_⟩
      change toBits.toBitsList (es'.take mid) ++ toBits.toBitsList (es'.drop mid) =
        bvUpdate (toBits.toBitsList (e₀ :: rest)) i true
      rw [← toBitsList_append, List.take_append_drop, hsub.2.2.2.2]
termination_by t
decreasing_by exact sizeOf_child_lt hx

/-- Exact functional correctness and invariant preservation of `update1M`. -/
theorem update1M_spec {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l) {t : SparseBVTree}
    (h : RootValid m l t) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ t.bitLen) :
    let t' := (update1M m l t i).ret
    RootValid m l t' ∧ t'.height ≤ t.height + 1 ∧ t'.toBits = bvUpdate t.toBits i true := by
  dsimp only [update1M, TimeM.ret_bind]
  cases t with
  | leaf len ones =>
    dsimp only [update1RecM]
    set ones' := insertSorted ones i
    have hpw : ones'.Pairwise (· < ·) := pairwise_insertSorted h.1 i
    have hb : ∀ p ∈ ones', 1 ≤ p ∧ p ≤ len := by
      intro p hp
      rw [mem_insertSorted] at hp
      rcases hp with rfl | hp'
      · exact ⟨hi1, hi2⟩
      · exact h.2.1 p hp'
    have hbits : sparseLeafToBits len ones' = bvUpdate (sparseLeafToBits len ones) i true :=
      sparseLeafToBits_insertSorted hi1 hi2
    have hle : ones'.length ≤ l + 1 :=
      (length_insertSorted_le ones i).trans (Nat.add_le_add_right h.2.2 1)
    by_cases hfit : ones'.length ≤ l
    · simp only [hfit, ↓reduceIte, TimeM.ret_pure]
      exact ⟨⟨hpw, hb, hfit⟩, by simp, hbits⟩
    · simp only [hfit, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      have hsp := splitSparseLeaf_spec hpw hb (mid := ones'.length / 2) (by omega) (by omega)
      cases hsp_eq : splitSparseLeaf len ones' (ones'.length / 2) with
      | mk p₁ p₂ =>
        cases p₁ with
        | mk l₁ o₁ =>
          cases p₂ with
          | mk l₂ o₂ =>
            rw [hsp_eq] at hsp
            rcases hsp with ⟨lpw, lb, llen, rpw, rb, rlen, hcat⟩
            dsimp only at lpw lb llen rpw rb rlen hcat ⊢
            refine ⟨⟨by simp, by simp; omega, ?_, ?_⟩, ?_, ?_⟩
            · intro e he
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl
              · simp only [mkEntry_num, mkEntry_ones, mkEntry_snd, and_true]
                rw [occupied_leaf_iff]
                exact ⟨⟨lpw, lb, by omega⟩, by omega⟩
              · simp only [mkEntry_num, mkEntry_ones, mkEntry_snd, and_true]
                rw [occupied_leaf_iff]
                exact ⟨⟨rpw, rb, by omega⟩, by omega⟩
            · intro a ha b hb'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb'
              rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl <;> rfl
            · simp [mkEntry_snd, height_node, height.heightList]
            · simpa [toBits_node, toBitsList_cons, toBitsList_nil, mkEntry_snd] using
                hcat.trans hbits
  | node entries =>
    cases entries with
    | nil => exact absurd rfl h.node_ne_nil
    | cons e₀ rest =>
      have hne : e₀ :: rest ≠ [] := List.cons_ne_nil _ _
      have hht : (node (e₀ :: rest)).height = e₀.2.height + 1 :=
        height_node_of_const hne (fun x hx => h.2.2.2 x hx e₀ List.mem_cons_self)
      have hsub := update1ListM_spec (e₀ :: rest) i e₀.2.height hi1 hi2 h.2.2.1
        (fun x hx => h.2.2.2 x hx e₀ List.mem_cons_self)
        (fun x hx k hk1 hk2 => update1RecM_occupied hm hl (h.2.2.1 x hx).1 hk1 hk2)
      have hret : (update1RecM m l (node (e₀ :: rest)) i).ret =
          let es' := (update1RecM.update1ListM m l (e₀ :: rest) i).ret
          if es'.length ≤ m then .single (node es')
          else
            let mid := es'.length / 2
            .split (node (es'.take mid)) (node (es'.drop mid)) := by
        dsimp only [update1RecM, TimeM.ret_bind]
        split_ifs <;> rfl
      rw [hret]
      set es' := (update1RecM.update1ListM m l (e₀ :: rest) i).ret
      have hge2 : 2 ≤ (e₀ :: rest).length := h.1
      have hle_m : (e₀ :: rest).length ≤ m := h.2.1
      by_cases hfit : es'.length ≤ m
      · simp only [hfit, ↓reduceIte, TimeM.ret_pure]
        have hne' : es' ≠ [] := by intro h0; rw [h0] at hsub; simp at hsub
        refine ⟨⟨by omega, hfit, hsub.2.2.1,
          fun a ha b hb => (hsub.2.2.2.1 a ha).trans (hsub.2.2.2.1 b hb).symm⟩,
          by rw [height_node_of_const hne' hsub.2.2.2.1, hht]; omega, hsub.2.2.2.2⟩
      · simp only [hfit, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
        set mid := es'.length / 2
        have hneL : es'.take mid ≠ [] := by
          intro h0; have := congrArg List.length h0
          simp only [List.length_take, List.length_nil] at this; omega
        have hneR : es'.drop mid ≠ [] := by
          intro h0; have := congrArg List.length h0; simp at this; omega
        have hhtL : (node (es'.take mid)).height = e₀.2.height + 1 :=
          height_node_of_const hneL (fun e he => hsub.2.2.2.1 e (List.mem_of_mem_take he))
        have hhtR : (node (es'.drop mid)).height = e₀.2.height + 1 :=
          height_node_of_const hneR (fun e he => hsub.2.2.2.1 e (List.mem_of_mem_drop he))
        have hoL : Occupied m l (node (es'.take mid)) := by
          rw [occupied_node_iff]
          exact ⟨by simp; omega, by simp; omega,
            fun e he => hsub.2.2.1 e (List.mem_of_mem_take he),
            fun a ha b hb => (hsub.2.2.2.1 a (List.mem_of_mem_take ha)).trans
              (hsub.2.2.2.1 b (List.mem_of_mem_take hb)).symm⟩
        have hoR : Occupied m l (node (es'.drop mid)) := by
          rw [occupied_node_iff]
          exact ⟨by simp; omega, by simp; omega,
            fun e he => hsub.2.2.1 e (List.mem_of_mem_drop he),
            fun a ha b hb => (hsub.2.2.2.1 a (List.mem_of_mem_drop ha)).trans
              (hsub.2.2.2.1 b (List.mem_of_mem_drop hb)).symm⟩
        have hhtNew :
            (node [mkEntry (node (es'.take mid)), mkEntry (node (es'.drop mid))]).height =
            e₀.2.height + 2 := by
          rw [height_node_of_const (by simp) (h := e₀.2.height + 1)]
          intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> assumption
        refine ⟨⟨by simp, by simp; omega, ?_, ?_⟩, by rw [hhtNew, hht], ?_⟩
        · intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact ⟨hoL, rfl, rfl⟩
          · exact ⟨hoR, rfl, rfl⟩
        · intro a ha b hb'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb'
          rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl <;>
            simp only [mkEntry_snd, hhtL, hhtR]
        · change toBits.toBitsList (es'.take mid) ++ (toBits.toBitsList (es'.drop mid) ++ []) =
            bvUpdate (toBits.toBitsList (e₀ :: rest)) i true
          rw [List.append_nil, ← toBitsList_append, List.take_append_drop, hsub.2.2.2.2]

private theorem update1ListM_time {m l : ℕ} (es : List Entry) (i B : ℕ)
    (hrec : ∀ e ∈ es, ∀ k, (update1RecM m l e.2 k).time ≤ B) :
    (update1RecM.update1ListM m l es i).time ≤ es.length + max B 1 ∧
      (update1RecM.update1ListM m l es i).ret.length ≤ es.length + 1 := by
  induction es generalizing i with
  | nil => simp [update1RecM.update1ListM]
  | cons e rest ih =>
    unfold update1RecM.update1ListM
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons]
    by_cases hle : i ≤ e.1.num
    · simp only [hle, ↓reduceIte]
      have hb := hrec e List.mem_cons_self i
      cases hres : (update1RecM m l e.2 i).ret <;> simp [hres] <;> omega
    · simp only [hle, ↓reduceIte]
      have ⟨ht, hlen⟩ := ih (i - e.1.num) (fun x hx => hrec x (List.mem_cons_of_mem _ hx))
      simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
      omega

theorem update1RecM_time_le {m l : ℕ} (hm : 3 ≤ m) {t : SparseBVTree}
    (h : RootValid m l t) (i : ℕ) :
    (update1RecM m l t i).time ≤ (2 * m + 2 * l + 3) * t.height := by
  match t with
  | leaf len ones =>
    dsimp only [update1RecM]
    have hlen := h.2.2
    have hle := length_insertSorted_le ones i
    simp only [height_leaf, Nat.mul_one]
    split_ifs <;> simp <;> omega
  | node [] => exact absurd rfl h.node_ne_nil
  | node (e₀ :: rest) =>
    simp only [update1RecM, TimeM.time_bind]
    have ⟨ht, hlen_e⟩ := update1ListM_time (m := m) (l := l) (e₀ :: rest) i
      ((2 * m + 2 * l + 3) * ((node (e₀ :: rest)).height - 1))
      (fun e he k => by
        have htr := update1RecM_time_le hm ((h.2.2.1 e he).1.rootValid hm) k
        have hh := h.child_height he
        have : e.2.height = (node (e₀ :: rest)).height - 1 := by omega
        rwa [← this])
    have hh : (node (e₀ :: rest)).height = ((node (e₀ :: rest)).height - 1) + 1 := by
      have := height_pos (node (e₀ :: rest)); omega
    have hml : 1 ≤ (2 * m + 2 * l + 3) * ((node (e₀ :: rest)).height - 1) := by
      have hch := h.child_height (List.mem_cons_self)
      have hpos := height_pos e₀.2
      have hge : 1 ≤ (node (e₀ :: rest)).height - 1 := by omega
      calc 1 = 1 * 1 := rfl
        _ ≤ (2 * m + 2 * l + 3) * ((node (e₀ :: rest)).height - 1) :=
          Nat.mul_le_mul (by omega) hge
    rw [Nat.max_eq_left hml] at ht
    have hmul : (2 * m + 2 * l + 3) * (node (e₀ :: rest)).height =
        (2 * m + 2 * l + 3) * ((node (e₀ :: rest)).height - 1) + (2 * m + 2 * l + 3) := by
      conv_lhs => rw [hh, Nat.mul_add, Nat.mul_one]
    have hlen := h.2.1
    split_ifs <;> simp <;> omega
termination_by t
decreasing_by exact sizeOf_child_lt he

/-- Worst-case `O(height)` time bound for `update1M`. -/
theorem update1M_time_le {m l : ℕ} (hm : 3 ≤ m) {t : SparseBVTree}
    (h : RootValid m l t) (i : ℕ) :
    (update1M m l t i).time ≤ (2 * m + 2 * l + 3) * t.height + 1 := by
  unfold update1M
  simp only [TimeM.time_bind]
  have ht := update1RecM_time_le hm h i
  cases hres : (update1RecM m l t i).ret <;> simp <;> omega

/-! ### `update0M`: Clearing a Single Bit with Sibling Share/Merge Rebalancing -/

/-- Whether a node is underfull as a non-root child. -/
@[expose] def isUnderfull (m l : ℕ) : SparseBVTree → Bool
  | leaf _ ones => decide (ones.length < (l + 1) / 2)
  | node es => decide (es.length < (m + 1) / 2)

/-- Rebalance an updated child `c'` inside `left ++ [mkEntry c'] ++ right` by sharing with or
merging into an adjacent sibling if `c'` became underfull (`main.tex:436-438`). -/
@[expose] def rebalanceAtM (m l : ℕ) (left : List Entry) (c' : SparseBVTree)
    (right : List Entry) : TimeM ℕ (List Entry) := do
  if !isUnderfull m l c' then
    pure (left ++ [mkEntry c'] ++ right)
  else
    match left.reverse with
    | lSib :: lRestRev =>
      let res ← mergeOrSplitM m l lSib.2 c'
      match res with
      | .single merged => pure (lRestRev.reverse ++ [mkEntry merged] ++ right)
      | .split a b => pure (lRestRev.reverse ++ [mkEntry a, mkEntry b] ++ right)
    | [] =>
      match right with
      | rSib :: rRest =>
        let res ← mergeOrSplitM m l c' rSib.2
        match res with
        | .single merged => pure (mkEntry merged :: rRest)
        | .split a b => pure (mkEntry a :: mkEntry b :: rRest)
      | [] => pure [mkEntry c']

/-- Recursive helper for `update0M`: clears position `i` (`1 ≤ i ≤ t.bitLen`) and rebalances
children using `rebalanceAtM`, allowing the returned node itself to be underfull by at most `1`. -/
@[expose] def update0RecM (m l : ℕ) : SparseBVTree → ℕ → TimeM ℕ SparseBVTree
  | leaf len ones, i =>
    ⟨leaf len (ones.filter (· ≠ i)), ones.length + 1⟩
  | node entries, i => do
    let es' ← update0ListM m l [] entries i
    pure (node es')
where
  /-- Walk left-to-right to locate and update the child containing local position `pos`. -/
  update0ListM (m l : ℕ) : List Entry → List Entry → ℕ → TimeM ℕ (List Entry)
    | leftRev, [], _ => ⟨leftRev.reverse, 1⟩
    | leftRev, e :: rest, pos => do
      TimeM.tick 1
      if pos ≤ e.1.num then
        let c' ← update0RecM m l e.2 pos
        rebalanceAtM m l leftRev.reverse c' rest
      else
        update0ListM m l (e :: leftRev) rest (pos - e.1.num)

/-- Timed 1-indexed `update₀(B, i)` on a sparse dynamic bit-vector B+-tree
(Section 2.2, `main.tex:434-441`): clears bit `i`, rebalances underfull nodes by sibling
sharing/merging, and collapses a 1-child root. -/
@[expose] def update0M (m l : ℕ) (t : SparseBVTree) (i : ℕ) : TimeM ℕ SparseBVTree := do
  let t' ← update0RecM m l t i
  match t' with
  | node [e] => pure e.2
  | other => pure other

/-- Weakened occupancy invariant allowing a single node to drop by at most `1` entry during
bottom-up deletion before its parent calls `rebalanceAtM`. -/
@[expose] def AlmostOccupied (m l : ℕ) : SparseBVTree → Prop
  | leaf len ones => LeafValid l len ones ∧ (l + 1) / 2 - 1 ≤ ones.length
  | node entries =>
    (m + 1) / 2 - 1 ≤ entries.length ∧ entries.length ≤ m ∧
    (∀ e ∈ entries, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount) ∧
    (∀ e₁ ∈ entries, ∀ e₂ ∈ entries, e₁.2.height = e₂.2.height)

theorem AlmostOccupied.occupied_of_not_underfull {m l : ℕ} {t : SparseBVTree}
    (h : AlmostOccupied m l t) (hnu : isUnderfull m l t = false) :
    Occupied m l t := by
  cases t with
  | leaf len ones =>
    simp only [isUnderfull, decide_eq_false_iff_not, not_lt] at hnu
    rw [occupied_leaf_iff]
    exact ⟨h.1, hnu⟩
  | node es =>
    simp only [isUnderfull, decide_eq_false_iff_not, not_lt] at hnu
    rw [occupied_node_iff]
    exact ⟨hnu, h.2.1, h.2.2.1, h.2.2.2⟩

private theorem almostOccupied_node_ne_nil {m l : ℕ} (hm : 3 ≤ m) {es : List Entry}
    (h : AlmostOccupied m l (node es)) : es ≠ [] := by
  intro h0; subst h0; simp [AlmostOccupied] at h; omega

private theorem occupied_node_ne_nil {m l : ℕ} (hm : 3 ≤ m) {es : List Entry}
    (h : Occupied m l (node es)) : es ≠ [] := by
  intro h0; subst h0; rw [occupied_node_iff] at h; simp at h; omega

private theorem mergeOrSplitM_almost_occupied {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {a b : SparseBVTree} (hh : a.height = b.height)
    (ha : AlmostOccupied m l a) (hb : Occupied m l b) :
    match (mergeOrSplitM m l a b).ret with
    | .single t => Occupied m l t ∧ t.height = a.height ∧ t.toBits = a.toBits ++ b.toBits
    | .split x y => Occupied m l x ∧ Occupied m l y ∧ x.height = a.height ∧ y.height = a.height ∧
        x.toBits ++ y.toBits = a.toBits ++ b.toBits := by
  cases a with
  | leaf len₁ o₁ =>
    cases b with
    | leaf len₂ o₂ =>
      rw [occupied_leaf_iff] at hb
      exact mergeOrSplitM_occupied_spec (t₁ := leaf len₁ o₁) (t₂ := leaf len₂ o₂)
        hm hl hh ha.1 hb.1 (by have := ha.2; have := hb.2; omega)
    | node es₂ =>
      have hne := occupied_node_ne_nil hm hb
      rw [occupied_node_iff] at hb
      exact mergeOrSplitM_occupied_spec (t₁ := leaf len₁ o₁) (t₂ := node es₂)
        hm hl hh ha.1 ⟨hb.2.1, hb.2.2.1, hb.2.2.2, hne⟩ trivial
  | node es₁ =>
    have hne₁ := almostOccupied_node_ne_nil hm ha
    cases b with
    | leaf len₂ o₂ =>
      rw [occupied_leaf_iff] at hb
      exact mergeOrSplitM_occupied_spec (t₁ := node es₁) (t₂ := leaf len₂ o₂)
        hm hl hh ⟨ha.2.1, ha.2.2.1, ha.2.2.2, hne₁⟩ hb.1 trivial
    | node es₂ =>
      have hne₂ := occupied_node_ne_nil hm hb
      rw [occupied_node_iff] at hb
      exact mergeOrSplitM_occupied_spec (t₁ := node es₁) (t₂ := node es₂)
        hm hl hh ⟨ha.2.1, ha.2.2.1, ha.2.2.2, hne₁⟩ ⟨hb.2.1, hb.2.2.1, hb.2.2.2, hne₂⟩
        (by have := ha.1; have := hb.1; omega)

private theorem mergeOrSplitM_occupied_almost {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {a b : SparseBVTree} (hh : a.height = b.height)
    (ha : Occupied m l a) (hb : AlmostOccupied m l b) :
    match (mergeOrSplitM m l a b).ret with
    | .single t => Occupied m l t ∧ t.height = a.height ∧ t.toBits = a.toBits ++ b.toBits
    | .split x y => Occupied m l x ∧ Occupied m l y ∧ x.height = a.height ∧ y.height = a.height ∧
        x.toBits ++ y.toBits = a.toBits ++ b.toBits := by
  cases a with
  | leaf len₁ o₁ =>
    rw [occupied_leaf_iff] at ha
    cases b with
    | leaf len₂ o₂ =>
      exact mergeOrSplitM_occupied_spec (t₁ := leaf len₁ o₁) (t₂ := leaf len₂ o₂)
        hm hl hh ha.1 hb.1 (by have := ha.2; have := hb.2; omega)
    | node es₂ =>
      have hne₂ := almostOccupied_node_ne_nil hm hb
      exact mergeOrSplitM_occupied_spec (t₁ := leaf len₁ o₁) (t₂ := node es₂)
        hm hl hh ha.1 ⟨hb.2.1, hb.2.2.1, hb.2.2.2, hne₂⟩ trivial
  | node es₁ =>
    have hne₁ := occupied_node_ne_nil hm ha
    rw [occupied_node_iff] at ha
    cases b with
    | leaf len₂ o₂ =>
      exact mergeOrSplitM_occupied_spec (t₁ := node es₁) (t₂ := leaf len₂ o₂)
        hm hl hh ⟨ha.2.1, ha.2.2.1, ha.2.2.2, hne₁⟩ hb.1 trivial
    | node es₂ =>
      have hne₂ := almostOccupied_node_ne_nil hm hb
      exact mergeOrSplitM_occupied_spec (t₁ := node es₁) (t₂ := node es₂)
        hm hl hh ⟨ha.2.1, ha.2.2.1, ha.2.2.2, hne₁⟩ ⟨hb.2.1, hb.2.2.1, hb.2.2.2, hne₂⟩
        (by have := ha.1; have := hb.1; omega)

private theorem rebalanceAtM_spec {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    (left : List Entry) (c' : SparseBVTree) (right : List Entry) (h0 : ℕ)
    (hnonempty : 1 ≤ left.length + right.length)
    (hL : ∀ e ∈ left, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount ∧
      e.2.height = h0)
    (hR : ∀ e ∈ right, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount ∧
      e.2.height = h0)
    (hc : AlmostOccupied m l c') (hch : c'.height = h0) :
    let es' := (rebalanceAtM m l left c' right).ret
    left.length + right.length ≤ es'.length ∧ es'.length ≤ left.length + 1 + right.length ∧
    (∀ e ∈ es', Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount) ∧
    (∀ e ∈ es', e.2.height = h0) ∧
    toBits.toBitsList es' = toBits.toBitsList left ++ c'.toBits ++ toBits.toBitsList right := by
  dsimp only [rebalanceAtM]
  cases hu : isUnderfull m l c'
  · simp only [Bool.not_false, ↓reduceIte, TimeM.ret_pure]
    have hoc : Occupied m l c' := hc.occupied_of_not_underfull hu
    refine ⟨by simp, by simp; omega, ?_, ?_, ?_⟩
    · intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with (he | rfl) | he
      · have h := hL e he; exact ⟨h.1, h.2.1, h.2.2.1⟩
      · exact ⟨hoc, rfl, rfl⟩
      · have h := hR e he; exact ⟨h.1, h.2.1, h.2.2.1⟩
    · intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with (he | rfl) | he
      · exact (hL e he).2.2.2
      · exact hch
      · exact (hR e he).2.2.2
    · simp [toBitsList_append, mkEntry_snd]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hrev : left.reverse with
    | nil =>
      have hleft_nil : left = [] := List.reverse_eq_nil_iff.mp hrev
      subst hleft_nil
      cases right with
      | nil => simp at hnonempty
      | cons rSib rRest =>
        have hrSib := hR rSib List.mem_cons_self
        have hms := mergeOrSplitM_almost_occupied hm hl (hch.trans hrSib.2.2.2.symm) hc hrSib.1
        simp only [TimeM.ret_bind]
        cases hres : (mergeOrSplitM m l c' rSib.2).ret with
        | single merged =>
          rw [hres] at hms
          simp only [TimeM.ret_pure, List.length_nil, List.length_cons, Nat.zero_add]
          refine ⟨le_rfl, by omega, ?_, ?_, ?_⟩
          · intro e he
            rw [List.mem_cons] at he
            rcases he with rfl | he'
            · exact ⟨hms.1, rfl, rfl⟩
            · have h := hR e (List.mem_cons_of_mem _ he'); exact ⟨h.1, h.2.1, h.2.2.1⟩
          · intro e he
            rw [List.mem_cons] at he
            rcases he with rfl | he'
            · exact hms.2.1.trans hch
            · exact (hR e (List.mem_cons_of_mem _ he')).2.2.2
          · simp [toBitsList_cons, mkEntry_snd, hms.2.2, List.append_assoc]
        | split a b =>
          rw [hres] at hms
          simp only [TimeM.ret_pure, List.length_nil, List.length_cons, Nat.zero_add]
          refine ⟨by omega, by omega, ?_, ?_, ?_⟩
          · intro e he
            rw [List.mem_cons, List.mem_cons] at he
            rcases he with rfl | rfl | he'
            · exact ⟨hms.1, rfl, rfl⟩
            · exact ⟨hms.2.1, rfl, rfl⟩
            · have h := hR e (List.mem_cons_of_mem _ he'); exact ⟨h.1, h.2.1, h.2.2.1⟩
          · intro e he
            rw [List.mem_cons, List.mem_cons] at he
            rcases he with rfl | rfl | he'
            · exact hms.2.2.1.trans hch
            · exact hms.2.2.2.1.trans hch
            · exact (hR e (List.mem_cons_of_mem _ he')).2.2.2
          · simp [toBitsList_cons, mkEntry_snd, ← List.append_assoc, hms.2.2.2.2]
    | cons lSib lRestRev =>
      have hleft_eq : left = lRestRev.reverse ++ [lSib] := by
        have := congrArg List.reverse hrev
        simpa using this
      have hlSib : lSib ∈ left := by rw [hleft_eq]; simp
      have hlSib_ok := hL lSib hlSib
      have hms := mergeOrSplitM_occupied_almost hm hl (hlSib_ok.2.2.2.trans hch.symm) hlSib_ok.1 hc
      simp only [TimeM.ret_bind]
      cases hres : (mergeOrSplitM m l lSib.2 c').ret with
      | single merged =>
        rw [hres] at hms
        simp only [TimeM.ret_pure]
        have hlen_l : lRestRev.length + 1 = left.length := by
          have := congrArg List.length hleft_eq; simp at this; omega
        refine ⟨by simp; omega, by simp; omega, ?_, ?_, ?_⟩
        · intro e he
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with (he | rfl) | he
          · have h := hL e (by rw [hleft_eq]; exact List.mem_append_left _ he)
            exact ⟨h.1, h.2.1, h.2.2.1⟩
          · exact ⟨hms.1, rfl, rfl⟩
          · have h := hR e he; exact ⟨h.1, h.2.1, h.2.2.1⟩
        · intro e he
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with (he | rfl) | he
          · exact (hL e (by rw [hleft_eq]; exact List.mem_append_left _ he)).2.2.2
          · exact hms.2.1.trans hlSib_ok.2.2.2
          · exact (hR e he).2.2.2
        · rw [hleft_eq]
          simp [toBitsList_append, mkEntry_snd, hms.2.2, List.append_assoc]
      | split a b =>
        rw [hres] at hms
        simp only [TimeM.ret_pure]
        have hlen_l : lRestRev.length + 1 = left.length := by
          have := congrArg List.length hleft_eq; simp at this; omega
        refine ⟨by simp; omega, by simp; omega, ?_, ?_, ?_⟩
        · intro e he
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with (he | rfl | rfl) | he
          · have h := hL e (by rw [hleft_eq]; exact List.mem_append_left _ he)
            exact ⟨h.1, h.2.1, h.2.2.1⟩
          · exact ⟨hms.1, rfl, rfl⟩
          · exact ⟨hms.2.1, rfl, rfl⟩
          · have h := hR e he; exact ⟨h.1, h.2.1, h.2.2.1⟩
        · intro e he
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with (he | rfl | rfl) | he
          · exact (hL e (by rw [hleft_eq]; exact List.mem_append_left _ he)).2.2.2
          · exact hms.2.2.1.trans hlSib_ok.2.2.2
          · exact hms.2.2.2.1.trans hlSib_ok.2.2.2
          · exact (hR e he).2.2.2
        · rw [hleft_eq]
          simp [toBitsList_append, mkEntry_snd, ← List.append_assoc, hms.2.2.2.2]

private theorem update0ListM_spec {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    (leftRev rest : List Entry) (pos h0 : ℕ)
    (hnonempty : 2 ≤ leftRev.length + rest.length)
    (hp1 : 1 ≤ pos) (hp2 : pos ≤ (rest.map (·.1.num)).sum)
    (hL : ∀ e ∈ leftRev, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount ∧
      e.2.height = h0)
    (hR : ∀ e ∈ rest, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount ∧
      e.2.height = h0)
    (hrec : ∀ e ∈ rest, ∀ k, 1 ≤ k → k ≤ e.2.bitLen →
      let c' := (update0RecM m l e.2 k).ret
      AlmostOccupied m l c' ∧ c'.height = e.2.height ∧ c'.toBits = bvUpdate e.2.toBits k false) :
    let es' := (update0RecM.update0ListM m l leftRev rest pos).ret
    leftRev.length + rest.length - 1 ≤ es'.length ∧ es'.length ≤ leftRev.length + rest.length ∧
    (∀ e ∈ es', Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount) ∧
    (∀ e ∈ es', e.2.height = h0) ∧
    toBits.toBitsList es' =
      toBits.toBitsList leftRev.reverse ++ bvUpdate (toBits.toBitsList rest) pos false := by
  induction rest generalizing leftRev pos with
  | nil => simp at hp2; omega
  | cons e tl ih =>
    have he := hR e List.mem_cons_self
    have he_len : e.2.toBits.length = e.1.num := by rw [he.1.toBits_length, ← he.2.1]
    dsimp only [update0RecM.update0ListM, TimeM.ret_bind]
    by_cases hle : pos ≤ e.1.num
    · simp only [hle, ↓reduceIte, TimeM.ret_bind]
      have hr := hrec e List.mem_cons_self pos hp1 (by rw [← he.2.1]; exact hle)
      have hreb := rebalanceAtM_spec hm hl leftRev.reverse (update0RecM m l e.2 pos).ret tl h0
        (by simp; simp at hnonempty; omega)
        (fun x hx => hL x (List.mem_reverse.mp hx))
        (fun x hx => hR x (List.mem_cons_of_mem _ hx))
        hr.1 (hr.2.1.trans he.2.2.2)
      refine ⟨by simp at hreb ⊢; omega, by simp at hreb ⊢; omega,
        hreb.2.2.1, hreb.2.2.2.1, ?_⟩
      rw [hreb.2.2.2.2, hr.2.2, List.append_assoc, toBitsList_cons,
        bvUpdate_append_left hp1 (by omega)]
    · simp only [hle, ↓reduceIte]
      simp only [List.map_cons, List.sum_cons] at hp2
      have hsub := ih (e :: leftRev) (pos - e.1.num)
        (by simp at hnonempty ⊢; omega) (by omega) (by omega)
        (fun x hx => by
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact he
          · exact hL x hx')
        (fun x hx => hR x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrec x (List.mem_cons_of_mem _ hx))
      have hlen_r : (toBits.toBitsList tl).length = (tl.map (·.1.num)).sum :=
        toBitsList_length_eq_sum (fun x hx =>
          ⟨(hR x (List.mem_cons_of_mem _ hx)).1, (hR x (List.mem_cons_of_mem _ hx)).2.1⟩)
      refine ⟨by simp at hsub ⊢; omega, by simp at hsub ⊢; omega,
        hsub.2.2.1, hsub.2.2.2.1, ?_⟩
      rw [hsub.2.2.2.2]
      simp only [List.reverse_cons, toBitsList_append, toBitsList_cons, toBitsList_nil,
        List.append_nil, List.append_assoc]
      congr 1
      rw [← he_len, bvUpdate_append_right (by omega) (by omega)]

private theorem length_filter_ne_ge_of_pairwise_lt {ones : List ℕ}
    (hs : ones.Pairwise (· < ·)) (i : ℕ) :
    ones.length - 1 ≤ (ones.filter (· ≠ i)).length := by
  induction ones with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hs
    by_cases hx : x = i
    · subst hx
      have hfilt : xs.filter (· ≠ x) = xs :=
        List.filter_eq_self.mpr (fun y hy => decide_eq_true (by have := hs.1 y hy; omega))
      rw [List.filter_cons, decide_eq_false (not_not.mpr rfl)]
      simp only [Bool.false_eq_true, ↓reduceIte, hfilt, List.length_cons, Nat.add_sub_cancel]
      exact le_rfl
    · have := ih hs.2
      rw [List.filter_cons, decide_eq_true hx]
      simp only [↓reduceIte, List.length_cons]
      omega

theorem update0RecM_occupied {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l) {t : SparseBVTree}
    (h : Occupied m l t) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ t.bitLen) :
    let t' := (update0RecM m l t i).ret
    AlmostOccupied m l t' ∧ t'.height = t.height ∧ t'.toBits = bvUpdate t.toBits i false := by
  match t with
  | leaf len ones =>
    rw [occupied_leaf_iff] at h
    dsimp only [update0RecM]
    have hpw : (ones.filter (· ≠ i)).Pairwise (· < ·) := h.1.1.filter _
    have hb : ∀ p ∈ ones.filter (· ≠ i), 1 ≤ p ∧ p ≤ len := fun p hp =>
      h.1.2.1 p (List.mem_of_mem_filter hp)
    have hle : (ones.filter (· ≠ i)).length ≤ l :=
      (List.length_filter_le _ _).trans h.1.2.2
    have hge : ones.length - 1 ≤ (ones.filter (· ≠ i)).length :=
      length_filter_ne_ge_of_pairwise_lt h.1.1 i
    refine ⟨⟨⟨hpw, hb, hle⟩, by have := h.2; omega⟩, rfl, sparseLeafToBits_erase hi1 hi2⟩
  | node [] =>
    rw [occupied_node_iff] at h
    simp at h; omega
  | node (e₀ :: rest) =>
    rw [occupied_node_iff] at h
    have hne : e₀ :: rest ≠ [] := List.cons_ne_nil _ _
    have hht : (node (e₀ :: rest)).height = e₀.2.height + 1 :=
      height_node_of_const hne (fun x hx => h.2.2.2 x hx e₀ List.mem_cons_self)
    have hsub := update0ListM_spec hm hl [] (e₀ :: rest) i e₀.2.height
      (by simp only [List.length_nil, Nat.zero_add]; have := h.1; omega) hi1 hi2 (by simp)
      (fun x hx => ⟨(h.2.2.1 x hx).1, (h.2.2.1 x hx).2.1, (h.2.2.1 x hx).2.2,
        h.2.2.2 x hx e₀ List.mem_cons_self⟩)
      (fun x hx k hk1 hk2 => update0RecM_occupied hm hl (h.2.2.1 x hx).1 hk1 hk2)
    have hret : (update0RecM m l (node (e₀ :: rest)) i).ret =
        node (update0RecM.update0ListM m l [] (e₀ :: rest) i).ret := rfl
    dsimp only
    rw [hret]
    set es' := (update0RecM.update0ListM m l [] (e₀ :: rest) i).ret
    have hlen_lo : (e₀ :: rest).length - 1 ≤ es'.length := by
      simpa only [List.length_nil, Nat.zero_add] using hsub.1
    have hlen_hi : es'.length ≤ (e₀ :: rest).length := by
      simpa only [List.length_nil, Nat.zero_add] using hsub.2.1
    have hne' : es' ≠ [] := by
      intro h0; rw [h0] at hlen_lo; simp only [List.length_nil] at hlen_lo; have := h.1; omega
    refine ⟨⟨by have := h.1; omega, by have := h.2.1; omega,
      hsub.2.2.1, fun a ha b hb => (hsub.2.2.2.1 a ha).trans (hsub.2.2.2.1 b hb).symm⟩,
      by rw [height_node_of_const hne' hsub.2.2.2.1, hht], ?_⟩
    simpa only [toBits_node, List.reverse_nil, toBitsList_nil, List.nil_append] using hsub.2.2.2.2
termination_by t
decreasing_by exact sizeOf_child_lt hx

/-- Exact functional correctness and invariant preservation of `update0M`. -/
theorem update0M_spec {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l) {t : SparseBVTree}
    (h : RootValid m l t) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ t.bitLen) :
    let t' := (update0M m l t i).ret
    RootValid m l t' ∧ t'.height ≤ t.height ∧ t'.toBits = bvUpdate t.toBits i false := by
  dsimp only [update0M, TimeM.ret_bind]
  cases t with
  | leaf len ones =>
    simp only [update0RecM, TimeM.ret_pure]
    refine ⟨⟨h.1.filter _, fun p hp => h.2.1 p (List.mem_of_mem_filter hp),
      (List.length_filter_le _ _).trans h.2.2⟩, le_rfl, sparseLeafToBits_erase hi1 hi2⟩
  | node entries =>
    cases entries with
    | nil => exact absurd rfl h.node_ne_nil
    | cons e₀ rest =>
      have hne : e₀ :: rest ≠ [] := List.cons_ne_nil _ _
      have hht : (node (e₀ :: rest)).height = e₀.2.height + 1 :=
        height_node_of_const hne (fun x hx => h.2.2.2 x hx e₀ List.mem_cons_self)
      have hsub := update0ListM_spec hm hl [] (e₀ :: rest) i e₀.2.height
        (by simp only [List.length_nil, Nat.zero_add]; exact h.1) hi1 hi2 (by simp)
        (fun x hx => ⟨(h.2.2.1 x hx).1, (h.2.2.1 x hx).2.1, (h.2.2.1 x hx).2.2,
          h.2.2.2 x hx e₀ List.mem_cons_self⟩)
        (fun x hx k hk1 hk2 => update0RecM_occupied hm hl (h.2.2.1 x hx).1 hk1 hk2)
      have hret : (update0RecM m l (node (e₀ :: rest)) i).ret =
          node (update0RecM.update0ListM m l [] (e₀ :: rest) i).ret := rfl
      rw [hret]
      set es' := (update0RecM.update0ListM m l [] (e₀ :: rest) i).ret
      have hlen_lo : (e₀ :: rest).length - 1 ≤ es'.length := by
        simpa only [List.length_nil, Nat.zero_add] using hsub.1
      have hlen_hi : es'.length ≤ (e₀ :: rest).length := by
        simpa only [List.length_nil, Nat.zero_add] using hsub.2.1
      cases hes' : es' with
      | nil =>
        rw [hes'] at hlen_lo; simp only [List.length_nil] at hlen_lo; have := h.1; omega
      | cons e₁ rest' =>
        cases rest' with
        | nil =>
          rw [hes'] at hsub
          simp only [TimeM.ret_pure]
          have he₁ := hsub.2.2.1 e₁ List.mem_cons_self
          have he₁_h := hsub.2.2.2.1 e₁ List.mem_cons_self
          refine ⟨he₁.1.rootValid hm, by rw [he₁_h, hht]; omega, ?_⟩
          simpa [toBits_node, toBitsList_cons, toBitsList_nil] using hsub.2.2.2.2
        | cons e₂ tl' =>
          rw [hes'] at hsub hlen_hi
          simp only [TimeM.ret_pure]
          have hht' : (node (e₁ :: e₂ :: tl')).height = e₀.2.height + 1 :=
            height_node_of_const (List.cons_ne_nil _ _) hsub.2.2.2.1
          refine ⟨⟨by simp, by have := h.2.1; omega, hsub.2.2.1,
            fun a ha b hb => (hsub.2.2.2.1 a ha).trans (hsub.2.2.2.1 b hb).symm⟩,
            by rw [hht', hht], ?_⟩
          simpa only [toBits_node, List.reverse_nil, toBitsList_nil, List.nil_append] using
            hsub.2.2.2.2

private def nodeCap (m l : ℕ) : SparseBVTree → Prop
  | leaf _ os => os.length ≤ l
  | node es => es.length ≤ m

private theorem rebalanceAtM_time_le {m l : ℕ} (left : List Entry) (c' : SparseBVTree)
    (right : List Entry)
    (hL : ∀ e ∈ left, nodeCap m l e.2)
    (hR : ∀ e ∈ right, nodeCap m l e.2)
    (hc : nodeCap m l c') :
    (rebalanceAtM m l left c' right).time ≤ 4 * (m + l) + 1 := by
  unfold rebalanceAtM
  cases isUnderfull m l c'
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hrev : left.reverse with
    | nil =>
      cases right with
      | nil => simp
      | cons rSib rRest =>
        simp only [TimeM.time_bind]
        have ht := mergeOrSplitM_time_le hc (hR rSib List.mem_cons_self)
        cases hres : (mergeOrSplitM m l c' rSib.2).ret <;> simp <;> omega
    | cons lSib lRestRev =>
      simp only [TimeM.time_bind]
      have hlSib : lSib ∈ left := List.mem_reverse.mp (by rw [hrev]; exact List.mem_cons_self)
      have ht := mergeOrSplitM_time_le (hL lSib hlSib) hc
      cases hres : (mergeOrSplitM m l lSib.2 c').ret <;> simp <;> omega

private theorem occupied_cap {m l : ℕ} {t : SparseBVTree} (h : Occupied m l t) :
    nodeCap m l t := by
  cases t with
  | leaf _ _ => rw [occupied_leaf_iff] at h; exact h.1.2.2
  | node _ => rw [occupied_node_iff] at h; exact h.2.1

private theorem almostOccupied_cap {m l : ℕ} {t : SparseBVTree} (h : AlmostOccupied m l t) :
    nodeCap m l t := by
  cases t with
  | leaf _ _ => exact h.1.2.2
  | node _ => exact h.2.1

private theorem update0ListM_time {m l : ℕ}
    (leftRev rest : List Entry) (pos B : ℕ)
    (hL : ∀ e ∈ leftRev, Occupied m l e.2)
    (hR : ∀ e ∈ rest, Occupied m l e.2 ∧ e.1.num = e.2.bitLen)
    (hrec : ∀ e ∈ rest, ∀ k, 1 ≤ k →
      (update0RecM m l e.2 k).time ≤ B ∧
        (k ≤ e.2.bitLen → AlmostOccupied m l (update0RecM m l e.2 k).ret))
    (hp1 : 1 ≤ pos) :
    (update0RecM.update0ListM m l leftRev rest pos).time ≤ rest.length + B + (4 * (m + l) + 1) := by
  induction rest generalizing leftRev pos with
  | nil => simp [update0RecM.update0ListM]; omega
  | cons e tl ih =>
    unfold update0RecM.update0ListM
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have he := hR e List.mem_cons_self
    by_cases hle : pos ≤ e.1.num
    · simp only [hle, ↓reduceIte, TimeM.time_bind]
      have ⟨ht, hao⟩ := hrec e List.mem_cons_self pos hp1
      have hreb := rebalanceAtM_time_le leftRev.reverse (update0RecM m l e.2 pos).ret tl
        (fun x hx => occupied_cap (hL x (List.mem_reverse.mp hx)))
        (fun x hx => occupied_cap (hR x (List.mem_cons_of_mem _ hx)).1)
        (almostOccupied_cap (hao (by rw [← he.2]; exact hle)))
      omega
    · simp only [hle, ↓reduceIte]
      have hsub := ih (e :: leftRev) (pos - e.1.num)
        (fun x hx => by
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact he.1
          · exact hL x hx')
        (fun x hx => hR x (List.mem_cons_of_mem _ hx))
        (fun x hx => hrec x (List.mem_cons_of_mem _ hx))
        (by omega)
      omega

theorem update0RecM_time_le {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l) {t : SparseBVTree}
    (h : RootValid m l t) {i : ℕ} (hi1 : 1 ≤ i) :
    (update0RecM m l t i).time ≤ (5 * m + 4 * l + 1) * t.height := by
  match t with
  | leaf len ones =>
    simp only [update0RecM, height_leaf, Nat.mul_one]
    have := h.2.2; omega
  | node [] => exact absurd rfl h.node_ne_nil
  | node (e₀ :: rest) =>
    have htime : (update0RecM m l (node (e₀ :: rest)) i).time =
        (update0RecM.update0ListM m l [] (e₀ :: rest) i).time := by
      simp [update0RecM]
    rw [htime]
    have hsub := update0ListM_time [] (e₀ :: rest) i
      ((5 * m + 4 * l + 1) * ((node (e₀ :: rest)).height - 1))
      (by simp)
      (fun e he => ⟨(h.2.2.1 e he).1, (h.2.2.1 e he).2.1⟩)
      (fun e he k hk1 => by
        refine ⟨?_, fun hk2 => (update0RecM_occupied hm hl (h.2.2.1 e he).1 hk1 hk2).1⟩
        have ht := update0RecM_time_le hm hl ((h.2.2.1 e he).1.rootValid hm) hk1
        have hh := h.child_height he
        have : e.2.height = (node (e₀ :: rest)).height - 1 := by omega
        rwa [← this])
      hi1
    have hh : (node (e₀ :: rest)).height = ((node (e₀ :: rest)).height - 1) + 1 := by
      have := height_pos (node (e₀ :: rest)); omega
    have hmul : (5 * m + 4 * l + 1) * (node (e₀ :: rest)).height =
        (5 * m + 4 * l + 1) * ((node (e₀ :: rest)).height - 1) + (5 * m + 4 * l + 1) := by
      conv_lhs => rw [hh, Nat.mul_add, Nat.mul_one]
    have hlen := h.2.1
    omega
termination_by t
decreasing_by exact sizeOf_child_lt he

/-- Worst-case `O(height)` time bound for `update0M`. -/
theorem update0M_time_le {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l) {t : SparseBVTree}
    (h : RootValid m l t) {i : ℕ} (hi1 : 1 ≤ i) :
    (update0M m l t i).time ≤ (5 * m + 4 * l + 1) * t.height := by
  unfold update0M
  simp only [TimeM.time_bind]
  have ht := update0RecM_time_le hm hl h hi1
  cases hres : (update0RecM m l t i).ret with
  | leaf _ _ => simp; omega
  | node es =>
    cases es with
    | nil => simp; omega
    | cons e rest =>
      cases rest <;> simp <;> omega

end SparseBVTree

end Papers.arxiv_2308_11734
