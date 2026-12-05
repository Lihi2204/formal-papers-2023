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
# Join Operation on Sparse Dynamic B+-Tree Bit-Vectors

This module formalizes Algorithm 4 (`alg:join`, `main.tex:632-668`) and **Lemma 1**
(`main.tex:669-677`) of Brito et al. (`arXiv:2308.11734`): concatenating two balanced sparse
dynamic B+-tree bit-vectors in `O(|height(N₁) - height(N₂)| + 1)` worst-case time while
preserving the Prezza (2017) B+-tree balance and occupancy invariants.

## Main definitions

- `SparseBVTree.mergeOrGrowM`: merge two same-height trees or split them under a new 2-child root.
- `SparseBVTree.joinM`: Algorithm 4 (`alg:join`, `main.tex:632-653`).
- `SparseBVTree.JoinResOccupied`: invariant characterizing the output of `joinM` when the taller
  input is `Occupied`.

## Main results

- `SparseBVTree.joinM_occupied_left`, `SparseBVTree.joinM_occupied_right`: occupancy preservation
  when the taller input is `Occupied`.
- `SparseBVTree.joinM_rootValid`: full functional correctness (`toBits = t₁.toBits ++ t₂.toBits`)
  and `RootValid` preservation of Algorithm 4.
- `SparseBVTree.joinM_left_noGrow`, `SparseBVTree.joinM_right_noGrow`: no height growth when the
  taller root has `< m` children (needed for Algorithm 5 telescoping).
- `SparseBVTree.joinM_time_le`: **Lemma 1** (`main.tex:669-677`), worst-case time
  `O(|height(t₁) - height(t₂)| + 1)`.
-/

public section

namespace Papers.arxiv_2308_11734

open Cslib.Algorithms.Lean

namespace SparseBVTree

/-! ### Algorithm 4 (`alg:join`): `mergeOrGrowM` and `joinM` -/

/-- Merge two same-height nodes if their combined entries fit, or wrap their even split in a
new 2-child parent node (`mergeOrGrow`, Algorithm 4, `main.tex:636,657-658`). -/
@[expose] def mergeOrGrowM (m l : ℕ) (t₁ t₂ : SparseBVTree) : TimeM ℕ SparseBVTree := do
  let res ← mergeOrSplitM m l t₁ t₂
  match res with
  | .single t => pure t
  | .split a b =>
    TimeM.tick 1
    pure (node [mkEntry a, mkEntry b])

/-- Algorithm 4 (`alg:join`, `main.tex:632-653`): concatenate two balanced sparse dynamic
bit-vector trees `t₁` and `t₂` while preserving B+-tree balance and occupancy. -/
@[expose] def joinM (m l : ℕ) (t₁ t₂ : SparseBVTree) : TimeM ℕ SparseBVTree :=
  if t₁.height = t₂.height then
    mergeOrGrowM m l t₁ t₂
  else if t₁.height > t₂.height then
    match t₁ with
    | leaf _ _ => mergeOrGrowM m l t₁ t₂
    | node entries =>
      if hnil : entries = [] then
        pure t₂
      else do
        TimeM.tick (entries.length + 1)
        let init := entries.dropLast
        let last := entries.getLast hnil
        let r ← joinM m l last.2 t₂
        if r.height = (node entries).height then
          match init with
          | [] => pure r
          | _ :: _ => mergeOrGrowM m l (node init) r
        else
          pure (node (init ++ [mkEntry r]))
  else
    match t₂ with
    | leaf _ _ => mergeOrGrowM m l t₁ t₂
    | node entries =>
      match entries with
      | [] => pure t₁
      | first :: rest => do
        TimeM.tick 2
        let r' ← joinM m l t₁ first.2
        if r'.height = (node (first :: rest)).height then
          match rest with
          | [] => pure r'
          | _ :: _ => mergeOrGrowM m l r' (node rest)
        else
          pure (node (mkEntry r' :: rest))
termination_by sizeOf t₁ + sizeOf t₂
decreasing_by
  · have hmem : entries.getLast hnil ∈ entries := List.getLast_mem hnil
    have hlt := sizeOf_child_lt hmem
    omega
  · have hlt := sizeOf_child_lt (e := first) (es := first :: rest) List.mem_cons_self
    omega

/-- Invariant on the output of `joinM` when the taller input is `Occupied`: either an `Occupied`
tree of the same height `h`, or a 2-child root of height `h + 1` whose children are both
`Occupied` of height `h`. -/
@[expose] def JoinResOccupied (m l h : ℕ) (t : SparseBVTree) : Prop :=
  (t.height = h ∧ Occupied m l t) ∨
  (t.height = h + 1 ∧ ∃ c₁ c₂, t = node [mkEntry c₁, mkEntry c₂] ∧
    c₁.height = h ∧ c₂.height = h ∧ Occupied m l c₁ ∧ Occupied m l c₂)

private theorem node_two_height {a b : SparseBVTree} {h : ℕ}
    (ha : a.height = h) (hb : b.height = h) :
    (node [mkEntry a, mkEntry b]).height = h + 1 := by
  rw [height_node_of_const (by simp) (h := h)]
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> assumption

private theorem node_two_toBits (a b : SparseBVTree) :
    (node [mkEntry a, mkEntry b]).toBits = a.toBits ++ b.toBits := by
  simp [toBits_node, toBitsList_cons, toBitsList_nil, mkEntry_snd]

private theorem node_two_rootValid {m l h : ℕ} (hm : 3 ≤ m) {a b : SparseBVTree}
    (ha : Occupied m l a) (hb : Occupied m l b) (hha : a.height = h) (hhb : b.height = h) :
    RootValid m l (node [mkEntry a, mkEntry b]) := by
  refine ⟨by simp, by simp; omega, ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨ha, rfl, rfl⟩
    · exact ⟨hb, rfl, rfl⟩
  · intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp only [mkEntry_snd, hha, hhb]

private theorem mem_of_mem_dropLast {α : Type*} {xs : List α} {x : α} (h : x ∈ xs.dropLast) :
    x ∈ xs := by
  by_cases hnil : xs = []
  · subst hnil; simp at h
  · rw [← List.dropLast_append_getLast hnil]
    exact List.mem_append_left _ h

private theorem mergeOrGrowM_occupied_spec {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t₁ t₂ : SparseBVTree} (hh : t₁.height = t₂.height)
    (h₁ : match t₁ with
      | leaf len ones => LeafValid l len ones
      | node es => es.length ≤ m ∧
          (∀ e ∈ es, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount) ∧
          (∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁.2.height = e₂.2.height) ∧ es ≠ [])
    (h₂ : match t₂ with
      | leaf len ones => LeafValid l len ones
      | node es => es.length ≤ m ∧
          (∀ e ∈ es, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount) ∧
          (∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁.2.height = e₂.2.height) ∧ es ≠ [])
    (hmin : match t₁, t₂ with
      | leaf _ o₁, leaf _ o₂ => (l + 1) / 2 ≤ o₁.length + o₂.length
      | node es₁, node es₂ => (m + 1) / 2 ≤ es₁.length + es₂.length
      | _, _ => True) :
    JoinResOccupied m l t₁.height (mergeOrGrowM m l t₁ t₂).ret ∧
      (mergeOrGrowM m l t₁ t₂).ret.toBits = t₁.toBits ++ t₂.toBits := by
  have hms := mergeOrSplitM_occupied_spec hm hl hh h₁ h₂ hmin
  dsimp only [mergeOrGrowM, TimeM.ret_bind]
  cases hres : (mergeOrSplitM m l t₁ t₂).ret with
  | single t =>
    rw [hres] at hms
    simp only [TimeM.ret_pure]
    exact ⟨Or.inl ⟨hms.2.1, hms.1⟩, hms.2.2⟩
  | split a b =>
    rw [hres] at hms
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    exact ⟨Or.inr ⟨node_two_height hms.2.2.1 hms.2.2.2.1,
      a, b, rfl, hms.2.2.1, hms.2.2.2.1, hms.1, hms.2.1⟩,
      (node_two_toBits a b).trans hms.2.2.2.2⟩

private theorem combined_leaf_valid_aux {len₁ len₂ : ℕ} {ones₁ ones₂ : List ℕ}
    (hs₁ : ones₁.Pairwise (· < ·)) (hb₁ : ∀ p ∈ ones₁, 1 ≤ p ∧ p ≤ len₁)
    (hs₂ : ones₂.Pairwise (· < ·)) (hb₂ : ∀ p ∈ ones₂, 1 ≤ p ∧ p ≤ len₂) :
    (ones₁ ++ ones₂.map (· + len₁)).Pairwise (· < ·) ∧
    (∀ p ∈ ones₁ ++ ones₂.map (· + len₁), 1 ≤ p ∧ p ≤ len₁ + len₂) := by
  constructor
  · rw [List.pairwise_append]
    refine ⟨hs₁, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact hs₂.imp fun {a b} hab => by omega
    · intro a ha b hb
      rw [List.mem_map] at hb
      rcases hb with ⟨q, hq, rfl⟩
      have ha' := hb₁ a ha; have hq' := hb₂ q hq; omega
  · intro p hp
    rw [List.mem_append, List.mem_map] at hp
    rcases hp with h | ⟨q, hq, rfl⟩
    · have := hb₁ p h; omega
    · have := hb₂ q hq; omega

private theorem mergeOrGrowM_rootValid_spec {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t₁ t₂ : SparseBVTree} (hh : t₁.height = t₂.height)
    (h₁ : RootValid m l t₁) (h₂ : RootValid m l t₂) :
    RootValid m l (mergeOrGrowM m l t₁ t₂).ret ∧
      t₁.height ≤ (mergeOrGrowM m l t₁ t₂).ret.height ∧
      (mergeOrGrowM m l t₁ t₂).ret.height ≤ t₁.height + 1 ∧
      (mergeOrGrowM m l t₁ t₂).ret.toBits = t₁.toBits ++ t₂.toBits := by
  cases t₁ with
  | leaf len₁ o₁ =>
    cases t₂ with
    | leaf len₂ o₂ =>
      have hcomb := combined_leaf_valid_aux h₁.1 h₁.2.1 h₂.1 h₂.2.1
      have hbits : sparseLeafToBits (len₁ + len₂) (o₁ ++ o₂.map (· + len₁)) =
          sparseLeafToBits len₁ o₁ ++ sparseLeafToBits len₂ o₂ :=
        (sparseLeafToBits_append h₁.2.1 h₂.2.1).symm
      dsimp only [mergeOrGrowM, TimeM.ret_bind]
      rw [mergeOrSplitM_leaf_leaf_ret]
      dsimp only
      by_cases hfit : (o₁ ++ o₂.map (· + len₁)).length ≤ l
      · simp only [hfit, ↓reduceIte, TimeM.ret_pure]
        exact ⟨⟨hcomb.1, hcomb.2, hfit⟩, le_rfl, by simp, hbits⟩
      · simp only [hfit, ↓reduceIte]
        set combined := o₁ ++ o₂.map (· + len₁)
        have hclen : combined.length = o₁.length + o₂.length := by simp [combined]
        have hlen_le : combined.length ≤ 2 * l := by have := h₁.2.2; have := h₂.2.2; omega
        have hsp := splitSparseLeaf_spec hcomb.1 hcomb.2 (mid := combined.length / 2)
          (by omega) (by omega)
        cases hsp_eq : splitSparseLeaf (len₁ + len₂) combined (combined.length / 2) with
        | mk p₁ p₂ =>
          cases p₁ with
          | mk l₁ a₁ =>
            cases p₂ with
            | mk l₂ a₂ =>
              rw [hsp_eq] at hsp
              rcases hsp with ⟨lpw, lb, llen, rpw, rb, rlen, hcat⟩
              dsimp only at lpw lb llen rpw rb rlen hcat ⊢
              simp only [TimeM.ret_bind, TimeM.ret_pure]
              have hoa : Occupied m l (leaf l₁ a₁) := by
                rw [occupied_leaf_iff]; exact ⟨⟨lpw, lb, by omega⟩, by omega⟩
              have hob : Occupied m l (leaf l₂ a₂) := by
                rw [occupied_leaf_iff]; exact ⟨⟨rpw, rb, by omega⟩, by omega⟩
              refine ⟨node_two_rootValid hm hoa hob rfl rfl, ?_, ?_, ?_⟩
              · rw [node_two_height (a := leaf l₁ a₁) (b := leaf l₂ a₂) (h := 1) rfl rfl]; simp
              · rw [node_two_height (a := leaf l₁ a₁) (b := leaf l₂ a₂) (h := 1) rfl rfl]; simp
              · exact (node_two_toBits _ _).trans (hcat.trans hbits)
    | node es₂ =>
      exfalso
      have hne : es₂ ≠ [] := h₂.node_ne_nil
      obtain ⟨e₀, _, he₀⟩ := List.exists_cons_of_ne_nil hne
      have hht := height_node_of_const hne
        (fun x hx => h₂.2.2.2 x hx e₀ (by rw [he₀]; exact List.mem_cons_self))
      have := height_pos e₀.2
      simp only [height_leaf] at hh; omega
  | node es₁ =>
    cases t₂ with
    | leaf len₂ o₂ =>
      exfalso
      have hne : es₁ ≠ [] := h₁.node_ne_nil
      obtain ⟨e₀, _, he₀⟩ := List.exists_cons_of_ne_nil hne
      have hht := height_node_of_const hne
        (fun x hx => h₁.2.2.2 x hx e₀ (by rw [he₀]; exact List.mem_cons_self))
      have := height_pos e₀.2
      simp only [height_leaf] at hh; omega
    | node es₂ =>
      have hne₁ : es₁ ≠ [] := h₁.node_ne_nil
      have hne₂ : es₂ ≠ [] := h₂.node_ne_nil
      obtain ⟨e₁, _, he₁⟩ := List.exists_cons_of_ne_nil hne₁
      obtain ⟨e₂, _, he₂⟩ := List.exists_cons_of_ne_nil hne₂
      have hht₁ : (node es₁).height = e₁.2.height + 1 :=
        height_node_of_const hne₁
          (fun x hx => h₁.2.2.2 x hx e₁ (by rw [he₁]; exact List.mem_cons_self))
      have hht₂ : (node es₂).height = e₂.2.height + 1 :=
        height_node_of_const hne₂
          (fun x hx => h₂.2.2.2 x hx e₂ (by rw [he₂]; exact List.mem_cons_self))
      have heq_ch : e₁.2.height = e₂.2.height := by omega
      have hall_ch : ∀ e ∈ es₁ ++ es₂,
          Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount := by
        intro e he
        rw [List.mem_append] at he
        rcases he with he | he
        · exact h₁.2.2.1 e he
        · exact h₂.2.2.1 e he
      have hall_ht : ∀ e ∈ es₁ ++ es₂, e.2.height = e₁.2.height := by
        intro e he
        rw [List.mem_append] at he
        rcases he with he | he
        · exact h₁.2.2.2 e he e₁ (by rw [he₁]; exact List.mem_cons_self)
        · exact (h₂.2.2.2 e he e₂ (by rw [he₂]; exact List.mem_cons_self)).trans heq_ch.symm
      dsimp only [mergeOrGrowM, TimeM.ret_bind]
      rw [mergeOrSplitM_node_node_ret]
      dsimp only
      by_cases hfit : (es₁ ++ es₂).length ≤ m
      · simp only [hfit, ↓reduceIte, TimeM.ret_pure]
        have hne : es₁ ++ es₂ ≠ [] := by simp [hne₁]
        have hht_eq : (node (es₁ ++ es₂)).height = (node es₁).height := by
          rw [height_node_of_const hne hall_ht, hht₁]
        refine ⟨⟨by simp; have := h₁.1; omega, hfit, hall_ch,
          fun a ha b hb => (hall_ht a ha).trans (hall_ht b hb).symm⟩,
          hht_eq.ge, by omega, toBitsList_append es₁ es₂⟩
      · simp only [hfit, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
        set combined := es₁ ++ es₂
        set mid := combined.length / 2
        have hle2m : combined.length ≤ 2 * m := by
          have := h₁.2.1; have := h₂.2.1; simp [combined]; omega
        have hneL : combined.take mid ≠ [] := by
          intro h0; have := congrArg List.length h0
          simp only [List.length_take, List.length_nil] at this; omega
        have hneR : combined.drop mid ≠ [] := by
          intro h0; have := congrArg List.length h0
          simp only [List.length_drop, List.length_nil] at this; omega
        have hhtL : (node (combined.take mid)).height = (node es₁).height := by
          rw [height_node_of_const hneL (fun e he => hall_ht e (List.mem_of_mem_take he)), hht₁]
        have hhtR : (node (combined.drop mid)).height = (node es₁).height := by
          rw [height_node_of_const hneR (fun e he => hall_ht e (List.mem_of_mem_drop he)), hht₁]
        have hoL : Occupied m l (node (combined.take mid)) := by
          rw [occupied_node_iff]
          exact ⟨by simp; omega, by simp; omega,
            fun e he => hall_ch e (List.mem_of_mem_take he),
            fun a ha b hb => (hall_ht a (List.mem_of_mem_take ha)).trans
              (hall_ht b (List.mem_of_mem_take hb)).symm⟩
        have hoR : Occupied m l (node (combined.drop mid)) := by
          rw [occupied_node_iff]
          exact ⟨by simp; omega, by simp; omega,
            fun e he => hall_ch e (List.mem_of_mem_drop he),
            fun a ha b hb => (hall_ht a (List.mem_of_mem_drop ha)).trans
              (hall_ht b (List.mem_of_mem_drop hb)).symm⟩
        refine ⟨node_two_rootValid hm hoL hoR hhtL hhtR,
          by rw [node_two_height hhtL hhtR]; omega,
          by rw [node_two_height hhtL hhtR], ?_⟩
        rw [node_two_toBits]
        change toBits.toBitsList (combined.take mid) ++ toBits.toBitsList (combined.drop mid) =
          toBits.toBitsList es₁ ++ toBits.toBitsList es₂
        rw [← toBitsList_append, List.take_append_drop, toBitsList_append]

/-- Helper: when joining an `Occupied` tree `t₁` on the left with a `RootValid` tree `t₂` of
height `≤ t₁.height`, the output satisfies `JoinResOccupied m l t₁.height`. -/
theorem joinM_occupied_left {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t₁ t₂ : SparseBVTree} (h₁ : Occupied m l t₁) (h₂ : RootValid m l t₂)
    (hh : t₂.height ≤ t₁.height) :
    JoinResOccupied m l t₁.height (joinM m l t₁ t₂).ret ∧
      (joinM m l t₁ t₂).ret.toBits = t₁.toBits ++ t₂.toBits := by
  unfold joinM
  by_cases heq : t₁.height = t₂.height
  · simp only [heq, ↓reduceIte]
    cases t₁ with
    | leaf len₁ o₁ =>
      rw [occupied_leaf_iff] at h₁
      cases t₂ with
      | leaf len₂ o₂ =>
        simpa [heq] using mergeOrGrowM_occupied_spec (t₁ := leaf len₁ o₁) (t₂ := leaf len₂ o₂)
          hm hl heq h₁.1 h₂ (by have := h₁.2; omega)
      | node es₂ =>
        have hne₂ : es₂ ≠ [] := h₂.node_ne_nil
        simpa [heq] using mergeOrGrowM_occupied_spec (t₁ := leaf len₁ o₁) (t₂ := node es₂)
          hm hl heq h₁.1 ⟨h₂.2.1, h₂.2.2.1, h₂.2.2.2, hne₂⟩ trivial
    | node es₁ =>
      rw [occupied_node_iff] at h₁
      have hne₁ : es₁ ≠ [] := by intro h0; subst h0; simp at h₁; omega
      cases t₂ with
      | leaf len₂ o₂ =>
        simpa [heq] using mergeOrGrowM_occupied_spec (t₁ := node es₁) (t₂ := leaf len₂ o₂)
          hm hl heq ⟨h₁.2.1, h₁.2.2.1, h₁.2.2.2, hne₁⟩ h₂ trivial
      | node es₂ =>
        have hne₂ : es₂ ≠ [] := h₂.node_ne_nil
        simpa [heq] using mergeOrGrowM_occupied_spec (t₁ := node es₁) (t₂ := node es₂)
          hm hl heq ⟨h₁.2.1, h₁.2.2.1, h₁.2.2.2, hne₁⟩ ⟨h₂.2.1, h₂.2.2.1, h₂.2.2.2, hne₂⟩
          (by have := h₁.1; omega)
  · have hgt : t₁.height > t₂.height := by omega
    simp only [heq, hgt, ↓reduceIte]
    cases ht₁ : t₁ with
    | leaf len₁ o₁ =>
      subst ht₁; have := height_pos t₂; simp at hgt; omega
    | node entries =>
      rw [ht₁, occupied_node_iff] at h₁
      have hne : entries ≠ [] := by intro h0; subst h0; simp at h₁; omega
      simp only [hne, ↓reduceDIte, TimeM.ret_bind]
      have hlast_mem : entries.getLast hne ∈ entries := List.getLast_mem hne
      have hlast := h₁.2.2.1 _ hlast_mem
      have hht_node : (node entries).height = (entries.getLast hne).2.height + 1 :=
        height_node_of_const hne (fun e he => h₁.2.2.2 e he _ hlast_mem)
      have hsub := joinM_occupied_left hm hl hlast.1 h₂ (by rw [ht₁] at hgt; omega)
      set r := (joinM m l (entries.getLast hne).2 t₂).ret
      have hinit_len : entries.dropLast.length + 1 = entries.length := by
        rw [List.length_dropLast]; have := h₁.1; omega
      have hinit_ne : entries.dropLast ≠ [] := by
        intro h0; rw [h0] at hinit_len; simp at hinit_len; have := h₁.1; omega
      have hinit_ch : ∀ e ∈ entries.dropLast,
          Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount :=
        fun e he => h₁.2.2.1 e (mem_of_mem_dropLast he)
      have hinit_ht : ∀ e ∈ entries.dropLast, e.2.height = (entries.getLast hne).2.height :=
        fun e he => h₁.2.2.2 e (mem_of_mem_dropLast he) _ hlast_mem
      have hht_init : (node entries.dropLast).height = (node entries).height := by
        rw [height_node_of_const hinit_ne hinit_ht, hht_node]
      have hbits_ent : (node entries).toBits =
          toBits.toBitsList entries.dropLast ++ (entries.getLast hne).2.toBits := by
        conv_lhs => rw [← List.dropLast_append_getLast hne]
        simp [toBits_node, toBitsList_append, toBitsList_cons, toBitsList_nil]
      rcases hsub.1 with ⟨hrh, hro⟩ | ⟨hrh, c₁, c₂, hreq, hc₁h, hc₂h, hc₁o, hc₂o⟩
      · have hne_h : r.height ≠ (node entries).height := by omega
        simp only [hne_h, ↓reduceIte, TimeM.ret_pure]
        have hne_out : entries.dropLast ++ [mkEntry r] ≠ [] := by simp
        have hall_out : ∀ e ∈ entries.dropLast ++ [mkEntry r],
            Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount := by
          intro e he
          rw [List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · exact hinit_ch e he
          · exact ⟨hro, rfl, rfl⟩
        have hht_out : ∀ e ∈ entries.dropLast ++ [mkEntry r],
            e.2.height = (entries.getLast hne).2.height := by
          intro e he
          rw [List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · exact hinit_ht e he
          · exact hrh
        refine ⟨Or.inl ⟨by rw [height_node_of_const hne_out hht_out, hht_node], ?_⟩, ?_⟩
        · rw [occupied_node_iff]
          exact ⟨by simp; have := h₁.1; omega, by simp; have := h₁.2.1; omega, hall_out,
            fun a ha b hb => (hht_out a ha).trans (hht_out b hb).symm⟩
        · rw [hbits_ent, List.append_assoc, ← hsub.2]
          simp [toBits_node, toBitsList_append, toBitsList_cons, toBitsList_nil, mkEntry_snd]
      · have heq_h : r.height = (node entries).height := by omega
        simp only [heq_h, ↓reduceIte]
        cases hinit_cases : entries.dropLast with
        | nil => exact absurd hinit_cases hinit_ne
        | cons i₀ irest =>
          dsimp only
          rw [← hinit_cases, hreq]
          have hr_ne : [mkEntry c₁, mkEntry c₂] ≠ [] := by simp
          have hmg := mergeOrGrowM_occupied_spec (t₁ := node entries.dropLast)
            (t₂ := node [mkEntry c₁, mkEntry c₂]) hm hl
            (by rw [← hreq]; exact hht_init.trans heq_h.symm)
            ⟨by have := h₁.2.1; omega, hinit_ch,
              fun a ha b hb => (hinit_ht a ha).trans (hinit_ht b hb).symm, hinit_ne⟩
            (by
              refine ⟨by simp; omega, ?_, ?_, hr_ne⟩
              · intro e he
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl
                · exact ⟨hc₁o, rfl, rfl⟩
                · exact ⟨hc₂o, rfl, rfl⟩
              · intro a ha b hb
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
                rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
                  simp only [mkEntry_snd, hc₁h, hc₂h])
            (by have := h₁.1; simp; omega)
          rw [hht_init] at hmg
          refine ⟨hmg.1, ?_⟩
          rw [hmg.2, ← hreq, hbits_ent, List.append_assoc, ← hsub.2]
          rfl
termination_by sizeOf t₁ + sizeOf t₂
decreasing_by
  rw [ht₁]
  have hlt := sizeOf_child_lt hlast_mem
  omega

/-- Symmetric helper: when joining a `RootValid` tree `t₁` on the left with an `Occupied` tree
`t₂` of height `≥ t₁.height`, the output satisfies `JoinResOccupied m l t₂.height`. -/
theorem joinM_occupied_right {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t₁ t₂ : SparseBVTree} (h₁ : RootValid m l t₁) (h₂ : Occupied m l t₂)
    (hh : t₁.height ≤ t₂.height) :
    JoinResOccupied m l t₂.height (joinM m l t₁ t₂).ret ∧
      (joinM m l t₁ t₂).ret.toBits = t₁.toBits ++ t₂.toBits := by
  unfold joinM
  by_cases heq : t₁.height = t₂.height
  · simp only [heq, ↓reduceIte]
    cases t₁ with
    | leaf len₁ o₁ =>
      cases t₂ with
      | leaf len₂ o₂ =>
        rw [occupied_leaf_iff] at h₂
        simpa [heq] using mergeOrGrowM_occupied_spec (t₁ := leaf len₁ o₁) (t₂ := leaf len₂ o₂)
          hm hl heq h₁ h₂.1 (by have := h₂.2; omega)
      | node es₂ =>
        rw [occupied_node_iff] at h₂
        have hne₂ : es₂ ≠ [] := by intro h0; subst h0; simp at h₂; omega
        simpa [heq] using mergeOrGrowM_occupied_spec (t₁ := leaf len₁ o₁) (t₂ := node es₂)
          hm hl heq h₁ ⟨h₂.2.1, h₂.2.2.1, h₂.2.2.2, hne₂⟩ trivial
    | node es₁ =>
      have hne₁ : es₁ ≠ [] := h₁.node_ne_nil
      cases t₂ with
      | leaf len₂ o₂ =>
        rw [occupied_leaf_iff] at h₂
        simpa [heq] using mergeOrGrowM_occupied_spec (t₁ := node es₁) (t₂ := leaf len₂ o₂)
          hm hl heq ⟨h₁.2.1, h₁.2.2.1, h₁.2.2.2, hne₁⟩ h₂.1 trivial
      | node es₂ =>
        rw [occupied_node_iff] at h₂
        have hne₂ : es₂ ≠ [] := by intro h0; subst h0; simp at h₂; omega
        simpa [heq] using mergeOrGrowM_occupied_spec (t₁ := node es₁) (t₂ := node es₂)
          hm hl heq ⟨h₁.2.1, h₁.2.2.1, h₁.2.2.2, hne₁⟩ ⟨h₂.2.1, h₂.2.2.1, h₂.2.2.2, hne₂⟩
          (by have := h₂.1; omega)
  · have hnot : ¬ t₁.height > t₂.height := by omega
    simp only [heq, hnot, ↓reduceIte]
    cases ht₂ : t₂ with
    | leaf len₂ o₂ =>
      subst ht₂; have := height_pos t₁; simp at heq hh; omega
    | node entries =>
      rw [ht₂, occupied_node_iff] at h₂
      cases entries with
      | nil => simp at h₂; omega
      | cons first rest =>
        simp only [TimeM.ret_bind]
        have hfirst := h₂.2.2.1 first List.mem_cons_self
        have hne : first :: rest ≠ [] := List.cons_ne_nil _ _
        have hht_node : (node (first :: rest)).height = first.2.height + 1 :=
          height_node_of_const hne (fun e he => h₂.2.2.2 e he first List.mem_cons_self)
        have hsub := joinM_occupied_right hm hl h₁ hfirst.1 (by rw [ht₂] at heq hh; omega)
        set r' := (joinM m l t₁ first.2).ret
        have hrest_ne : rest ≠ [] := by intro h0; subst h0; simp at h₂; omega
        have hrest_ch : ∀ e ∈ rest,
            Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount :=
          fun e he => h₂.2.2.1 e (List.mem_cons_of_mem _ he)
        have hrest_ht : ∀ e ∈ rest, e.2.height = first.2.height :=
          fun e he => h₂.2.2.2 e (List.mem_cons_of_mem _ he) first List.mem_cons_self
        have hht_rest : (node rest).height = (node (first :: rest)).height := by
          rw [height_node_of_const hrest_ne hrest_ht, hht_node]
        rcases hsub.1 with ⟨hrh, hro⟩ | ⟨hrh, c₁, c₂, hreq, hc₁h, hc₂h, hc₁o, hc₂o⟩
        · have hne_h : r'.height ≠ (node (first :: rest)).height := by omega
          simp only [hne_h, ↓reduceIte, TimeM.ret_pure]
          have hall_out : ∀ e ∈ mkEntry r' :: rest,
              Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount := by
            intro e he
            rw [List.mem_cons] at he
            rcases he with rfl | he
            · exact ⟨hro, rfl, rfl⟩
            · exact hrest_ch e he
          have hht_out : ∀ e ∈ mkEntry r' :: rest, e.2.height = first.2.height := by
            intro e he
            rw [List.mem_cons] at he
            rcases he with rfl | he
            · exact hrh
            · exact hrest_ht e he
          refine ⟨Or.inl
            ⟨by rw [height_node_of_const (List.cons_ne_nil _ _) hht_out, hht_node], ?_⟩, ?_⟩
          · rw [occupied_node_iff]
            exact ⟨by simp; simp at h₂; omega, by simp; simp at h₂; omega, hall_out,
              fun a ha b hb => (hht_out a ha).trans (hht_out b hb).symm⟩
          · simp only [toBits_node, toBitsList_cons, mkEntry_snd, hsub.2, List.append_assoc]
        · have heq_h : r'.height = (node (first :: rest)).height := by omega
          simp only [heq_h, ↓reduceIte]
          cases hrest_cases : rest with
          | nil => exact absurd hrest_cases hrest_ne
          | cons r₀ rtl =>
            dsimp only
            rw [← hrest_cases, hreq]
            have hr_ne : [mkEntry c₁, mkEntry c₂] ≠ [] := by simp
            have hmg := mergeOrGrowM_occupied_spec (t₁ := node [mkEntry c₁, mkEntry c₂])
              (t₂ := node rest) hm hl
              (by rw [← hreq]; exact heq_h.trans hht_rest.symm)
              (by
                refine ⟨by simp; omega, ?_, ?_, hr_ne⟩
                · intro e he
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with rfl | rfl
                  · exact ⟨hc₁o, rfl, rfl⟩
                  · exact ⟨hc₂o, rfl, rfl⟩
                · intro a ha b hb
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
                  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
                    simp only [mkEntry_snd, hc₁h, hc₂h])
              ⟨by simp at h₂; omega, hrest_ch,
                fun a ha b hb => (hrest_ht a ha).trans (hrest_ht b hb).symm, hrest_ne⟩
              (by simp at h₂ ⊢; omega)
            have hht_c2 : (node [mkEntry c₁, mkEntry c₂]).height = (node (first :: rest)).height :=
              by rw [← hreq]; exact heq_h
            rw [hht_c2] at hmg
            refine ⟨hmg.1, ?_⟩
            rw [hmg.2, ← hreq, hsub.2]
            simp only [toBits_node, toBitsList_cons, List.append_assoc]
termination_by sizeOf t₁ + sizeOf t₂
decreasing_by
  rw [ht₂]
  have hlt := sizeOf_child_lt (e := first) (es := first :: rest) List.mem_cons_self
  omega

private theorem rootValid_cons_left_step {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t₁ : SparseBVTree} {first : Entry} {rest : List Entry}
    (h₁ : RootValid m l t₁) (h₂ : RootValid m l (node (first :: rest)))
    (hlt : t₁.height < (node (first :: rest)).height) :
    (node (first :: rest)).height = first.2.height + 1 ∧
    rest ≠ [] ∧
    (∀ e ∈ rest, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount) ∧
    (∀ e ∈ rest, e.2.height = first.2.height) ∧
    (JoinResOccupied m l first.2.height (joinM m l t₁ first.2).ret ∧
      (joinM m l t₁ first.2).ret.toBits = t₁.toBits ++ first.2.toBits) := by
  have hfirst := h₂.2.2.1 first List.mem_cons_self
  have hht := h₂.node_head_height
  exact ⟨hht, h₂.node_tail_ne_nil,
    fun e he => h₂.2.2.1 e (List.mem_cons_of_mem _ he),
    fun e he => h₂.2.2.2 e (List.mem_cons_of_mem _ he) first List.mem_cons_self,
    joinM_occupied_right hm hl h₁ hfirst.1 (by omega)⟩

/-- Full correctness and balance preservation of Algorithm 4 (`alg:join`):
joining two `RootValid` trees produces a `RootValid` tree representing `t₁.toBits ++ t₂.toBits`
with height in `[max h₁ h₂, max h₁ h₂ + 1]`. -/
theorem joinM_rootValid {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t₁ t₂ : SparseBVTree} (h₁ : RootValid m l t₁) (h₂ : RootValid m l t₂) :
    RootValid m l (joinM m l t₁ t₂).ret ∧
      max t₁.height t₂.height ≤ (joinM m l t₁ t₂).ret.height ∧
      (joinM m l t₁ t₂).ret.height ≤ max t₁.height t₂.height + 1 ∧
      (joinM m l t₁ t₂).ret.toBits = t₁.toBits ++ t₂.toBits := by
  unfold joinM
  by_cases heq : t₁.height = t₂.height
  · simp only [heq, ↓reduceIte]
    have hmg := mergeOrGrowM_rootValid_spec hm hl heq h₁ h₂
    rw [max_self, ← heq]
    exact hmg
  · by_cases hgt : t₁.height > t₂.height
    · simp only [heq, hgt, ↓reduceIte]
      cases t₁ with
      | leaf len₁ o₁ => have := height_pos t₂; simp at hgt; omega
      | node entries =>
        have hne : entries ≠ [] := h₁.node_ne_nil
        simp only [hne, ↓reduceDIte, TimeM.ret_bind]
        have hlast_mem : entries.getLast hne ∈ entries := List.getLast_mem hne
        have hlast := h₁.2.2.1 _ hlast_mem
        have hht_node : (node entries).height = (entries.getLast hne).2.height + 1 :=
          height_node_of_const hne (fun e he => h₁.2.2.2 e he _ hlast_mem)
        have hsub := joinM_occupied_left hm hl hlast.1 h₂ (by omega)
        set r := (joinM m l (entries.getLast hne).2 t₂).ret
        have hinit_len : entries.dropLast.length + 1 = entries.length := by
          rw [List.length_dropLast]; have := h₁.1; omega
        have hinit_ne : entries.dropLast ≠ [] := h₁.node_dropLast_ne_nil
        have hinit_ch : ∀ e ∈ entries.dropLast,
            Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount :=
          fun e he => h₁.2.2.1 e (mem_of_mem_dropLast he)
        have hinit_ht : ∀ e ∈ entries.dropLast, e.2.height = (entries.getLast hne).2.height :=
          fun e he => h₁.2.2.2 e (mem_of_mem_dropLast he) _ hlast_mem
        have hbits_ent : (node entries).toBits =
            toBits.toBitsList entries.dropLast ++ (entries.getLast hne).2.toBits := by
          conv_lhs => rw [← List.dropLast_append_getLast hne]
          simp [toBits_node, toBitsList_append, toBitsList_cons, toBitsList_nil]
        have hmax : max (node entries).height t₂.height = (node entries).height :=
          Nat.max_eq_left hgt.le
        rw [hmax]
        rcases hsub.1 with ⟨hrh, hro⟩ | ⟨hrh, c₁, c₂, hreq, hc₁h, hc₂h, hc₁o, hc₂o⟩
        · have hne_h : r.height ≠ (node entries).height := by omega
          simp only [hne_h, ↓reduceIte, TimeM.ret_pure]
          have hne_out : entries.dropLast ++ [mkEntry r] ≠ [] := by simp
          have hall_out : ∀ e ∈ entries.dropLast ++ [mkEntry r],
              Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount := by
            intro e he
            rw [List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · exact hinit_ch e he
            · exact ⟨hro, rfl, rfl⟩
          have hht_out : ∀ e ∈ entries.dropLast ++ [mkEntry r],
              e.2.height = (entries.getLast hne).2.height := by
            intro e he
            rw [List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · exact hinit_ht e he
            · exact hrh
          have hht_eq : (node (entries.dropLast ++ [mkEntry r])).height =
              (node entries).height := by
            rw [height_node_of_const hne_out hht_out, hht_node]
          refine ⟨⟨by simp; have := h₁.1; omega, by simp; have := h₁.2.1; omega, hall_out,
            fun a ha b hb => (hht_out a ha).trans (hht_out b hb).symm⟩,
            hht_eq.ge, by omega, ?_⟩
          rw [hbits_ent, List.append_assoc, ← hsub.2]
          simp [toBits_node, toBitsList_append, toBitsList_cons, toBitsList_nil, mkEntry_snd]
        · have heq_h : r.height = (node entries).height := by omega
          simp only [heq_h, ↓reduceIte]
          cases hinit_cases : entries.dropLast with
          | nil => exact absurd hinit_cases hinit_ne
          | cons i₀ irest =>
            dsimp only
            rw [← hinit_cases, hreq]
            dsimp only [mergeOrGrowM, TimeM.ret_bind]
            rw [mergeOrSplitM_node_node_ret]
            dsimp only
            have hlen_comb : (entries.dropLast ++ [mkEntry c₁, mkEntry c₂]).length =
                entries.length + 1 := by simp; omega
            have hall_comb : ∀ e ∈ entries.dropLast ++ [mkEntry c₁, mkEntry c₂],
                Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount := by
              intro e he
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with he | rfl | rfl
              · exact hinit_ch e he
              · exact ⟨hc₁o, rfl, rfl⟩
              · exact ⟨hc₂o, rfl, rfl⟩
            have hht_comb : ∀ e ∈ entries.dropLast ++ [mkEntry c₁, mkEntry c₂],
                e.2.height = (entries.getLast hne).2.height := by
              intro e he
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with he | rfl | rfl
              · exact hinit_ht e he
              · exact hc₁h
              · exact hc₂h
            have hbits_comb : toBits.toBitsList (entries.dropLast ++ [mkEntry c₁, mkEntry c₂]) =
                (node entries).toBits ++ t₂.toBits := by
              rw [hbits_ent, List.append_assoc, ← hsub.2, hreq]
              simp [toBits_node, toBitsList_append, toBitsList_cons, toBitsList_nil, mkEntry_snd]
            by_cases hfit : (entries.dropLast ++ [mkEntry c₁, mkEntry c₂]).length ≤ m
            · simp only [hfit, ↓reduceIte, TimeM.ret_pure]
              have hne_c : entries.dropLast ++ [mkEntry c₁, mkEntry c₂] ≠ [] := by simp
              have hht_c : (node (entries.dropLast ++ [mkEntry c₁, mkEntry c₂])).height =
                  (node entries).height := by
                rw [height_node_of_const hne_c hht_comb, hht_node]
              refine ⟨⟨by omega, hfit, hall_comb,
                fun a ha b hb => (hht_comb a ha).trans (hht_comb b hb).symm⟩,
                hht_c.ge, by omega, hbits_comb⟩
            · simp only [hfit, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
              set comb := entries.dropLast ++ [mkEntry c₁, mkEntry c₂]
              set mid := comb.length / 2
              have hle_m1 : comb.length ≤ m + 1 := by have := h₁.2.1; omega
              have hneL : comb.take mid ≠ [] := by
                intro h0; have := congrArg List.length h0
                simp only [List.length_take, List.length_nil] at this; omega
              have hneR : comb.drop mid ≠ [] := by
                intro h0; have := congrArg List.length h0
                simp only [List.length_drop, List.length_nil] at this; omega
              have hhtL : (node (comb.take mid)).height = (node entries).height := by
                rw [height_node_of_const hneL
                  (fun e he => hht_comb e (List.mem_of_mem_take he)), hht_node]
              have hhtR : (node (comb.drop mid)).height = (node entries).height := by
                rw [height_node_of_const hneR
                  (fun e he => hht_comb e (List.mem_of_mem_drop he)), hht_node]
              have hoL : Occupied m l (node (comb.take mid)) := by
                rw [occupied_node_iff]
                exact ⟨by simp; omega, by simp; omega,
                  fun e he => hall_comb e (List.mem_of_mem_take he),
                  fun a ha b hb => (hht_comb a (List.mem_of_mem_take ha)).trans
                    (hht_comb b (List.mem_of_mem_take hb)).symm⟩
              have hoR : Occupied m l (node (comb.drop mid)) := by
                rw [occupied_node_iff]
                exact ⟨by simp; omega, by simp; omega,
                  fun e he => hall_comb e (List.mem_of_mem_drop he),
                  fun a ha b hb => (hht_comb a (List.mem_of_mem_drop ha)).trans
                    (hht_comb b (List.mem_of_mem_drop hb)).symm⟩
              refine ⟨node_two_rootValid hm hoL hoR hhtL hhtR,
                by rw [node_two_height hhtL hhtR]; omega,
                by rw [node_two_height hhtL hhtR], ?_⟩
              rw [node_two_toBits]
              change toBits.toBitsList (comb.take mid) ++ toBits.toBitsList (comb.drop mid) = _
              rw [← toBitsList_append, List.take_append_drop]
              exact hbits_comb
    · simp only [heq, hgt, ↓reduceIte]
      have hlt : t₁.height < t₂.height := by omega
      cases t₂ with
      | leaf len₂ o₂ => have := height_pos t₁; simp at hlt; omega
      | node entries =>
        cases entries with
        | nil => exact absurd rfl h₂.node_ne_nil
        | cons first rest =>
          simp only [TimeM.ret_bind]
          obtain ⟨hht_node, hrest_ne, hrest_ch, hrest_ht, hsub⟩ :=
            rootValid_cons_left_step hm hl h₁ h₂ hlt
          set r' := (joinM m l t₁ first.2).ret
          have hmax : max t₁.height (node (first :: rest)).height =
              (node (first :: rest)).height := Nat.max_eq_right hlt.le
          rw [hmax]
          rcases hsub.1 with ⟨hrh, hro⟩ | ⟨hrh, c₁, c₂, hreq, hc₁h, hc₂h, hc₁o, hc₂o⟩
          · have hne_h : r'.height ≠ (node (first :: rest)).height := by omega
            simp only [hne_h, ↓reduceIte, TimeM.ret_pure]
            have hall_out : ∀ e ∈ mkEntry r' :: rest,
                Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount := by
              intro e he
              rw [List.mem_cons] at he
              rcases he with rfl | he
              · exact ⟨hro, rfl, rfl⟩
              · exact hrest_ch e he
            have hht_out : ∀ e ∈ mkEntry r' :: rest, e.2.height = first.2.height := by
              intro e he
              rw [List.mem_cons] at he
              rcases he with rfl | he
              · exact hrh
              · exact hrest_ht e he
            have hht_eq : (node (mkEntry r' :: rest)).height = (node (first :: rest)).height := by
              rw [height_node_of_const (List.cons_ne_nil _ _) hht_out, hht_node]
            have h₂lo := h₂.1
            have h₂hi := h₂.2.1
            refine ⟨⟨by simp at h₂lo ⊢; omega, by simp at h₂hi ⊢; omega, hall_out,
              fun a ha b hb => (hht_out a ha).trans (hht_out b hb).symm⟩,
              hht_eq.ge, by omega, ?_⟩
            simp only [toBits_node, toBitsList_cons, mkEntry_snd, hsub.2, List.append_assoc]
          · have heq_h : r'.height = (node (first :: rest)).height := by omega
            simp only [heq_h, ↓reduceIte]
            cases hrest_cases : rest with
            | nil => exact absurd hrest_cases hrest_ne
            | cons r₀ rtl =>
              dsimp only
              rw [← hrest_cases, hreq]
              dsimp only [mergeOrGrowM, TimeM.ret_bind]
              rw [mergeOrSplitM_node_node_ret]
              dsimp only
              have hlen_comb : ([mkEntry c₁, mkEntry c₂] ++ rest).length =
                  (first :: rest).length + 1 := by simp
              have hall_comb : ∀ e ∈ [mkEntry c₁, mkEntry c₂] ++ rest,
                  Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount := by
                intro e he
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with (rfl | rfl) | he
                · exact ⟨hc₁o, rfl, rfl⟩
                · exact ⟨hc₂o, rfl, rfl⟩
                · exact hrest_ch e he
              have hht_comb : ∀ e ∈ [mkEntry c₁, mkEntry c₂] ++ rest,
                  e.2.height = first.2.height := by
                intro e he
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with (rfl | rfl) | he
                · exact hc₁h
                · exact hc₂h
                · exact hrest_ht e he
              have hbits_comb : toBits.toBitsList ([mkEntry c₁, mkEntry c₂] ++ rest) =
                  t₁.toBits ++ (node (first :: rest)).toBits := by
                have h2 : toBits.toBitsList [mkEntry c₁, mkEntry c₂] =
                    t₁.toBits ++ first.2.toBits := by
                  simpa [toBits_node, hreq] using hsub.2
                rw [toBitsList_append, h2]
                simp [toBits_node, toBitsList_cons, List.append_assoc]
              by_cases hfit : ([mkEntry c₁, mkEntry c₂] ++ rest).length ≤ m
              · simp only [hfit, ↓reduceIte, TimeM.ret_pure]
                have hne_c : [mkEntry c₁, mkEntry c₂] ++ rest ≠ [] := by simp
                have hht_c : (node ([mkEntry c₁, mkEntry c₂] ++ rest)).height =
                    (node (first :: rest)).height := by
                  rw [height_node_of_const hne_c hht_comb, hht_node]
                refine ⟨⟨by simp, hfit, hall_comb,
                  fun a ha b hb => (hht_comb a ha).trans (hht_comb b hb).symm⟩,
                  hht_c.ge, by omega, hbits_comb⟩
              · simp only [hfit, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
                set comb := [mkEntry c₁, mkEntry c₂] ++ rest
                set mid := comb.length / 2
                have hle_m1 : comb.length ≤ m + 1 := by have := h₂.2.1; omega
                have hneL : comb.take mid ≠ [] := by
                  intro h0; have := congrArg List.length h0
                  simp only [List.length_take, List.length_nil] at this; omega
                have hneR : comb.drop mid ≠ [] := by
                  intro h0; have := congrArg List.length h0
                  simp only [List.length_drop, List.length_nil] at this; omega
                have hhtL : (node (comb.take mid)).height = (node (first :: rest)).height := by
                  rw [height_node_of_const hneL
                    (fun e he => hht_comb e (List.mem_of_mem_take he)), hht_node]
                have hhtR : (node (comb.drop mid)).height = (node (first :: rest)).height := by
                  rw [height_node_of_const hneR
                    (fun e he => hht_comb e (List.mem_of_mem_drop he)), hht_node]
                have hoL : Occupied m l (node (comb.take mid)) := by
                  rw [occupied_node_iff]
                  exact ⟨by simp; omega, by simp; omega,
                    fun e he => hall_comb e (List.mem_of_mem_take he),
                    fun a ha b hb => (hht_comb a (List.mem_of_mem_take ha)).trans
                      (hht_comb b (List.mem_of_mem_take hb)).symm⟩
                have hoR : Occupied m l (node (comb.drop mid)) := by
                  rw [occupied_node_iff]
                  exact ⟨by simp; omega, by simp; omega,
                    fun e he => hall_comb e (List.mem_of_mem_drop he),
                    fun a ha b hb => (hht_comb a (List.mem_of_mem_drop ha)).trans
                      (hht_comb b (List.mem_of_mem_drop hb)).symm⟩
                refine ⟨node_two_rootValid hm hoL hoR hhtL hhtR,
                  by rw [node_two_height hhtL hhtR]; omega,
                  by rw [node_two_height hhtL hhtR], ?_⟩
                rw [node_two_toBits]
                change toBits.toBitsList (comb.take mid) ++ toBits.toBitsList (comb.drop mid) = _
                rw [← toBitsList_append, List.take_append_drop]
                exact hbits_comb

/-- No-growth lemma used in `splitAtJthOneM`: when the taller root `node es` has `< m` children,
joining it with a strictly shorter tree never increases its height. -/
theorem joinM_left_noGrow {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {es : List Entry} {t₂ : SparseBVTree}
    (h₁ : RootValid m l (node es)) (hlt_m : es.length < m)
    (h₂ : RootValid m l t₂) (hgt : t₂.height < (node es).height) :
    (joinM m l (node es) t₂).ret.height = (node es).height := by
  unfold joinM
  have hne_h : (node es).height ≠ t₂.height := by omega
  have hgt' : (node es).height > t₂.height := hgt
  have hne : es ≠ [] := h₁.node_ne_nil
  simp only [hne_h, hgt', ↓reduceIte, hne, ↓reduceDIte, TimeM.ret_bind]
  have hlast_mem : es.getLast hne ∈ es := List.getLast_mem hne
  have hlast := h₁.2.2.1 _ hlast_mem
  have hht_node : (node es).height = (es.getLast hne).2.height + 1 :=
    height_node_of_const hne (fun e he => h₁.2.2.2 e he _ hlast_mem)
  have hsub := joinM_occupied_left hm hl hlast.1 h₂ (by omega)
  set r := (joinM m l (es.getLast hne).2 t₂).ret
  have hinit_len : es.dropLast.length + 1 = es.length := by
    rw [List.length_dropLast]; have := h₁.1; omega
  have hinit_ne : es.dropLast ≠ [] := h₁.node_dropLast_ne_nil
  have hinit_ht : ∀ e ∈ es.dropLast, e.2.height = (es.getLast hne).2.height :=
    fun e he => h₁.2.2.2 e (mem_of_mem_dropLast he) _ hlast_mem
  rcases hsub.1 with ⟨hrh, _⟩ | ⟨hrh, c₁, c₂, hreq, hc₁h, hc₂h, _, _⟩
  · have hne2 : r.height ≠ (node es).height := by omega
    simp only [hne2, ↓reduceIte, TimeM.ret_pure]
    rw [height_node_of_const (by simp) (h := (es.getLast hne).2.height), hht_node]
    intro e he
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hinit_ht e he
    · exact hrh
  · have heq2 : r.height = (node es).height := by omega
    simp only [heq2, ↓reduceIte]
    cases hinit_cases : es.dropLast with
    | nil => exact absurd hinit_cases hinit_ne
    | cons i₀ irest =>
      dsimp only
      rw [← hinit_cases, hreq]
      dsimp only [mergeOrGrowM, TimeM.ret_bind]
      rw [mergeOrSplitM_node_node_ret]
      dsimp only
      have hfit : (es.dropLast ++ [mkEntry c₁, mkEntry c₂]).length ≤ m := by simp; omega
      simp only [hfit, ↓reduceIte, TimeM.ret_pure]
      rw [height_node_of_const (by simp) (h := (es.getLast hne).2.height), hht_node]
      intro e he
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with he | rfl | rfl
      · exact hinit_ht e he
      · exact hc₁h
      · exact hc₂h

/-- Symmetric no-growth lemma when the taller right root has `< m` children. -/
theorem joinM_right_noGrow {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t₁ : SparseBVTree} {es : List Entry}
    (h₁ : RootValid m l t₁) (h₂ : RootValid m l (node es)) (hlt_m : es.length < m)
    (hlt : t₁.height < (node es).height) :
    (joinM m l t₁ (node es)).ret.height = (node es).height := by
  unfold joinM
  have hne_h : t₁.height ≠ (node es).height := by omega
  have hnot : ¬ t₁.height > (node es).height := by omega
  simp only [hne_h, hnot, ↓reduceIte]
  cases es with
  | nil => exact absurd rfl h₂.node_ne_nil
  | cons first rest =>
    simp only [TimeM.ret_bind]
    obtain ⟨hht_node, hrest_ne, _, hrest_ht, hsub⟩ :=
      rootValid_cons_left_step hm hl h₁ h₂ hlt
    set r' := (joinM m l t₁ first.2).ret
    rcases hsub.1 with ⟨hrh, _⟩ | ⟨hrh, c₁, c₂, hreq, hc₁h, hc₂h, _, _⟩
    · have hne2 : r'.height ≠ (node (first :: rest)).height := by omega
      simp only [hne2, ↓reduceIte, TimeM.ret_pure]
      rw [height_node_of_const (List.cons_ne_nil _ _) (h := first.2.height), hht_node]
      intro e he
      rw [List.mem_cons] at he
      rcases he with rfl | he
      · exact hrh
      · exact hrest_ht e he
    · have heq2 : r'.height = (node (first :: rest)).height := by omega
      simp only [heq2, ↓reduceIte]
      cases hrest_cases : rest with
      | nil => exact absurd hrest_cases hrest_ne
      | cons r₀ rtl =>
        dsimp only
        rw [← hrest_cases, hreq]
        dsimp only [mergeOrGrowM, TimeM.ret_bind]
        rw [mergeOrSplitM_node_node_ret]
        dsimp only
        have hfit : ([mkEntry c₁, mkEntry c₂] ++ rest).length ≤ m := by
          simp at hlt_m ⊢; omega
        simp only [hfit, ↓reduceIte, TimeM.ret_pure]
        rw [height_node_of_const (by simp) (h := first.2.height), hht_node]
        intro e he
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with (rfl | rfl) | he
        · exact hc₁h
        · exact hc₂h
        · exact hrest_ht e he

/-! ### Lemma 1 (`main.tex:669-677`): Time Complexity of `join` -/

private def nodeCap (m l : ℕ) : SparseBVTree → Prop
  | leaf _ os => os.length ≤ l
  | node es => es.length ≤ m

private theorem rootValid_nodeCap {m l : ℕ} {t : SparseBVTree} (h : RootValid m l t) :
    nodeCap m l t := by
  cases t with
  | leaf _ _ => exact h.2.2
  | node _ => exact h.2.1

private theorem mergeOrGrowM_time_le {m l : ℕ} {t₁ t₂ : SparseBVTree}
    (hc₁ : nodeCap m l t₁) (hc₂ : nodeCap m l t₂) :
    (mergeOrGrowM m l t₁ t₂).time ≤ 4 * (m + l) + 2 := by
  unfold mergeOrGrowM
  simp only [TimeM.time_bind]
  have ht : (mergeOrSplitM m l t₁ t₂).time ≤ 4 * (m + l) + 1 := by
    cases t₁ <;> cases t₂ <;> exact mergeOrSplitM_time_le hc₁ hc₂
  cases (mergeOrSplitM m l t₁ t₂).ret <;> simp <;> omega

/-- **Lemma 1** (`main.tex:669-677`): `join(N₁, N₂)` runs in time
`O(|height(N₁) - height(N₂)| + 1)` (at most `(5 * m + 4 * l + 4) * (|h₁ - h₂| + 1)` ticks). -/
theorem joinM_time_le {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t₁ t₂ : SparseBVTree} (h₁ : RootValid m l t₁) (h₂ : RootValid m l t₂) :
    (joinM m l t₁ t₂).time ≤
      (5 * m + 4 * l + 4) * ((t₁.height - t₂.height) + (t₂.height - t₁.height) + 1) := by
  unfold joinM
  by_cases heq : t₁.height = t₂.height
  · simp only [heq, ↓reduceIte]
    have ht := mergeOrGrowM_time_le (rootValid_nodeCap h₁) (rootValid_nodeCap h₂)
    have : (t₂.height - t₂.height) + (t₂.height - t₂.height) + 1 = 1 := by omega
    rw [this, Nat.mul_one]; omega
  · by_cases hgt : t₁.height > t₂.height
    · simp only [heq, hgt, ↓reduceIte]
      cases ht₁ : t₁ with
      | leaf len₁ o₁ => subst ht₁; have := height_pos t₂; simp at hgt; omega
      | node entries =>
        rw [ht₁] at h₁ hgt
        have hne : entries ≠ [] := h₁.node_ne_nil
        simp only [hne, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick]
        have hlast_mem : entries.getLast hne ∈ entries := List.getLast_mem hne
        have hlast := h₁.2.2.1 _ hlast_mem
        have hht_node : (node entries).height = (entries.getLast hne).2.height + 1 :=
          height_node_of_const hne (fun e he => h₁.2.2.2 e he _ hlast_mem)
        have hrec := joinM_time_le hm hl (hlast.1.rootValid hm) h₂
        have hsub := joinM_occupied_left hm hl hlast.1 h₂ (by omega)
        set r := (joinM m l (entries.getLast hne).2 t₂).ret
        have hinit_len : entries.dropLast.length ≤ m := by
          rw [List.length_dropLast]; have := h₁.2.1; omega
        have hr_cap : nodeCap m l r := by
          rcases hsub.1 with ⟨_, hro⟩ | ⟨_, c₁, c₂, hreq, _, _, _, _⟩
          · exact rootValid_nodeCap (hro.rootValid hm)
          · rw [hreq]; simp [nodeCap]; omega
        have hstep : ((node entries).height - t₂.height) + (t₂.height - (node entries).height) + 1 =
            (((entries.getLast hne).2.height - t₂.height) +
              (t₂.height - (entries.getLast hne).2.height) + 1) + 1 := by omega
        rw [hstep, Nat.mul_add, Nat.mul_one]
        have hlen_m : entries.length ≤ m := h₁.2.1
        by_cases hrh : r.height = (node entries).height
        · simp only [hrh, ↓reduceIte]
          cases hinit_cases : entries.dropLast with
          | nil => simp; omega
          | cons i₀ irest =>
            dsimp only
            have hmg := mergeOrGrowM_time_le (t₁ := node (i₀ :: irest)) (t₂ := r)
              (by change (i₀ :: irest).length ≤ m; rw [← hinit_cases]; exact hinit_len) hr_cap
            omega
        · simp only [hrh, ↓reduceIte, TimeM.time_pure]; omega
    · simp only [heq, hgt, ↓reduceIte]
      have hlt : t₁.height < t₂.height := by omega
      cases ht₂ : t₂ with
      | leaf len₂ o₂ => subst ht₂; have := height_pos t₁; simp at hlt; omega
      | node entries =>
        rw [ht₂] at h₂ hlt
        cases entries with
        | nil => exact absurd rfl h₂.node_ne_nil
        | cons first rest =>
          simp only [TimeM.time_bind, TimeM.time_tick]
          have hfirst := h₂.2.2.1 first List.mem_cons_self
          have hne : first :: rest ≠ [] := List.cons_ne_nil _ _
          have hht_node : (node (first :: rest)).height = first.2.height + 1 :=
            height_node_of_const hne (fun e he => h₂.2.2.2 e he first List.mem_cons_self)
          have hrec := joinM_time_le hm hl h₁ (hfirst.1.rootValid hm)
          have hsub := joinM_occupied_right hm hl h₁ hfirst.1 (by omega)
          set r' := (joinM m l t₁ first.2).ret
          have hrest_len : rest.length ≤ m := by have := h₂.2.1; simp at this; omega
          have hr_cap : nodeCap m l r' := by
            rcases hsub.1 with ⟨_, hro⟩ | ⟨_, c₁, c₂, hreq, _, _, _, _⟩
            · exact rootValid_nodeCap (hro.rootValid hm)
            · rw [hreq]; simp [nodeCap]; omega
          have hstep : (t₁.height - (node (first :: rest)).height) +
              ((node (first :: rest)).height - t₁.height) + 1 =
              ((t₁.height - first.2.height) + (first.2.height - t₁.height) + 1) + 1 := by omega
          rw [hstep, Nat.mul_add, Nat.mul_one]
          by_cases hrh : r'.height = (node (first :: rest)).height
          · simp only [hrh, ↓reduceIte]
            cases hrest_cases : rest with
            | nil => simp; omega
            | cons r₀ rtl =>
              dsimp only
              have hmg := mergeOrGrowM_time_le (t₁ := r') (t₂ := node (r₀ :: rtl))
                hr_cap (by change (r₀ :: rtl).length ≤ m; rw [← hrest_cases]; exact hrest_len)
              omega
          · simp only [hrh, ↓reduceIte, TimeM.time_pure]; omega
termination_by sizeOf t₁ + sizeOf t₂
decreasing_by
  · rw [ht₁]; have hlt := sizeOf_child_lt hlast_mem; omega
  · rw [ht₂]
    have hlt := sizeOf_child_lt (e := first) (es := first :: rest) List.mem_cons_self
    omega

theorem joinM_leaf_leaf (m l len₁ len₂ : ℕ) (o₁ o₂ : List ℕ) :
    joinM m l (leaf len₁ o₁) (leaf len₂ o₂) = mergeOrGrowM m l (leaf len₁ o₁) (leaf len₂ o₂) := by
  unfold joinM; rfl

end SparseBVTree

end Papers.arxiv_2308_11734
