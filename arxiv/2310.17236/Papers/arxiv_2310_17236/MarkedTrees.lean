module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Philip B. Zhang,
   "Non-overlapping descents and ascents in stack-sortable permutations", arXiv:2310.17236,
   https://arxiv.org/abs/2310.17236. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17236.Statistics
public import PaperLib.Combinatorics.RecursiveTree.PlaneTreeEnumeration

/-!
# Non-Overlapping Descents on Stack-Sortable Permutations and Marked Plane Trees

This module formalizes Section 5 of Kitaev and Zhang (`arXiv:2310.17236v1`), establishing the
five-case recursive bijection $z$ between unlabeled rooted plane trees with $n$ edges and $k$
marked internal vertices and stack-sortable ($231$-avoiding) permutations of length $n$ with
$\mathrm{MND}(\pi) = k$ (Theorem 4), together with the concrete $10$-edge trace of Figure 2. All
results are proved constructively under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.17236».planeTreeToSSWord`: the five-case recursive map $z(T)$ sending an
  unlabeled rooted plane tree `t : OrderedTree Unit` with $n$ edges to a $231$-avoiding
  permutation word of `0, ..., n - 1`, with explicit case equations `planeTreeToSSWord_case1`,
  `planeTreeToSSWord_case2`, `planeTreeToSSWord_case3`, `planeTreeToSSWord_case4`,
  `planeTreeToSSWord_case5`, and `planeTree_five_cases`.
- `Papers.«arxiv-2310.17236».perm_planeTreeToSSWord`,
  `Papers.«arxiv-2310.17236».mem_planeTreeToSSWord_iff`,
  `Papers.«arxiv-2310.17236».avoids231_planeTreeToSSWord`,
  `Papers.«arxiv-2310.17236».even_wordLdr_planeTreeToSSWord_iff`,
  `Papers.«arxiv-2310.17236».even_wordLdr_planeTreeToSSWord_iff_forall_children`,
  `Papers.«arxiv-2310.17236».odd_wordLdr_planeTreeToSSWord_iff`,
  `Papers.«arxiv-2310.17236».wordMnd_planeTreeToSSWord`: simultaneous inductive invariants of
  $z(T)$.
- `Papers.«arxiv-2310.17236».ssWordToPlaneTree`,
  `Papers.«arxiv-2310.17236».ssWordToPlaneTree_planeTreeToSSWord`,
  `Papers.«arxiv-2310.17236».planeTreeToSSWord_injective`,
  `Papers.«arxiv-2310.17236».planeTreeToSSWord_ssWordToPlaneTree`: explicit inverse map
  reconstructing a rooted plane tree by splitting a $231$-avoiding word at its maximum entry and
  inspecting the parity of $\mathrm{ldr}$ on the left and right factors.
- `Papers.«arxiv-2310.17236».planeTreeToSS`, `Papers.«arxiv-2310.17236».markedTreeToSS_mnd`,
  `Papers.«arxiv-2310.17236».markedTree_mnd_equiv`,
  `Papers.«arxiv-2310.17236».sum_pow_markedCount_eq_sum_pow_permMnd`,
  `Papers.«arxiv-2310.17236».card_ssPerm_eq_catalan`,
  `Papers.«arxiv-2310.17236».figure2_benchmark`: lifted equivalence with `ssPerm n`, Theorem 4,
  and the Figure 2 benchmark.

## Source correspondence

- `main.tex` (`\label{sec-trees}`, `\label{thm-MND}`,
  `\label{example-thm-trees-fig}`): Theorem 4, the five-case recursive construction and proof of
  bijectivity of $z$, and the $10$-edge example in Figure 2.
-/

public section

namespace Papers.arxiv_2310_17236

open Equiv Finset

/-! ### 1. Monotone Word Shifts, `IsSSWord`, and Plane Tree Edge Helpers -/

section Helpers

private def IsSSWord (n : ℕ) (w : List ℕ) : Prop :=
  w.Perm (List.range n) ∧ w.stackSort.Pairwise (· < ·)

private theorem two_step_list_rec {α : Type*} {P : List α → Prop} (h0 : P []) (h1 : ∀ a, P [a])
    (h2 : ∀ a b xs, P xs → P (b :: xs) → P (a :: b :: xs)) : ∀ w : List α, P w := by
  have hpair : ∀ w : List α, P w ∧ (∀ y, P (y :: w)) := fun w ↦ by
    induction w with
    | nil => exact ⟨h0, h1⟩
    | cons b xs ih => exact ⟨ih.2 b, fun a ↦ h2 a b xs ih.1 (ih.2 b)⟩
  exact fun w ↦ (hpair w).1

private theorem wordLdr_map_of_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} {w : List α} (hf : ∀ x ∈ w, ∀ y ∈ w, (f x < f y ↔ x < y)) :
    wordLdr (w.map f) = wordLdr w := by
  induction w with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b ys =>
      have hba := hf b (List.mem_cons_of_mem a List.mem_cons_self) a List.mem_cons_self
      have ih' := ih fun x hx y hy ↦
        hf x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
      simp only [List.map_cons] at ih'
      simp only [List.map_cons, wordLdr_cons_cons, hba]
      split_ifs
      · rw [ih']
      · rfl

private theorem wordMnd_map_of_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} {w : List α} (hf : ∀ x ∈ w, ∀ y ∈ w, (f x < f y ↔ x < y)) :
    wordMnd (w.map f) = wordMnd w := by
  induction w using two_step_list_rec with
  | h0 => simp
  | h1 _ => simp
  | h2 a b xs ih_xs ih_bxs =>
    have hba := hf b (List.mem_cons_of_mem a List.mem_cons_self) a List.mem_cons_self
    have hxs := ih_xs fun x hx y hy ↦
      hf x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
        y (List.mem_cons_of_mem a (List.mem_cons_of_mem b hy))
    have hbxs := ih_bxs fun x hx y hy ↦
      hf x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    simp only [List.map_cons] at hbxs
    simp only [List.map_cons, wordMnd_cons_cons, hba]
    split_ifs
    · rw [hxs]
    · rw [hbxs]

private theorem pairwise_lt_stackSort_map_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} {w : List α} (hw : w.Nodup) (hf : ∀ x ∈ w, ∀ y ∈ w, (f x < f y ↔ x < y)) :
    (w.map f).stackSort.Pairwise (· < ·) ↔ w.stackSort.Pairwise (· < ·) := by
  have hnodup_map : (w.map f).Nodup := hw.map_on fun x hx y hy heq ↦ by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact absurd ((hf x hx y hy).mpr hlt) (by simp [heq])
    · rfl
    · exact absurd ((hf y hy x hx).mpr hgt) (by simp [heq])
  rw [List.pairwise_lt_stackSort_iff hnodup_map, List.pairwise_lt_stackSort_iff hw]
  simp only [List.length_map, List.getElem_map]
  refine ⟨fun h i j k hij hjk hk ↦ ?_, fun h i j k hij hjk hk ↦ ?_⟩ <;>
    have hi : i < w.length := hij.trans (hjk.trans hk) <;>
    have hj : j < w.length := hjk.trans hk
  · rw [← hf w[k] (List.getElem_mem hk) w[i] (List.getElem_mem hi),
      ← hf w[i] (List.getElem_mem hi) w[j] (List.getElem_mem hj)]
    exact h i j k hij hjk hk
  · rw [hf w[k] (List.getElem_mem hk) w[i] (List.getElem_mem hi),
      hf w[i] (List.getElem_mem hi) w[j] (List.getElem_mem hj)]
    exact h i j k hij hjk hk

private theorem isLeaf_iff_eq_leaf_unit (t : OrderedTree Unit) : t.IsLeaf ↔ t = .node () [] := by
  cases t with | node u cs => cases u; simp [OrderedTree.isLeaf_node]

private theorem hasLeafChild_iff_not_forall_children_ne_nil {α : Type*} (t : OrderedTree α) :
    t.HasLeafChild ↔ ¬ ∀ c ∈ t.children, c.children ≠ [] := by
  rw [OrderedTree.hasLeafChild_def]; simp [OrderedTree.isLeaf_def]

private theorem node_unit_children (t : OrderedTree Unit) : OrderedTree.node () t.children = t := by
  simpa using OrderedTree.node_label_children t

private theorem directedEdges_length_cons (u : Unit) (c : OrderedTree Unit)
    (rest : List (OrderedTree Unit)) :
    (OrderedTree.node u (c :: rest)).directedEdges.length =
      (OrderedTree.node () rest).directedEdges.length + c.directedEdges.length + 1 := by
  have hc := c.one_le_nodeCount
  simp only [OrderedTree.directedEdges_length, OrderedTree.nodeCount_node, List.map_cons,
    List.sum_cons]; omega

private theorem directedEdges_length_singleton (u : Unit) (c : OrderedTree Unit) :
    (OrderedTree.node u [c]).directedEdges.length = c.directedEdges.length + 1 := by
  rw [directedEdges_length_cons u c []]; simp

private theorem directedEdges_length_pos_of_cons (u : Unit) (c : OrderedTree Unit)
    (rest : List (OrderedTree Unit)) :
    1 ≤ (OrderedTree.node u (c :: rest)).directedEdges.length := by
  rw [directedEdges_length_cons]; omega

private theorem directedEdges_length_eq_zero_iff_isLeaf (t : OrderedTree Unit) :
    t.directedEdges.length = 0 ↔ t.IsLeaf := by
  have ht := t.one_le_nodeCount
  rw [OrderedTree.directedEdges_length, OrderedTree.isLeaf_iff_nodeCount_eq_one]; omega

private theorem children_ne_nil_of_edges_pos {t : OrderedTree Unit}
    (ht : 1 ≤ t.directedEdges.length) : t.children ≠ [] := fun hnil ↦ by
  have := (directedEdges_length_eq_zero_iff_isLeaf t).mpr ((OrderedTree.isLeaf_def t).mpr hnil)
  omega

private theorem perm_append_cons_map_add_range {L R' : List ℕ} {a b : ℕ}
    (hL : L.Perm (List.range a)) (hR : R'.Perm (List.range b)) :
    (L ++ (a + b) :: R'.map (· + a)).Perm (List.range (a + b + 1)) := by
  have hshift : (List.range b).map (· + a) = (List.range b).map (a + ·) :=
    List.map_congr_left fun x _ ↦ Nat.add_comm x a
  have h1 := hL.append ((hR.map (· + a)).cons (a + b))
  have h2 := List.Perm.append_left (List.range a)
    (by simpa using (List.perm_middle (l₁ := (List.range b).map (· + a))
      (a := a + b) (l₂ := [])).symm)
  have h3 : List.range a ++ ((List.range b).map (· + a) ++ [a + b]) = List.range (a + b + 1) := by
    rw [hshift, ← List.append_assoc, ← List.range_add, ← List.range_succ]
  exact h3 ▸ h1.trans h2

private theorem splitMax_append_cons_map_add {L R' : List ℕ} {a b : ℕ}
    (hL : L.Perm (List.range a)) (hR : R'.Perm (List.range b)) :
    (L ++ (a + b) :: R'.map (· + a)).splitMax = (L, some (a + b), R'.map (· + a)) := by
  refine List.splitMax_append_max_append L (R'.map (· + a)) (a + b) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · have := List.mem_range.mp (hL.mem_iff.mp hx); omega
  · rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
    have := List.mem_range.mp (hR.mem_iff.mp hz); omega

private theorem isSSWord_append_cons_map_add {L R' : List ℕ} {a b : ℕ}
    (hL : IsSSWord a L) (hR : IsSSWord b R') :
    IsSSWord (a + b + 1) (L ++ (a + b) :: R'.map (· + a)) := by
  have hperm := perm_append_cons_map_add_range hL.1 hR.1
  have hnodup := hperm.nodup_iff.mpr List.nodup_range
  have hsplit := splitMax_append_cons_map_add hL.1 hR.1
  have hR_ss := (pairwise_lt_stackSort_map_iff (f := (· + a))
    (hR.1.nodup_iff.mpr List.nodup_range) fun _ _ _ _ ↦ by omega).mpr hR.2
  refine ⟨hperm, ?_⟩
  rw [List.stackSort_eq_of_splitMax hsplit, List.pairwise_lt_append_stackSort_iff hnodup hsplit]
  refine ⟨hL.2, hR_ss, fun x hx y hy ↦ ?_⟩
  rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
  have := List.mem_range.mp (hL.1.mem_iff.mp hx); omega

private theorem ne_nil_of_perm_range {n : ℕ} {w : List ℕ}
    (hw : w.Perm (List.range n)) (hn : 1 ≤ n) : w ≠ [] := fun hnil ↦ by
  have h := hw.length_eq; rw [hnil, List.length_nil, List.length_range] at h; omega

end Helpers

/-! ### 2. The Five-Case Bijection `planeTreeToSSWord` and Its Induction Invariants -/

section ForwardMap

mutual
  /-- The recursive five-case map $z(T)$ sending an unlabeled rooted plane tree
  `t : OrderedTree Unit` with $n$ edges to a $231$-avoiding permutation word of
  `0, 1, ..., n - 1`. -/
  def planeTreeToSSWord : OrderedTree Unit → List ℕ
    | .node _ cs => planeTreeToSSWordChildren cs

  /-- Structural helper defining `planeTreeToSSWord` across the children list of the root. -/
  private def planeTreeToSSWordChildren : List (OrderedTree Unit) → List ℕ
    | [] => []
    | [c₁] =>
      let m := c₁.directedEdges.length
      if c₁.HasLeafChild then m :: planeTreeToSSWord c₁ else planeTreeToSSWord c₁ ++ [m]
    | c₁ :: c₂ :: rest =>
      let a := (OrderedTree.node () (c₂ :: rest)).directedEdges.length
      let m := a + c₁.directedEdges.length
      if c₁.IsLeaf ∧ ¬ (OrderedTree.node () (c₂ :: rest)).HasLeafChild then
        m :: planeTreeToSSWordChildren (c₂ :: rest)
      else
        planeTreeToSSWordChildren (c₂ :: rest) ++ [m] ++ (planeTreeToSSWord c₁).map (· + a)
end

/-- Base case: the single-vertex tree with `0` edges maps to the empty word `[]`. -/
@[simp] theorem planeTreeToSSWord_leaf (u : Unit) : planeTreeToSSWord (.node u []) = [] := by
  unfold planeTreeToSSWord planeTreeToSSWordChildren; rfl

/-- First single-child case of $z(T)$: when `c₁` is the sole child of the root and has no leaf
child, `planeTreeToSSWord (.node u [c₁])` appends the maximum label at the right end. -/
theorem planeTreeToSSWord_case1 (u : Unit) {c₁ : OrderedTree Unit} (hc₁ : ¬ c₁.HasLeafChild) :
    planeTreeToSSWord (.node u [c₁]) = planeTreeToSSWord c₁ ++ [c₁.directedEdges.length] := by
  simp [planeTreeToSSWord, planeTreeToSSWordChildren, hc₁]

/-- Second single-child case of $z(T)$: when `c₁` is the sole child of the root and has a leaf
child, `planeTreeToSSWord (.node u [c₁])` prepends the maximum label on the left. -/
theorem planeTreeToSSWord_case2 (u : Unit) {c₁ : OrderedTree Unit} (hc₁ : c₁.HasLeafChild) :
    planeTreeToSSWord (.node u [c₁]) = c₁.directedEdges.length :: planeTreeToSSWord c₁ := by
  simp [planeTreeToSSWord, planeTreeToSSWordChildren, hc₁]

/-- Third case of $z(T)$: when the leftmost child `c₁` is a leaf, `rest` is nonempty, and no other
child of the root is a leaf, `planeTreeToSSWord` prepends the maximum label before the image of
`OrderedTree.node () rest`. -/
theorem planeTreeToSSWord_case3 (u : Unit) {c₁ : OrderedTree Unit}
    {rest : List (OrderedTree Unit)} (hrest : rest ≠ []) (hc₁ : c₁.IsLeaf)
    (hA : ¬ (OrderedTree.node () rest).HasLeafChild) :
    planeTreeToSSWord (.node u (c₁ :: rest)) =
      (OrderedTree.node () rest).directedEdges.length ::
        planeTreeToSSWord (.node () rest) := by
  obtain ⟨c₂, rest', rfl⟩ := List.exists_cons_of_ne_nil hrest
  simp [planeTreeToSSWord, planeTreeToSSWordChildren, hc₁, hA,
    (directedEdges_length_eq_zero_iff_isLeaf c₁).mpr hc₁]

/-- Fourth case of $z(T)$: when `rest` is nonempty and the root has no leaf child,
`planeTreeToSSWord` places the image of `A = .node () rest` before the maximum label and the
shifted image of `c₁` after it. -/
theorem planeTreeToSSWord_case4 (u : Unit) {c₁ : OrderedTree Unit}
    {rest : List (OrderedTree Unit)} (hrest : rest ≠ [])
    (hnoLeaf : ¬ (OrderedTree.node u (c₁ :: rest)).HasLeafChild) :
    planeTreeToSSWord (.node u (c₁ :: rest)) =
      planeTreeToSSWord (.node () rest) ++
        [(OrderedTree.node u (c₁ :: rest)).directedEdges.length - 1] ++
        (planeTreeToSSWord c₁).map (· + (OrderedTree.node () rest).directedEdges.length) := by
  obtain ⟨c₂, rest', rfl⟩ := List.exists_cons_of_ne_nil hrest
  have hc₁ : ¬ c₁.IsLeaf := fun h ↦
    hnoLeaf ((OrderedTree.hasLeafChild_node_iff u _).mpr ⟨c₁, List.mem_cons_self, h⟩)
  rw [directedEdges_length_cons]
  simp only [planeTreeToSSWord, planeTreeToSSWordChildren, hc₁, false_and, ↓reduceIte,
    Nat.add_sub_cancel]

/-- Fifth case of $z(T)$: when `rest` is nonempty and `OrderedTree.node () rest` has at least one
leaf child, `planeTreeToSSWord` places the image of `A = .node () rest` before the maximum label
and the shifted image of `c₁` after it. -/
theorem planeTreeToSSWord_case5 (u : Unit) {c₁ : OrderedTree Unit}
    {rest : List (OrderedTree Unit)} (hrest : rest ≠ [])
    (hA : (OrderedTree.node () rest).HasLeafChild) :
    planeTreeToSSWord (.node u (c₁ :: rest)) =
      planeTreeToSSWord (.node () rest) ++
        [(OrderedTree.node u (c₁ :: rest)).directedEdges.length - 1] ++
        (planeTreeToSSWord c₁).map (· + (OrderedTree.node () rest).directedEdges.length) := by
  obtain ⟨c₂, rest', rfl⟩ := List.exists_cons_of_ne_nil hrest
  rw [directedEdges_length_cons]
  simp only [planeTreeToSSWord, planeTreeToSSWordChildren, hA, not_true_eq_false, and_false,
    ↓reduceIte, Nat.add_sub_cancel]

/-- Exhaustive five-case classification for every rooted plane tree `t : OrderedTree Unit` with at
least one edge. -/
theorem planeTree_five_cases (t : OrderedTree Unit) (ht : 1 ≤ t.directedEdges.length) :
    (∃ c₁, t = .node () [c₁] ∧ ¬ c₁.HasLeafChild) ∨
      (∃ c₁, t = .node () [c₁] ∧ c₁.HasLeafChild) ∨
      (∃ c₁ rest, rest ≠ [] ∧ t = .node () (c₁ :: rest) ∧
        c₁.IsLeaf ∧ ¬ (OrderedTree.node () rest).HasLeafChild) ∨
      (∃ c₁ rest, rest ≠ [] ∧ t = .node () (c₁ :: rest) ∧
        ¬ c₁.IsLeaf ∧ ¬ (OrderedTree.node () rest).HasLeafChild) ∨
      (∃ c₁ rest, rest ≠ [] ∧ t = .node () (c₁ :: rest) ∧
        (OrderedTree.node () rest).HasLeafChild) := by
  rcases t with ⟨⟨⟩, _ | ⟨c₁, _ | ⟨c₂, rest'⟩⟩⟩
  · simp at ht
  · by_cases hc₁ : c₁.HasLeafChild
    · exact Or.inr (Or.inl ⟨c₁, rfl, hc₁⟩)
    · exact Or.inl ⟨c₁, rfl, hc₁⟩
  · by_cases hA : (OrderedTree.node () (c₂ :: rest')).HasLeafChild
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c₁, c₂ :: rest', by simp, rfl, hA⟩)))
    · by_cases hc₁ : c₁.IsLeaf
      · exact Or.inr (Or.inr (Or.inl ⟨c₁, c₂ :: rest', by simp, rfl, hc₁, hA⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c₁, c₂ :: rest', by simp, rfl, hc₁, hA⟩)))

private theorem planeTreeToSSWord_invariants (t : OrderedTree Unit) :
    IsSSWord t.directedEdges.length (planeTreeToSSWord t) ∧
      (Even (wordLdr (planeTreeToSSWord t)) ↔ ¬ t.HasLeafChild) ∧
      wordMnd (planeTreeToSSWord t) = t.markedCount := by
  induction hn : t.nodeCount using Nat.strongRecOn generalizing t with
  | ind n ih =>
    rcases t with ⟨⟨⟩, _ | ⟨c₁, _ | ⟨c₂, rest'⟩⟩⟩
    · exact ⟨⟨by simp, by simp⟩, by simp, by simp⟩
    · have hc₁_lt : c₁.nodeCount < n := by
        simp only [OrderedTree.nodeCount_node, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil] at hn; omega
      rcases ih c₁.nodeCount hc₁_lt c₁ rfl with ⟨hSS₁, hldr₁, hmnd₁⟩
      have hlt_m : ∀ x ∈ planeTreeToSSWord c₁, x < c₁.directedEdges.length := fun x hx ↦
        List.mem_range.mp (hSS₁.1.mem_iff.mp hx)
      by_cases hc₁_lc : c₁.HasLeafChild
      · rw [planeTreeToSSWord_case2 () hc₁_lc, directedEdges_length_singleton]
        have hSS : IsSSWord (c₁.directedEdges.length + 1)
            (c₁.directedEdges.length :: planeTreeToSSWord c₁) := by
          simpa using isSSWord_append_cons_map_add (L := []) (a := 0)
            ⟨List.Perm.refl [], List.Pairwise.nil⟩ hSS₁
        have hodd₁ := Nat.not_even_iff_odd.mp (mt hldr₁.mp (not_not.mpr hc₁_lc))
        have heven_t : Even (wordLdr (c₁.directedEdges.length :: planeTreeToSSWord c₁)) := by
          rw [wordLdr_cons_max hlt_m, Nat.add_comm, Nat.even_add_one, Nat.not_even_iff_odd]
          exact hodd₁
        have hno_root : ¬ (OrderedTree.node () [c₁]).HasLeafChild := by
          rw [OrderedTree.hasLeafChild_node_iff]; rintro ⟨d, hd, hd_leaf⟩
          exact hc₁_lc.not_isLeaf ((List.mem_singleton.mp hd) ▸ hd_leaf)
        refine ⟨hSS, iff_of_true heven_t hno_root, ?_⟩
        rw [wordMnd_cons_max hlt_m, hmnd₁, OrderedTree.markedCount_singleton]
        simp [hodd₁, hc₁_lc, Nat.add_comm]
      · rw [planeTreeToSSWord_case1 () hc₁_lc, directedEdges_length_singleton]
        have hSS : IsSSWord (c₁.directedEdges.length + 1)
            (planeTreeToSSWord c₁ ++ [c₁.directedEdges.length]) := by
          simpa using isSSWord_append_cons_map_add (R' := []) (b := 0) hSS₁
            ⟨List.Perm.refl [], List.Pairwise.nil⟩
        by_cases hc₁_leaf : c₁.IsLeaf
        · rcases (isLeaf_iff_eq_leaf_unit c₁).mp hc₁_leaf with rfl
          have hroot : (OrderedTree.node () [.node () []]).HasLeafChild :=
            (OrderedTree.hasLeafChild_node_iff () _).mpr
              ⟨.node () [], List.mem_cons_self, (OrderedTree.isLeaf_node () []).mpr rfl⟩
          exact ⟨hSS, by simp [hroot, show ¬ Even 1 by decide], by simp⟩
        · have hm_pos : 1 ≤ c₁.directedEdges.length := by
            by_contra h0
            exact hc₁_leaf ((directedEdges_length_eq_zero_iff_isLeaf c₁).mp (by omega))
          have hw₁_ne := ne_nil_of_perm_range hSS₁.1 hm_pos
          have hlast_le : (planeTreeToSSWord c₁).getLast hw₁_ne ≤
              ([c₁.directedEdges.length]).head (by simp) := by
            rw [List.head_singleton]; exact (hlt_m _ (List.getLast_mem hw₁_ne)).le
          have hno_root : ¬ (OrderedTree.node () [c₁]).HasLeafChild := by
            rw [OrderedTree.hasLeafChild_node_iff]; rintro ⟨d, hd, hd_leaf⟩
            exact hc₁_leaf ((List.mem_singleton.mp hd) ▸ hd_leaf)
          refine ⟨hSS, ?_, ?_⟩
          · rw [wordLdr_append_of_le hw₁_ne (by simp) hlast_le]
            exact iff_of_true (hldr₁.mpr hc₁_lc) hno_root
          · rw [wordMnd_append_of_le hw₁_ne (by simp) hlast_le, wordMnd_singleton, Nat.add_zero,
              hmnd₁, OrderedTree.markedCount_singleton]
            simp [hc₁_lc]
    · set A : OrderedTree Unit := .node () (c₂ :: rest') with hA_def
      have hc₁_pos := c₁.one_le_nodeCount
      have hc₁_lt : c₁.nodeCount < n := by
        simp only [OrderedTree.nodeCount_node, List.map_cons, List.sum_cons] at hn; omega
      have hA_lt : A.nodeCount < n := by
        simp only [hA_def, OrderedTree.nodeCount_node, List.map_cons, List.sum_cons] at hn ⊢; omega
      rcases ih c₁.nodeCount hc₁_lt c₁ rfl with ⟨hSS₁, hldr₁, hmnd₁⟩
      rcases ih A.nodeCount hA_lt A rfl with ⟨hSSA, hldrA, hmndA⟩
      set a := A.directedEdges.length with ha_def
      set b := c₁.directedEdges.length with hb_def
      have ha_pos : 1 ≤ a := directedEdges_length_pos_of_cons () c₂ rest'
      have hlen_t := directedEdges_length_cons () c₁ (c₂ :: rest')
      have hlt_A : ∀ x ∈ planeTreeToSSWord A, x < a := fun x hx ↦
        List.mem_range.mp (hSSA.1.mem_iff.mp hx)
      by_cases hcase3 : c₁.IsLeaf ∧ ¬ A.HasLeafChild
      · rcases hcase3 with ⟨hc₁_leaf, hA_noleaf⟩
        have hb0 : b = 0 := (directedEdges_length_eq_zero_iff_isLeaf c₁).mpr hc₁_leaf
        rw [planeTreeToSSWord_case3 () (List.cons_ne_nil c₂ rest') hc₁_leaf hA_noleaf,
          ← hA_def, ← ha_def, hlen_t, ← hA_def, ← ha_def, ← hb_def, hb0, Nat.add_zero]
        have hSS : IsSSWord (a + 1) (a :: planeTreeToSSWord A) := by
          simpa using isSSWord_append_cons_map_add (L := []) (a := 0)
            ⟨List.Perm.refl [], List.Pairwise.nil⟩ hSSA
        have hevenA := hldrA.mpr hA_noleaf
        have hnot_even_t : ¬ Even (wordLdr (a :: planeTreeToSSWord A)) := by
          rw [wordLdr_cons_max hlt_A, Nat.add_comm, Nat.even_add_one]; exact not_not.mpr hevenA
        have hroot : (OrderedTree.node () (c₁ :: c₂ :: rest')).HasLeafChild :=
          (OrderedTree.hasLeafChild_node_iff () _).mpr ⟨c₁, List.mem_cons_self, hc₁_leaf⟩
        refine ⟨hSS, iff_of_false hnot_even_t (not_not.mpr hroot), ?_⟩
        rw [wordMnd_cons_max hlt_A, hmndA, OrderedTree.markedCount_cons () c₁ (c₂ :: rest'),
          ← hA_def, (isLeaf_iff_eq_leaf_unit c₁).mp hc₁_leaf]
        simp [Nat.not_odd_iff_even.mpr hevenA]
      · set R := (planeTreeToSSWord c₁).map (· + a) with hR_def
        have hword_eq : planeTreeToSSWord (.node () (c₁ :: c₂ :: rest')) =
            planeTreeToSSWord A ++ (a + b) :: R := by
          change (if c₁.IsLeaf ∧ ¬ (OrderedTree.node () (c₂ :: rest')).HasLeafChild then _
            else planeTreeToSSWord (.node () (c₂ :: rest')) ++ [_] ++ _) = _
          simp only [← hA_def, ← ha_def, ← hb_def, ← hR_def, hcase3, ↓reduceIte,
            List.append_assoc, List.singleton_append]
        rw [hword_eq, hlen_t, ← hA_def, ← ha_def, ← hb_def]
        have hwA_ne := ne_nil_of_perm_range hSSA.1 ha_pos
        have hL_lt : ∀ x ∈ planeTreeToSSWord A, x < a + b := fun x hx ↦ by
          have := hlt_A x hx; omega
        have hR_lt : ∀ y ∈ R, y < a + b := fun y hy ↦ by
          rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
          have := List.mem_range.mp (hSS₁.1.mem_iff.mp hz); omega
        have hlast_le : (planeTreeToSSWord A).getLast hwA_ne ≤ ((a + b) :: R).head (by simp) := by
          rw [List.head_cons]; exact (hL_lt _ (List.getLast_mem hwA_ne)).le
        have hleaf_iff : (OrderedTree.node () (c₁ :: c₂ :: rest')).HasLeafChild ↔
            A.HasLeafChild := by
          have hs : (OrderedTree.node () (c₁ :: c₂ :: rest')).HasLeafChild ↔
              c₁.IsLeaf ∨ A.HasLeafChild := by simp [hA_def, OrderedTree.hasLeafChild_node_iff]
          rw [hs]
          exact ⟨fun h ↦ h.elim (fun hc₁ ↦ by
            by_contra hnotA; exact hcase3 ⟨hc₁, hnotA⟩) id, Or.inr⟩
        have hR_ldr : wordLdr R = wordLdr (planeTreeToSSWord c₁) :=
          wordLdr_map_of_lt_iff fun _ _ _ _ ↦ by omega
        have hR_mnd : wordMnd R = wordMnd (planeTreeToSSWord c₁) :=
          wordMnd_map_of_lt_iff fun _ _ _ _ ↦ by omega
        have hodd₁_iff : Odd (wordLdr (planeTreeToSSWord c₁)) ↔ c₁.HasLeafChild := by
          rw [← Nat.not_even_iff_odd, hldr₁, not_not]
        refine ⟨isSSWord_append_cons_map_add hSSA hSS₁, ?_, ?_⟩
        · rw [wordLdr_append_of_le hwA_ne (by simp) hlast_le, hleaf_iff]; exact hldrA
        · rw [wordMnd_append_of_le hwA_ne (by simp) hlast_le, wordMnd_cons_max hR_lt,
            hR_mnd, hR_ldr, hmndA, hmnd₁, OrderedTree.markedCount_cons () c₁ (c₂ :: rest'),
            ← hA_def]
          simp only [hodd₁_iff]; omega

/-- For every unlabeled rooted plane tree `t` with $n$ edges, `planeTreeToSSWord t` is a list
permutation of `List.range n`. -/
theorem perm_planeTreeToSSWord (t : OrderedTree Unit) :
    (planeTreeToSSWord t).Perm (List.range t.directedEdges.length) :=
  (planeTreeToSSWord_invariants t).1.1

/-- The length of `planeTreeToSSWord t` equals the edge count `t.directedEdges.length`. -/
@[simp] theorem length_planeTreeToSSWord (t : OrderedTree Unit) :
    (planeTreeToSSWord t).length = t.directedEdges.length := by
  simpa using (perm_planeTreeToSSWord t).length_eq

/-- Every word `planeTreeToSSWord t` has pairwise distinct entries. -/
theorem nodup_planeTreeToSSWord (t : OrderedTree Unit) : (planeTreeToSSWord t).Nodup :=
  (perm_planeTreeToSSWord t).nodup_iff.mpr List.nodup_range

/-- Membership characterization for `planeTreeToSSWord t`: its entries are precisely the natural
numbers strictly below `t.directedEdges.length`. -/
theorem mem_planeTreeToSSWord_iff {t : OrderedTree Unit} {x : ℕ} :
    x ∈ planeTreeToSSWord t ↔ x < t.directedEdges.length := by
  rw [(perm_planeTreeToSSWord t).mem_iff, List.mem_range]

/-- Stack-sorting `planeTreeToSSWord t` yields a strictly increasing word. -/
theorem pairwise_lt_stackSort_planeTreeToSSWord (t : OrderedTree Unit) :
    (planeTreeToSSWord t).stackSort.Pairwise (· < ·) :=
  (planeTreeToSSWord_invariants t).1.2

/-- Every word `planeTreeToSSWord t` avoids the pattern `231`. -/
theorem avoids231_planeTreeToSSWord (t : OrderedTree Unit) :
    ∀ (i j k : ℕ) (_hij : i < j) (_hjk : j < k) (hk : k < (planeTreeToSSWord t).length),
      ¬ ((planeTreeToSSWord t)[k] < (planeTreeToSSWord t)[i] ∧
        (planeTreeToSSWord t)[i] < (planeTreeToSSWord t)[j]) :=
  (List.pairwise_lt_stackSort_iff (nodup_planeTreeToSSWord t)).mp
    (pairwise_lt_stackSort_planeTreeToSSWord t)

/-- Leftmost-decreasing-run parity invariant: `wordLdr (planeTreeToSSWord t)` is even iff the root
of `t` has no leaf among its direct children. -/
theorem even_wordLdr_planeTreeToSSWord_iff (t : OrderedTree Unit) :
    Even (wordLdr (planeTreeToSSWord t)) ↔ ¬ t.HasLeafChild :=
  (planeTreeToSSWord_invariants t).2.1

/-- Equivalent child-list form of the leftmost-decreasing-run parity invariant. -/
theorem even_wordLdr_planeTreeToSSWord_iff_forall_children (t : OrderedTree Unit) :
    Even (wordLdr (planeTreeToSSWord t)) ↔ ∀ c ∈ t.children, c.children ≠ [] := by
  rw [even_wordLdr_planeTreeToSSWord_iff, hasLeafChild_iff_not_forall_children_ne_nil, not_not]

/-- Odd parity form of the leftmost-decreasing-run invariant: `wordLdr (planeTreeToSSWord t)` is
odd iff the root of `t` has at least one leaf child. -/
theorem odd_wordLdr_planeTreeToSSWord_iff (t : OrderedTree Unit) :
    Odd (wordLdr (planeTreeToSSWord t)) ↔ t.HasLeafChild := by
  rw [← Nat.not_even_iff_odd, even_wordLdr_planeTreeToSSWord_iff, not_not]

/-- Marked-vertex statistic preservation: `wordMnd (planeTreeToSSWord t)` equals Callan's marked
internal vertex count `t.markedCount`. -/
@[simp] theorem wordMnd_planeTreeToSSWord (t : OrderedTree Unit) :
    wordMnd (planeTreeToSSWord t) = t.markedCount :=
  (planeTreeToSSWord_invariants t).2.2

end ForwardMap

/-! ### 3. The Inverse Map `ssWordToPlaneTree` and Word-Level Bijectivity -/

section InverseMap

/-- Explicit inverse map reconstructing an unlabeled rooted plane tree from a $231$-avoiding
permutation word `w : List ℕ` by splitting `w` at its maximum entry (`List.splitMax`) and
distinguishing the five cases via emptiness and `wordLdr` parity of the left and right parts. -/
def ssWordToPlaneTree (w : List ℕ) : OrderedTree Unit :=
  match _h : w.splitMax with
  | (_, none, _) => .node () []
  | (L, some _, R) =>
    if R = [] then
      let tL := ssWordToPlaneTree L
      if Even (wordLdr L) then .node () [tL] else .node () (.node () [] :: tL.children)
    else if L = [] then
      let tR := ssWordToPlaneTree R
      if Even (wordLdr R) then .node () (.node () [] :: tR.children) else .node () [tR]
    else
      .node () (ssWordToPlaneTree (R.map (· - L.length)) :: (ssWordToPlaneTree L).children)
termination_by w.length
decreasing_by
  · exact List.splitMax_left_length_lt _h
  · exact List.splitMax_right_length_lt _h
  · simpa using List.splitMax_right_length_lt _h
  · exact List.splitMax_left_length_lt _h

/-- Base case: the empty word reconstructs the single-vertex tree `.node () []`. -/
@[simp] theorem ssWordToPlaneTree_nil : ssWordToPlaneTree [] = .node () [] := by
  rw [ssWordToPlaneTree]; simp [List.splitMax_nil]

private theorem ssWordToPlaneTree_of_splitMax {w L R : List ℕ} {m : ℕ}
    (h : w.splitMax = (L, some m, R)) :
    ssWordToPlaneTree w =
      if R = [] then
        if Even (wordLdr L) then .node () [ssWordToPlaneTree L]
        else .node () (.node () [] :: (ssWordToPlaneTree L).children)
      else if L = [] then
        if Even (wordLdr R) then .node () (.node () [] :: (ssWordToPlaneTree R).children)
        else .node () [ssWordToPlaneTree R]
      else
        .node () (ssWordToPlaneTree (R.map (· - L.length)) :: (ssWordToPlaneTree L).children) := by
  conv_lhs => rw [ssWordToPlaneTree]
  split
  · next hnone => rw [h] at hnone; cases hnone
  · next L' m' R' hsome =>
    rw [h] at hsome; injection hsome with h1 h2; injection h2 with _ hR; subst h1 hR; rfl

/-- Left-inverse theorem: `ssWordToPlaneTree` recovers every rooted plane tree `t` from its word
`planeTreeToSSWord t`. -/
@[simp] theorem ssWordToPlaneTree_planeTreeToSSWord (t : OrderedTree Unit) :
    ssWordToPlaneTree (planeTreeToSSWord t) = t := by
  induction hn : t.nodeCount using Nat.strongRecOn generalizing t with
  | ind n ih =>
    rcases t with ⟨⟨⟩, _ | ⟨c₁, _ | ⟨c₂, rest'⟩⟩⟩
    · simp
    · have hc₁_lt : c₁.nodeCount < n := by
        simp only [OrderedTree.nodeCount_node, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil] at hn; omega
      have ih₁ := ih c₁.nodeCount hc₁_lt c₁ rfl
      by_cases hc₁_lc : c₁.HasLeafChild
      · rw [planeTreeToSSWord_case2 () hc₁_lc]
        have hsplit : (c₁.directedEdges.length :: planeTreeToSSWord c₁).splitMax =
            ([], some c₁.directedEdges.length, planeTreeToSSWord c₁) := by
          simpa using splitMax_append_cons_map_add (L := []) (a := 0)
            (List.Perm.refl []) (perm_planeTreeToSSWord c₁)
        have hc₁_pos : 1 ≤ c₁.directedEdges.length := by
          have := hc₁_lc.two_le_nodeCount; rw [OrderedTree.directedEdges_length]; omega
        have hR_ne := ne_nil_of_perm_range (perm_planeTreeToSSWord c₁) hc₁_pos
        have hnot_even := mt (even_wordLdr_planeTreeToSSWord_iff c₁).mp (not_not.mpr hc₁_lc)
        rw [ssWordToPlaneTree_of_splitMax hsplit]; simp [hR_ne, hnot_even, ih₁]
      · rw [planeTreeToSSWord_case1 () hc₁_lc]
        have hsplit : (planeTreeToSSWord c₁ ++ [c₁.directedEdges.length]).splitMax =
            (planeTreeToSSWord c₁, some c₁.directedEdges.length, []) := by
          simpa using splitMax_append_cons_map_add (R' := []) (b := 0)
            (perm_planeTreeToSSWord c₁) (List.Perm.refl [])
        rw [ssWordToPlaneTree_of_splitMax hsplit]
        simp [(even_wordLdr_planeTreeToSSWord_iff c₁).mpr hc₁_lc, ih₁]
    · set A : OrderedTree Unit := .node () (c₂ :: rest') with hA_def
      have hc₁_pos := c₁.one_le_nodeCount
      have hc₁_lt : c₁.nodeCount < n := by
        simp only [OrderedTree.nodeCount_node, List.map_cons, List.sum_cons] at hn; omega
      have hA_lt : A.nodeCount < n := by
        simp only [hA_def, OrderedTree.nodeCount_node, List.map_cons, List.sum_cons] at hn ⊢; omega
      have ih₁ := ih c₁.nodeCount hc₁_lt c₁ rfl
      have ihA := ih A.nodeCount hA_lt A rfl
      set a := A.directedEdges.length with ha_def
      set b := c₁.directedEdges.length with hb_def
      have hA_ne := ne_nil_of_perm_range (perm_planeTreeToSSWord A)
        (directedEdges_length_pos_of_cons () c₂ rest')
      by_cases hcase3 : c₁.IsLeaf ∧ ¬ A.HasLeafChild
      · rcases hcase3 with ⟨hc₁_leaf, hA_noleaf⟩
        rw [planeTreeToSSWord_case3 () (List.cons_ne_nil c₂ rest') hc₁_leaf hA_noleaf,
          ← hA_def, ← ha_def]
        have hsplit : (a :: planeTreeToSSWord A).splitMax = ([], some a, planeTreeToSSWord A) := by
          have hs := splitMax_append_cons_map_add (L := []) (a := 0)
            (List.Perm.refl []) (perm_planeTreeToSSWord A)
          simpa only [List.nil_append, Nat.zero_add, Nat.add_zero, List.map_id', ← ha_def]
            using hs
        rw [ssWordToPlaneTree_of_splitMax hsplit]
        simp only [hA_ne, ↓reduceIte, (even_wordLdr_planeTreeToSSWord_iff A).mpr hA_noleaf, ihA]
        rw [hA_def, (isLeaf_iff_eq_leaf_unit c₁).mp hc₁_leaf]; rfl
      · set R := (planeTreeToSSWord c₁).map (· + a) with hR_def
        have hword_eq : planeTreeToSSWord (.node () (c₁ :: c₂ :: rest')) =
            planeTreeToSSWord A ++ (a + b) :: R := by
          change (if c₁.IsLeaf ∧ ¬ (OrderedTree.node () (c₂ :: rest')).HasLeafChild then _
            else planeTreeToSSWord (.node () (c₂ :: rest')) ++ [_] ++ _) = _
          simp only [← hA_def, ← ha_def, ← hb_def, ← hR_def, hcase3, ↓reduceIte,
            List.append_assoc, List.singleton_append]
        rw [hword_eq]
        have hsplit := splitMax_append_cons_map_add (perm_planeTreeToSSWord A)
          (perm_planeTreeToSSWord c₁)
        rw [← ha_def, ← hb_def, ← hR_def] at hsplit
        rw [ssWordToPlaneTree_of_splitMax hsplit]
        by_cases hR_nil : R = []
        · have hw₁_nil : planeTreeToSSWord c₁ = [] := List.map_eq_nil_iff.mp hR_nil
          have hb0 : c₁.directedEdges.length = 0 := by
            rw [← length_planeTreeToSSWord c₁, hw₁_nil, List.length_nil]
          have hc₁_leaf := (directedEdges_length_eq_zero_iff_isLeaf c₁).mp hb0
          have hA_leaf : A.HasLeafChild := by by_contra hnotA; exact hcase3 ⟨hc₁_leaf, hnotA⟩
          have hnot_evenA := mt (even_wordLdr_planeTreeToSSWord_iff A).mp (not_not.mpr hA_leaf)
          simp only [hR_nil, ↓reduceIte, hnot_evenA, ihA]
          rw [hA_def, (isLeaf_iff_eq_leaf_unit c₁).mp hc₁_leaf]; rfl
        · have hmap_sub : R.map (· - (planeTreeToSSWord A).length) = planeTreeToSSWord c₁ := by
            rw [length_planeTreeToSSWord A, hR_def, List.map_map]
            exact List.map_id'' (fun x ↦ Nat.add_sub_cancel x a) (planeTreeToSSWord c₁)
          simp only [hR_nil, hA_ne, ↓reduceIte, hmap_sub, ih₁, ihA]
          rw [hA_def]; rfl

/-- The map `planeTreeToSSWord` is injective on all unlabeled rooted plane trees. -/
theorem planeTreeToSSWord_injective : Function.Injective planeTreeToSSWord :=
  Function.LeftInverse.injective ssWordToPlaneTree_planeTreeToSSWord

private theorem splitMax_ssWord_props {w L R : List ℕ} {m n : ℕ}
    (hw : IsSSWord n w) (hsplit : w.splitMax = (L, some m, R)) :
    n = L.length + R.length + 1 ∧ m = L.length + R.length ∧ IsSSWord L.length L ∧
      IsSSWord R.length (R.map (· - L.length)) ∧ (R.map (· - L.length)).map (· + L.length) = R := by
  rcases hw with ⟨hperm, hss⟩
  set a := L.length
  set b := R.length
  have hcat : L ++ m :: R = w := List.splitMax_append_eq hsplit
  have hnodup : w.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hnodup_cat : (L ++ m :: R).Nodup := hcat.symm ▸ hnodup
  have hnodupL : L.Nodup := (List.nodup_append.mp hnodup_cat).1
  have hnodupR : R.Nodup := ((List.nodup_append.mp hnodup_cat).2.1).of_cons
  have hn : n = a + b + 1 := by
    have hlen := hperm.length_eq
    rw [← hcat, List.length_append, List.length_cons, List.length_range] at hlen; omega
  rw [List.stackSort_eq_of_splitMax hsplit,
    List.pairwise_lt_append_stackSort_iff hnodup hsplit] at hss
  rcases hss with ⟨hssL, hssR, hcross⟩
  have hm_eq : m = a + b := by
    have hm_lt : m < n := List.mem_range.mp
      (hperm.mem_iff.mp (hcat ▸ List.mem_append_right L List.mem_cons_self))
    have hmax_in : a + b ∈ L ++ m :: R :=
      hcat.symm ▸ hperm.mem_iff.mpr (List.mem_range.mpr (by omega))
    rcases List.mem_append.mp hmax_in with hxL | hxR
    · have := List.splitMax_left_lt hsplit hxL; omega
    · rcases List.mem_cons.mp hxR with rfl | hyR
      · rfl
      · have := List.splitMax_right_le hsplit hyR; omega
  have hR_ge : ∀ y ∈ R, a ≤ y := fun y hy ↦ by
    have hsub : L.toFinset ⊆ Finset.range y := fun x hx ↦
      Finset.mem_range.mpr (hcross x (List.mem_toFinset.mp hx) y hy)
    simpa [List.toFinset_card_of_nodup hnodupL] using Finset.card_le_card hsub
  have hL_perm : L.Perm (List.range a) := by
    have hsub : (List.range a).toFinset ⊆ L.toFinset := fun k hk ↦ by
      have hk_lt : k < a := List.mem_range.mp (List.mem_toFinset.mp hk)
      have hk_in : k ∈ L ++ m :: R :=
        hcat.symm ▸ hperm.mem_iff.mpr (List.mem_range.mpr (by omega))
      rcases List.mem_append.mp hk_in with hkL | hkR
      · exact List.mem_toFinset.mpr hkL
      · rcases List.mem_cons.mp hkR with rfl | hkR'
        · omega
        · exact absurd (hR_ge k hkR') (by omega)
    have heq_fs := Finset.eq_of_subset_of_card_le hsub (by
      simp [List.toFinset_card_of_nodup hnodupL, List.toFinset_card_of_nodup List.nodup_range, a])
    refine (List.perm_ext_iff_of_nodup hnodupL List.nodup_range).mpr fun k ↦ ?_
    simpa only [← List.mem_toFinset] using (Finset.ext_iff.mp heq_fs k).symm
  have hR_shift_perm : R.Perm ((List.range b).map (· + a)) := by
    have href := perm_append_cons_map_add_range hL_perm (List.Perm.refl (List.range b))
    have hw' : (L ++ (a + b) :: R).Perm (List.range (a + b + 1)) := by
      simpa [← hcat, hm_eq, hn] using hperm
    exact (List.perm_cons (a + b)).mp ((List.perm_append_left_iff L).mp (hw'.trans href.symm))
  have hR'_perm : (R.map (· - a)).Perm (List.range b) := by
    have hid : ((List.range b).map (· + a)).map (· - a) = List.range b := by
      rw [List.map_map]; exact List.map_id'' (fun x ↦ Nat.add_sub_cancel x a) (List.range b)
    exact hid ▸ hR_shift_perm.map (· - a)
  have hR'_ss : (R.map (· - a)).stackSort.Pairwise (· < ·) :=
    (pairwise_lt_stackSort_map_iff hnodupR fun x hx y hy ↦ by
      have := hR_ge x hx; have := hR_ge y hy; omega).mpr hssR
  have hR'_round : (R.map (· - a)).map (· + a) = R := by
    rw [List.map_map]
    exact (List.map_congr_left fun y hy ↦ Nat.sub_add_cancel (hR_ge y hy)).trans (List.map_id R)
  exact ⟨hn, hm_eq, ⟨hL_perm, hssL⟩, ⟨hR'_perm, hR'_ss⟩, hR'_round⟩

/-- Right-inverse theorem: for every $231$-avoiding permutation word `w` of `List.range n`,
`ssWordToPlaneTree w` has `n` edges and `planeTreeToSSWord (ssWordToPlaneTree w) = w`. -/
theorem planeTreeToSSWord_ssWordToPlaneTree {n : ℕ} {w : List ℕ}
    (hperm : w.Perm (List.range n)) (hss : w.stackSort.Pairwise (· < ·)) :
    planeTreeToSSWord (ssWordToPlaneTree w) = w ∧
      (ssWordToPlaneTree w).directedEdges.length = n := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ihm =>
    match hsplit : w.splitMax with
    | (_, none, _) =>
      have hw : w = [] := (List.splitMax_eq_none_iff w).mp (by rw [hsplit])
      subst hw
      have hn0 : n = 0 := by simpa using hperm.length_eq.symm
      subst hn0; simp
    | (L, some top, R) =>
      have hcat : L ++ top :: R = w := List.splitMax_append_eq hsplit
      rcases splitMax_ssWord_props ⟨hperm, hss⟩ hsplit with
        ⟨hn_len, htop_eq, hSSL, hSSR', hR'_round⟩
      rcases ihm L.length (by omega) hSSL.1 hSSL.2 with ⟨ihL_word, ihL_edges⟩
      rcases ihm R.length (by omega) hSSR'.1 hSSR'.2 with ⟨ihR_word, ihR_edges⟩
      rw [ssWordToPlaneTree_of_splitMax hsplit]
      by_cases hR_nil : R = []
      · subst hR_nil
        simp only [List.length_nil, Nat.add_zero] at hn_len htop_eq
        by_cases hevenL : Even (wordLdr L)
        · simp only [↓reduceIte, hevenL]
          have htL_noleaf : ¬ (ssWordToPlaneTree L).HasLeafChild := by
            rw [← even_wordLdr_planeTreeToSSWord_iff, ihL_word]; exact hevenL
          rw [planeTreeToSSWord_case1 () htL_noleaf, ihL_word, ihL_edges,
            directedEdges_length_singleton, ihL_edges]
          exact ⟨by simpa [htop_eq] using hcat, hn_len.symm⟩
        · simp only [↓reduceIte, hevenL]
          have htL_leaf : (ssWordToPlaneTree L).HasLeafChild := by
            rw [← odd_wordLdr_planeTreeToSSWord_iff, ihL_word]
            exact Nat.not_even_iff_odd.mp hevenL
          have hcs_ne := (OrderedTree.isLeaf_def _).not.mp htL_leaf.not_isLeaf
          have hA_leaf : (OrderedTree.node () (ssWordToPlaneTree L).children).HasLeafChild := by
            rwa [node_unit_children]
          have hlen_rec : (OrderedTree.node () (.node () [] ::
              (ssWordToPlaneTree L).children)).directedEdges.length = L.length + 1 := by
            rw [directedEdges_length_cons, node_unit_children, ihL_edges]; simp
          rw [planeTreeToSSWord_case5 () hcs_ne hA_leaf, node_unit_children, ihL_word, hlen_rec]
          simp only [planeTreeToSSWord_leaf, List.map_nil, List.append_nil, Nat.add_sub_cancel]
          exact ⟨by simpa [htop_eq] using hcat, hn_len.symm⟩
      · by_cases hL_nil : L = []
        · subst hL_nil
          simp only [List.length_nil, Nat.zero_add, Nat.sub_zero, List.map_id']
            at hn_len htop_eq ihR_word ihR_edges
          have hb_pos : 1 ≤ R.length := List.length_pos_iff_ne_nil.mpr hR_nil
          by_cases hevenR : Even (wordLdr R)
          · simp only [hR_nil, ↓reduceIte, hevenR]
            have htR_noleaf : ¬ (ssWordToPlaneTree R).HasLeafChild := by
              rw [← even_wordLdr_planeTreeToSSWord_iff, ihR_word]; exact hevenR
            have hcs_ne := children_ne_nil_of_edges_pos (ihR_edges ▸ hb_pos)
            have hA_noleaf :
                ¬ (OrderedTree.node () (ssWordToPlaneTree R).children).HasLeafChild := by
              rwa [node_unit_children]
            have hlen_rec : (OrderedTree.node () (.node () [] ::
                (ssWordToPlaneTree R).children)).directedEdges.length = R.length + 1 := by
              rw [directedEdges_length_cons, node_unit_children, ihR_edges]; simp
            rw [planeTreeToSSWord_case3 () hcs_ne ((OrderedTree.isLeaf_node () []).mpr rfl)
              hA_noleaf, node_unit_children, ihR_edges, ihR_word, hlen_rec]
            exact ⟨by simpa [htop_eq] using hcat, hn_len.symm⟩
          · simp only [hR_nil, ↓reduceIte, hevenR]
            have htR_leaf : (ssWordToPlaneTree R).HasLeafChild := by
              rw [← odd_wordLdr_planeTreeToSSWord_iff, ihR_word]
              exact Nat.not_even_iff_odd.mp hevenR
            rw [planeTreeToSSWord_case2 () htR_leaf, ihR_edges, ihR_word,
              directedEdges_length_singleton, ihR_edges]
            exact ⟨by simpa [htop_eq] using hcat, hn_len.symm⟩
        · simp only [hR_nil, hL_nil, ↓reduceIte]
          have ha_pos : 1 ≤ L.length := List.length_pos_iff_ne_nil.mpr hL_nil
          have hb_pos : 1 ≤ R.length := List.length_pos_iff_ne_nil.mpr hR_nil
          have hcsL_ne := children_ne_nil_of_edges_pos (ihL_edges ▸ ha_pos)
          have hnot_leafR : ¬ (ssWordToPlaneTree (R.map (· - L.length))).IsLeaf := fun hleaf ↦ by
            have := (directedEdges_length_eq_zero_iff_isLeaf _).mpr hleaf; omega
          have hlen_rec : (OrderedTree.node () (ssWordToPlaneTree (R.map (· - L.length)) ::
              (ssWordToPlaneTree L).children)).directedEdges.length =
              L.length + R.length + 1 := by
            rw [directedEdges_length_cons, node_unit_children, ihL_edges, ihR_edges]
          by_cases hA_leaf : (ssWordToPlaneTree L).HasLeafChild
          · have hA_leaf' :
                (OrderedTree.node () (ssWordToPlaneTree L).children).HasLeafChild := by
              rwa [node_unit_children]
            rw [planeTreeToSSWord_case5 () hcsL_ne hA_leaf', node_unit_children, ihL_word,
              ihL_edges, ihR_word, hlen_rec, hR'_round]
            simp only [Nat.add_sub_cancel, List.append_assoc, List.singleton_append]
            exact ⟨by simpa [htop_eq] using hcat, hn_len.symm⟩
          · have hno_root : ¬ (OrderedTree.node () (ssWordToPlaneTree (R.map (· - L.length)) ::
                (ssWordToPlaneTree L).children)).HasLeafChild := by
              rw [OrderedTree.hasLeafChild_node_iff]; rintro ⟨d, hd, hd_leaf⟩
              rcases List.mem_cons.mp hd with rfl | hd_rest
              · exact hnot_leafR hd_leaf
              · refine hA_leaf ?_; rw [← node_unit_children (ssWordToPlaneTree L)]
                exact (OrderedTree.hasLeafChild_node_iff () _).mpr ⟨d, hd_rest, hd_leaf⟩
            rw [planeTreeToSSWord_case4 () hcsL_ne hno_root, node_unit_children, ihL_word,
              ihL_edges, ihR_word, hlen_rec, hR'_round]
            simp only [Nat.add_sub_cancel, List.append_assoc, List.singleton_append]
            exact ⟨by simpa [htop_eq] using hcat, hn_len.symm⟩

end InverseMap

/-! ### 4. Equivalence with `ssPerm n`, Marked Tree Theorem, and Benchmark -/

section MainEquivalence

private theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_; simp

private def natWordToFinWord (n : ℕ) (w : List ℕ) (hw : w.Perm (List.range n)) : List (Fin n) :=
  (List.finRange w.length).map fun i ↦
    ⟨w[i.val], List.mem_range.mp (hw.mem_iff.mp (List.getElem_mem i.isLt))⟩

private theorem map_val_natWordToFinWord (n : ℕ) (w : List ℕ) (hw : w.Perm (List.range n)) :
    (natWordToFinWord n w hw).map Fin.val = w := by
  refine List.ext_getElem (by simp [natWordToFinWord]) fun _ _ _ ↦ ?_; simp [natWordToFinWord]

private theorem perm_natWordToFinWord (n : ℕ) (w : List ℕ) (hw : w.Perm (List.range n)) :
    (natWordToFinWord n w hw).Perm (List.finRange n) := by
  have hval : ((natWordToFinWord n w hw).map Fin.val).Perm ((List.finRange n).map Fin.val) := by
    rw [map_val_natWordToFinWord, map_val_finRange]; exact hw
  have hnodup_w : (natWordToFinWord n w hw).Nodup :=
    List.Nodup.of_map Fin.val (by
      rw [map_val_natWordToFinWord]; exact hw.nodup_iff.mpr List.nodup_range)
  refine (List.perm_ext_iff_of_nodup hnodup_w (List.nodup_finRange n)).mpr fun x ↦ ?_
  simp only [List.mem_finRange, iff_true]
  have hx_val : x.val ∈ (natWordToFinWord n w hw).map Fin.val := by
    rw [hval.mem_iff, map_val_finRange]; exact List.mem_range.mpr x.isLt
  rcases List.mem_map.mp hx_val with ⟨a, ha, haval⟩
  exact Fin.ext haval ▸ ha

private theorem mem_ssPerm_iff_stackSort_map_val {n : ℕ} (ω : Perm (Fin n)) :
    ω ∈ ssPerm n ↔ (ω.toWord.map Fin.val).stackSort.Pairwise (· < ·) := by
  rw [mem_ssPerm_iff, ← Equiv.Perm.stackSort_eq_one_iff_avoidsPattern_perm231,
    ← Equiv.Perm.strictMono_stackSort_iff_eq_one]
  have hp_map : StrictMono ω.stackSort ↔ (ω.toWord).stackSort.Pairwise (· < ·) := by
    rw [Equiv.Perm.toWord_def, ← Equiv.Perm.map_finRange_stackSort, List.pairwise_iff_getElem]
    refine ⟨fun h i j hi hj hij ↦ ?_, fun h i j hij ↦ ?_⟩
    · simp only [List.length_map, List.length_finRange] at hi hj
      simpa using h (show (⟨i, hi⟩ : Fin n) < ⟨j, hj⟩ from hij)
    · have hi : i.val < ((List.finRange n).map ω.stackSort).length := by simp
      have hj : j.val < ((List.finRange n).map ω.stackSort).length := by simp
      simpa using h i.val j.val hi hj hij
  rw [hp_map]
  exact (pairwise_lt_stackSort_map_iff (f := Fin.val) ω.nodup_toWord fun _ _ _ _ ↦ Iff.rfl).symm

/-- Canonical equivalence induced by the five-case bijection $z$ between unlabeled rooted plane
trees with `n` edges and stack-sortable ($231$-avoiding) permutations of `Fin n`. -/
def planeTreeToSS (n : ℕ) :
    {t : OrderedTree Unit // t ∈ OrderedTree.treesOfNumEdgesEq n} ≃
      {ω : Perm (Fin n) // ω ∈ ssPerm n} where
  toFun t :=
    have hn : t.1.directedEdges.length = n := OrderedTree.mem_treesOfNumEdgesEq.mp t.2
    have hperm : (planeTreeToSSWord t.1).Perm (List.range n) := by
      have hp := perm_planeTreeToSSWord t.1; rwa [hn] at hp
    let wFin := natWordToFinWord n (planeTreeToSSWord t.1) hperm
    ⟨Equiv.Perm.ofWord wFin (perm_natWordToFinWord n _ hperm), by
      rw [mem_ssPerm_iff_stackSort_map_val, Equiv.Perm.toWord_ofWord, map_val_natWordToFinWord]
      exact pairwise_lt_stackSort_planeTreeToSSWord t.1⟩
  invFun ω :=
    let w := ω.1.toWord.map Fin.val
    have hperm : w.Perm (List.range n) := by
      rw [← map_val_finRange]; exact ω.1.perm_toWord_finRange.map Fin.val
    have hss := (mem_ssPerm_iff_stackSort_map_val ω.1).mp ω.2
    ⟨ssWordToPlaneTree w, OrderedTree.mem_treesOfNumEdgesEq.mpr
      (planeTreeToSSWord_ssWordToPlaneTree hperm hss).2⟩
  left_inv t := by
    apply Subtype.ext; dsimp only
    rw [Equiv.Perm.toWord_ofWord, map_val_natWordToFinWord, ssWordToPlaneTree_planeTreeToSSWord]
  right_inv ω := by
    apply Subtype.ext; apply Equiv.Perm.toWord_injective
    apply List.map_injective_iff.mpr Fin.val_injective; dsimp only
    have hperm : (ω.1.toWord.map Fin.val).Perm (List.range n) := by
      rw [← map_val_finRange]; exact ω.1.perm_toWord_finRange.map Fin.val
    have hss := (mem_ssPerm_iff_stackSort_map_val ω.1).mp ω.2
    rw [Equiv.Perm.toWord_ofWord, map_val_natWordToFinWord,
      (planeTreeToSSWord_ssWordToPlaneTree hperm hss).1]

/-- The one-line word of `(planeTreeToSS n t).1`, mapped to `ℕ`, equals `planeTreeToSSWord t.1`. -/
@[simp] theorem map_val_toWord_planeTreeToSS (n : ℕ)
    (t : {t : OrderedTree Unit // t ∈ OrderedTree.treesOfNumEdgesEq n}) :
    (planeTreeToSS n t).1.toWord.map Fin.val = planeTreeToSSWord t.1 := by
  simp only [planeTreeToSS, Equiv.coe_fn_mk, Equiv.Perm.toWord_ofWord, map_val_natWordToFinWord]

/-- The inverse `(planeTreeToSS n).symm` applies `ssWordToPlaneTree` to the `ℕ`-valued one-line
word of `ω`. -/
@[simp] theorem planeTreeToSS_symm_apply (n : ℕ) (ω : {ω : Perm (Fin n) // ω ∈ ssPerm n}) :
    ((planeTreeToSS n).symm ω).1 = ssWordToPlaneTree (ω.1.toWord.map Fin.val) := by
  unfold planeTreeToSS; rfl

/-- Under `planeTreeToSS n`, `permMnd` equals Callan's marked internal vertex count
`t.1.markedCount`. -/
@[simp] theorem permMnd_planeTreeToSS (n : ℕ)
    (t : {t : OrderedTree Unit // t ∈ OrderedTree.treesOfNumEdgesEq n}) :
    permMnd (planeTreeToSS n t).1 = t.1.markedCount := by
  rw [permMnd_def]
  have hmnd : wordMnd ((planeTreeToSS n t).1.toWord.map Fin.val) =
      wordMnd (planeTreeToSS n t).1.toWord := wordMnd_map_of_lt_iff fun _ _ _ _ ↦ Iff.rfl
  rw [← hmnd, map_val_toWord_planeTreeToSS, wordMnd_planeTreeToSSWord]

/-- Under `planeTreeToSS n`, `permLdr` is even iff the root of `t.1` has no leaf child. -/
theorem even_permLdr_planeTreeToSS_iff (n : ℕ)
    (t : {t : OrderedTree Unit // t ∈ OrderedTree.treesOfNumEdgesEq n}) :
    Even (permLdr (planeTreeToSS n t).1) ↔ ¬ t.1.HasLeafChild := by
  rw [permLdr_def]
  have hldr : wordLdr ((planeTreeToSS n t).1.toWord.map Fin.val) =
      wordLdr (planeTreeToSS n t).1.toWord := wordLdr_map_of_lt_iff fun _ _ _ _ ↦ Iff.rfl
  rw [← hldr, map_val_toWord_planeTreeToSS, even_wordLdr_planeTreeToSSWord_iff]

/-- Under `planeTreeToSS n`, `permLdr` is odd iff the root of `t.1` has a leaf child. -/
theorem odd_permLdr_planeTreeToSS_iff (n : ℕ)
    (t : {t : OrderedTree Unit // t ∈ OrderedTree.treesOfNumEdgesEq n}) :
    Odd (permLdr (planeTreeToSS n t).1) ↔ t.1.HasLeafChild := by
  rw [← Nat.not_even_iff_odd, even_permLdr_planeTreeToSS_iff, not_not]

/-- Explicit one-to-one correspondence between unlabeled rooted plane trees with `n` edges and `k`
marked internal vertices and stack-sortable permutations of `Fin n` with `permMnd ω = k`. -/
def markedTreeToSS_mnd (n k : ℕ) :
    {t : OrderedTree Unit // t ∈ OrderedTree.treesOfNumEdgesEq n ∧ t.markedCount = k} ≃
      {ω : Perm (Fin n) // ω ∈ ssPerm n ∧ permMnd ω = k} where
  toFun t :=
    let ω := planeTreeToSS n ⟨t.1, t.2.1⟩
    ⟨ω.1, ω.2, by rw [permMnd_planeTreeToSS, t.2.2]⟩
  invFun ω :=
    let t := (planeTreeToSS n).symm ⟨ω.1, ω.2.1⟩
    ⟨t.1, t.2, by
      have h := permMnd_planeTreeToSS n t
      rw [(planeTreeToSS n).apply_symm_apply] at h; exact h.symm.trans ω.2.2⟩
  left_inv t := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((planeTreeToSS n).symm_apply_apply ⟨t.1, t.2.1⟩)
  right_inv ω := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((planeTreeToSS n).apply_symm_apply ⟨ω.1, ω.2.1⟩)

/-- Equinumerosity of `n`-edge rooted plane trees having `k` marked internal vertices with
stack-sortable permutations of length `n` having `k` maximum non-overlapping descents. -/
theorem markedTree_mnd_equiv (n k : ℕ) :
    ((OrderedTree.treesOfNumEdgesEq n).filter fun t ↦ t.markedCount = k).card =
      ((ssPerm n).filter fun ω ↦ permMnd ω = k).card := by
  refine Finset.card_bij (fun t ht ↦ (planeTreeToSS n ⟨t, (Finset.mem_filter.mp ht).1⟩).1)
    (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun ω hω ↦ ?_)
  · rcases Finset.mem_filter.mp ht with ⟨ht_mem, ht_mnd⟩
    exact Finset.mem_filter.mpr ⟨(planeTreeToSS n ⟨t, ht_mem⟩).2, by
      rw [permMnd_planeTreeToSS, ht_mnd]⟩
  · have hsub : planeTreeToSS n ⟨t₁, (Finset.mem_filter.mp ht₁).1⟩ =
        planeTreeToSS n ⟨t₂, (Finset.mem_filter.mp ht₂).1⟩ := Subtype.ext heq
    exact congrArg Subtype.val ((planeTreeToSS n).injective hsub)
  · rcases Finset.mem_filter.mp hω with ⟨hω_mem, hω_mnd⟩
    let t := (planeTreeToSS n).symm ⟨ω, hω_mem⟩
    have ht_mnd : t.1.markedCount = k := by
      have h := permMnd_planeTreeToSS n t
      rw [(planeTreeToSS n).apply_symm_apply] at h; exact h.symm.trans hω_mnd
    exact ⟨t.1, Finset.mem_filter.mpr ⟨t.2, ht_mnd⟩,
      congrArg Subtype.val ((planeTreeToSS n).apply_symm_apply ⟨ω, hω_mem⟩)⟩

/-- Generating polynomial identity equating the distribution of Callan's marked-vertex count over
`n`-edge rooted plane trees with the distribution of `permMnd` over `ssPerm n`. -/
theorem sum_pow_markedCount_eq_sum_pow_permMnd {R : Type*} [CommSemiring R] (n : ℕ) (x : R) :
    ∑ t ∈ OrderedTree.treesOfNumEdgesEq n, x ^ t.markedCount =
      ∑ ω ∈ ssPerm n, x ^ permMnd ω := by
  rw [← Finset.sum_attach (OrderedTree.treesOfNumEdgesEq n), ← Finset.sum_attach (ssPerm n)]
  exact Fintype.sum_equiv (planeTreeToSS n)
    (fun t ↦ x ^ t.1.markedCount) (fun ω ↦ x ^ permMnd ω.1)
    fun t ↦ by rw [permMnd_planeTreeToSS]

/-- Catalan enumeration of stack-sortable permutations `ssPerm n`, deduced directly from the
bijection `planeTreeToSS n` and `OrderedTree.card_treesOfNumEdgesEq`. -/
theorem card_ssPerm_eq_catalan (n : ℕ) : (ssPerm n).card = catalan n := by
  rw [← OrderedTree.card_treesOfNumEdgesEq n, ← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr (planeTreeToSS n)).symm

/-- Ten-edge unlabeled rooted plane tree with `4` internal vertices having at least one leaf child.
-/
def figure2Tree : OrderedTree Unit :=
  .node ()
    [ .node () [.node () [], .node () [.node () []]],
      .node () [],
      .node () [.node () [.node () []], .node () [.node () []]] ]

/-- Verification of `figure2Tree` (`10` edges, `4` marked internal vertices): `planeTreeToSSWord`
sends `figure2Tree` to `[5, 1, 0, 3, 2, 4, 9, 8, 7, 6]` (corresponding in `1`-based labels to
`6 2 1 4 3 5 (10) 9 8 7`), with odd `wordLdr` (`3`), `wordMnd = 4` matching `markedCount`, and
exact inverse recovery under `ssWordToPlaneTree`. -/
theorem figure2_benchmark :
    planeTreeToSSWord figure2Tree = [5, 1, 0, 3, 2, 4, 9, 8, 7, 6] ∧
      ((planeTreeToSSWord figure2Tree).map (· + 1) =
        [6, 2, 1, 4, 3, 5, 10, 9, 8, 7]) ∧
      wordLdr (planeTreeToSSWord figure2Tree) = 3 ∧
      Odd (wordLdr (planeTreeToSSWord figure2Tree)) ∧
      wordMnd (planeTreeToSSWord figure2Tree) = 4 ∧
      figure2Tree.markedCount = 4 ∧
      ssWordToPlaneTree [5, 1, 0, 3, 2, 4, 9, 8, 7, 6] = figure2Tree := by
  have hw : planeTreeToSSWord figure2Tree = [5, 1, 0, 3, 2, 4, 9, 8, 7, 6] := by decide
  have hm : figure2Tree.markedCount = 4 := by decide
  have hmnd : wordMnd (planeTreeToSSWord figure2Tree) = 4 := by
    rw [wordMnd_planeTreeToSSWord, hm]
  have hinv : ssWordToPlaneTree [5, 1, 0, 3, 2, 4, 9, 8, 7, 6] = figure2Tree := by
    rw [← hw, ssWordToPlaneTree_planeTreeToSSWord]
  have hldr : wordLdr (planeTreeToSSWord figure2Tree) = 3 := by rw [hw]; simp
  exact ⟨hw, by rw [hw]; decide, hldr, by rw [hldr]; decide, hmnd, hm, hinv⟩

/-- At the `1`-edge boundary `t = .node () [.node () []]`, the unique child `c₁ = .node () []` has
no leaf child (`¬ c₁.HasLeafChild`), while `t` itself has `c₁` as a leaf child and
`wordLdr (planeTreeToSSWord t) = 1` is odd (matching `odd_wordLdr_planeTreeToSSWord_iff`). -/
theorem planeTree_case1_one_edge_ldr_odd :
    let c₁ : OrderedTree Unit := .node () []
    let t : OrderedTree Unit := .node () [c₁]
    t.directedEdges.length = 1 ∧
      ¬ c₁.HasLeafChild ∧
      t.HasLeafChild ∧
      planeTreeToSSWord t = [0] ∧
      wordLdr (planeTreeToSSWord t) = 1 ∧
      Odd (wordLdr (planeTreeToSSWord t)) := by
  have hw : planeTreeToSSWord (.node () [.node () []]) = [0] := by decide
  have hldr : wordLdr (planeTreeToSSWord (.node () [.node () []])) = 1 := by rw [hw]; simp
  exact ⟨by decide, by decide, by decide, hw, hldr, by rw [hldr]; decide⟩

end MainEquivalence

end Papers.arxiv_2310_17236
end
