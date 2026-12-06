module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz F. Afra Brito, Marcelo Keese
   Albertini, Bruno A. N. Travençolo, "A Dynamic Data Structure for Representing Timed
   Transitive Closures on Disk", arXiv:2306.13937, https://arxiv.org/abs/2306.13937. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.DataStructure.BPlusTree.Basic
public import CslibFrontier.DataStructure.BPlusTree.Insert
public import CslibFrontier.DataStructure.BPlusTree.MinMax
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound

import Mathlib.Tactic.Linarith

/-!
# B+-Tree Join Operation (Appendix A.1)

Formalization of Appendix A.1 (`subsec:join`, `main.tex:743-800`) of Brito, Albertini, and
Travençolo, *"A Dynamic Data Structure for Representing Timed Transitive Closures on Disk"*
(`arXiv:2306.13937`), implemented directly on the upstream `Cslib.DataStructure.BPlusTree`
carrier (`CslibFrontier.DataStructure.BPlusTree.{Basic,Insert,MinMax}`) with disk-page
accesses tracked in `Cslib.Algorithms.Lean.TimeM ℕ`:

* **Algorithm 3 (`alg:join`, `main.tex:758-785`)**: `bPlusJoinM` (`bPlusJoin`), descending
  to the matching height along the rightmost spine of $T_{\mathrm{left}}$ (`joinRightAux`) or
  leftmost spine of $T_{\mathrm{right}}$ (`joinLeftAux`), merging or equally sharing nodes,
  and propagating splits upward;
* **Full functional correctness (`bPlusJoinM_correct`)**: preserves `BPlusTree.IsWF`,
  concatenates `toList`, bounds height by `max h_L h_R + 1`, and preserves height strictly
  when the taller root has width `≤ 2 * t - 2`;
* **Theorem 4 (`main.tex:787-800`)**: `time_bPlusJoinM_le` and `bPlusJoinM_costIsBigO`,
  establishing the $O(|\mathrm{height}(T_{\mathrm{left}}) - \mathrm{height}(T_{\mathrm{right}})|)$
  worst-case disk-page complexity.

## Main definitions

* `Papers.arxiv_2306_13937.mergeOrShareLeaf`, `mergeOrShareNode`: `merge`/`share` primitives.
* `Papers.arxiv_2306_13937.joinRightAux`, `joinLeftAux`: spine descent and split propagation.
* `Papers.arxiv_2306_13937.bPlusJoinM`, `bPlusJoin`: Algorithm 3 (`alg:join`).

## Main results

* `time_bPlusJoinM_le`, `bPlusJoinM_costIsBigO`: **Theorem 4** (`main.tex:787-800`).
* `bPlusJoinM_correct`: full well-formedness, sorted-list model, and sharp height invariants.
-/

public section

namespace Papers.arxiv_2306_13937

open Cslib Cslib.Algorithms.Lean Cslib.DataStructure Cslib.DataStructure.BPlusTree Filter

/-! ### Merging and Equal-Sharing Primitives (`merge` and `share` in Algorithm 3) -/

/-- Merge two leaves `ls` and `rs` if their combined length fits in `2 * t - 1`; otherwise
equally share them at `mid = (ls ++ rs).length / 2` and promote the first key of the right
half (`main.tex:765-769`). -/
@[expose] def mergeOrShareLeaf {α β : Type} (t : ℕ) (ls rs : List (α × β)) : InsertResult α β :=
  let all := ls ++ rs
  if all.length ≤ 2 * t - 1 then .tree (.leaf all)
  else
    let mid := all.length / 2
    match all.drop mid with
    | [] => .tree (.leaf all)
    | p :: right => .split (.leaf (all.take mid)) p.1 (.leaf (p :: right))

/-- Merge two interior nodes `(lf, lr)` and `(rf, rr)` around separator `sep` if their
combined separator list `lr ++ (sep, rf) :: rr` has length `≤ 2 * t - 1`; otherwise equally
share them at `mid = all.length / 2` and promote the middle separator (`main.tex:765-769`). -/
@[expose] def mergeOrShareNode {α β : Type} (t : ℕ)
    (lf : BPlusTree α β) (lr : List (Branch α β)) (sep : α)
    (rf : BPlusTree α β) (rr : List (Branch α β)) : InsertResult α β :=
  let all := lr ++ (sep, rf) :: rr
  if all.length ≤ 2 * t - 1 then .tree (.node lf all)
  else
    let mid := all.length / 2
    match all.drop mid with
    | [] => .tree (.node lf all)
    | (s, c) :: right => .split (.node lf (all.take mid)) s (.node c right)

private theorem toList_mergeOrShareLeaf {α β : Type} (t : ℕ) (ls rs : List (α × β)) :
    (mergeOrShareLeaf t ls rs).toList = ls ++ rs := by
  unfold mergeOrShareLeaf
  dsimp only
  split_ifs
  · simp
  · split
    · simp
    · next p right heq =>
      rw [InsertResult.toList_split, toList_leaf, toList_leaf, ← heq, List.take_append_drop]

private theorem toList_mergeOrShareNode {α β : Type} (t : ℕ)
    (lf : BPlusTree α β) (lr : List (Branch α β)) (sep : α)
    (rf : BPlusTree α β) (rr : List (Branch α β)) :
    (mergeOrShareNode t lf lr sep rf rr).toList =
      (BPlusTree.node lf lr).toList ++ (BPlusTree.node rf rr).toList := by
  have hall : (BPlusTree.node lf (lr ++ (sep, rf) :: rr)).toList =
      (BPlusTree.node lf lr).toList ++ (BPlusTree.node rf rr).toList := by
    simp [List.append_assoc]
  unfold mergeOrShareNode
  dsimp only
  split_ifs
  · exact hall
  · split
    · exact hall
    · next s c right heq =>
      rw [← hall]
      conv_rhs => rw [toList_node, ← List.take_append_drop ((lr ++ (sep, rf) :: rr).length / 2)
        (lr ++ (sep, rf) :: rr), heq]
      simp [List.append_assoc]

private theorem sep_mergeOrShareLeaf {α β : Type} [LinearOrder α] (t : ℕ)
    {ls rs : List (α × β)} (hs : (ls ++ rs).IsSortedAssoc) :
    Sep (mergeOrShareLeaf t ls rs) := by
  unfold mergeOrShareLeaf
  dsimp only
  split_ifs
  · exact Separated.leaf
  · split
    · exact Separated.leaf
    · next p right heq =>
      have he : ls ++ rs = (ls ++ rs).take ((ls ++ rs).length / 2) ++ p :: right := by
        rw [← heq, List.take_append_drop]
      rw [he, List.isSortedAssoc_append_iff] at hs
      refine ⟨.leaf, .leaf, fun q hq ↦ hs.2.2 q (by simpa using hq) p List.mem_cons_self,
        fun q hq ↦ ?_⟩
      rw [toList_leaf] at hq
      rcases List.mem_cons.1 hq with rfl | hq
      exacts [le_rfl, ((List.isSortedAssoc_cons_iff.1 hs.2.1).1 q hq).le]

private theorem sep_of_node_split_at {α β : Type} [LinearOrder α]
    {first : BPlusTree α β} {rest : List (Branch α β)} (k : ℕ)
    (h : Separated (.node first rest)) (hne : ∀ e ∈ rest, e.2.toList ≠ [])
    {s : α} {c : BPlusTree α β} {right : List (Branch α β)}
    (heq : rest.drop k = (s, c) :: right) :
    Sep (.split (.node first (rest.take k)) s (.node c right)) := by
  have hmem : ∀ e ∈ (s, c) :: right, e ∈ rest := fun e he ↦
    List.mem_of_mem_drop (heq ▸ he)
  have hdrop : ((s, c) :: right).Pairwise fun a b : Branch α β ↦
      ∀ p ∈ a.2.toList, p.1 < b.1 :=
    heq ▸ h.pairwise.sublist (List.drop_sublist k rest)
  obtain ⟨hd₁, hd₂⟩ := List.pairwise_cons.1 hdrop
  have hsc : (s, c) ∈ rest := hmem _ List.mem_cons_self
  have htake : ∀ a ∈ rest.take k, ∀ p ∈ a.2.toList, p.1 < s := by
    have hp := h.pairwise
    rw [← List.take_append_drop k rest, heq] at hp
    exact fun a ha ↦ (List.pairwise_append.1 hp).2.2 a ha (s, c) List.mem_cons_self
  refine ⟨.node h.first (fun e he ↦ h.of_mem_rest (List.mem_of_mem_take he))
      (fun e he p hp ↦ h.le_of_mem (List.mem_of_mem_take he) hp)
      (h.pairwise.sublist (List.take_sublist _ _))
      (fun e he p hp ↦ h.lt_of_mem_first (List.mem_of_mem_take he) hp),
    .node (h.of_mem_rest hsc)
      (fun e he ↦ h.of_mem_rest (hmem e (List.mem_cons_of_mem _ he)))
      (fun e he p hp ↦ h.le_of_mem (hmem e (List.mem_cons_of_mem _ he)) hp) hd₂
      (fun e he p hp ↦ hd₁ e he p hp), fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [toList_node, List.mem_append, List.mem_flatMap] at hp
    rcases hp with hp | ⟨a, ha, hp⟩
    · exact h.lt_of_mem_first hsc hp
    · exact htake a ha p hp
  · rw [toList_node, List.mem_append, List.mem_flatMap] at hp
    rcases hp with hp | ⟨e, he, hp⟩
    · exact h.le_of_mem hsc hp
    · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (hne (s, c) hsc)
      exact (h.le_of_mem hsc hq).trans ((hd₁ e he q hq).le.trans
        (h.le_of_mem (hmem e (List.mem_cons_of_mem _ he)) hp))

private theorem linked_append_cons {α β : Type} [LinearOrder α]
    {lf : BPlusTree α β} {lr : List (Branch α β)} {sep : α}
    {rf : BPlusTree α β} {rr : List (Branch α β)}
    (hl : Linked lf lr) (hr : Linked rf rr)
    (hlt : ∀ p ∈ (BPlusTree.node lf lr).toList, p.1 < sep)
    (hle : ∀ p ∈ rf.toList, sep ≤ p.1) :
    Linked lf (lr ++ (sep, rf) :: rr) := by
  induction lr generalizing lf with
  | nil =>
    exact ⟨fun p hp ↦ hlt p (by simpa using hp), hle, hr⟩
  | cons e lr ih =>
    obtain ⟨s, c⟩ := e
    obtain ⟨h1, h2, h3⟩ := hl
    refine ⟨h1, h2, ih h3 fun p hp ↦ hlt p ?_⟩
    rw [toList_node] at hp ⊢
    rcases List.mem_append.1 hp with hp | hp
    · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨(s, c), List.mem_cons_self, hp⟩)
    · rw [List.mem_flatMap] at hp
      rcases hp with ⟨e', he', hp'⟩
      exact List.mem_append_right _
        (List.mem_flatMap.2 ⟨e', List.mem_cons_of_mem _ he', hp'⟩)

private theorem sep_mergeOrShareNode {α β : Type} [LinearOrder α] (t : ℕ)
    {lf : BPlusTree α β} {lr : List (Branch α β)} {sep : α}
    {rf : BPlusTree α β} {rr : List (Branch α β)}
    (hl : Separated (.node lf lr)) (hr : Separated (.node rf rr))
    (hneL : ∀ e ∈ lr, e.2.toList ≠ [])
    (hneRf : rf.toList ≠ []) (hneR : ∀ e ∈ rr, e.2.toList ≠ [])
    (hlt : ∀ p ∈ (BPlusTree.node lf lr).toList, p.1 < sep)
    (hle : ∀ p ∈ (BPlusTree.node rf rr).toList, sep ≤ p.1) :
    Sep (mergeOrShareNode t lf lr sep rf rr) := by
  have hlink : Linked lf (lr ++ (sep, rf) :: rr) :=
    linked_append_cons hl.linked hr.linked hlt
      (fun p hp ↦ hle p (by rw [toList_node]; exact List.mem_append_left _ hp))
  have hne_all : ∀ e ∈ lr ++ (sep, rf) :: rr, e.2.toList ≠ [] := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact hneL e he
    · rcases List.mem_cons.1 he with rfl | he
      · exact hneRf
      · exact hneR e he
  have hsep_all : Separated (.node lf (lr ++ (sep, rf) :: rr)) := by
    refine separated_node_of_linked hlink hl.first ?_ hne_all
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact hl.of_mem_rest he
    · rcases List.mem_cons.1 he with rfl | he
      · exact hr.first
      · exact hr.of_mem_rest he
  unfold mergeOrShareNode
  dsimp only
  split_ifs
  · exact hsep_all
  · split
    · exact hsep_all
    · next s c right heq =>
      exact sep_of_node_split_at _ hsep_all hne_all heq

/-- Shape predicate for `InsertResult` during `join`. -/
private def JoinShape {α β : Type} (t h : ℕ) (reqOcc : Bool) : InsertResult α β → Prop
  | .tree c =>
      Balanced c ∧ c.height = h ∧ (∀ c' ∈ c.children, Occupied t c') ∧
      c.width ≤ 2 * t - 1 ∧ ((∀ entries, c ≠ .leaf entries) → 1 ≤ c.width) ∧
      (reqOcc = true → Occupied t c)
  | .split a _ b => Good t h a ∧ Good t h b

private theorem joinShape_mergeOrShareLeaf {α β : Type} {t : ℕ} (ht : 2 ≤ t)
    {ls rs : List (α × β)} (hls : ls.length ≤ 2 * t - 1) (hrs : rs.length ≤ 2 * t - 1)
    {reqOcc : Bool} (hocc : reqOcc = true → t - 1 ≤ ls.length ∨ t - 1 ≤ rs.length) :
    JoinShape t 1 reqOcc (mergeOrShareLeaf t ls rs) := by
  unfold mergeOrShareLeaf
  dsimp only
  set L := (ls ++ rs).length with hLdef
  have hLsum : L = ls.length + rs.length := by rw [hLdef, List.length_append]
  by_cases hle : L ≤ 2 * t - 1
  · simp only [hle, ↓reduceIte, JoinShape, width_leaf, children_leaf]
    refine ⟨.leaf, rfl, by simp, hle, fun hne ↦ absurd rfl (hne _), fun hreq ↦ ?_⟩
    have hor := hocc hreq
    exact .leaf (by omega) hle
  · simp only [hle, ↓reduceIte]
    have hL_ge : 2 * t ≤ L := by omega
    have hL_le : L ≤ 4 * t - 2 := by omega
    split
    · next heq =>
      have hdrop_nil : L ≤ L / 2 := List.drop_eq_nil_iff.1 heq
      omega
    · next p right heq =>
      have hrl : right.length + 1 = L - L / 2 := by
        have h := congrArg List.length heq
        simp only [List.length_drop, List.length_cons] at h
        omega
      have htl : ((ls ++ rs).take (L / 2)).length = L / 2 := by
        rw [List.length_take]
        omega
      refine ⟨⟨.leaf, rfl, .leaf (by omega) (by omega)⟩,
        ⟨.leaf, rfl, .leaf (by simp; omega) (by simp; omega)⟩⟩

private theorem joinShape_mergeOrShareNode {α β : Type} {t h : ℕ} (ht : 2 ≤ t)
    {lf : BPlusTree α β} {lr : List (Branch α β)} {sep : α}
    {rf : BPlusTree α β} {rr : List (Branch α β)}
    (hlf : Good t h lf) (hlr : ∀ e ∈ lr, Good t h e.2)
    (hrf : Good t h rf) (hrr : ∀ e ∈ rr, Good t h e.2)
    (hlw : lr.length ≤ 2 * t - 1) (hrw : rr.length ≤ 2 * t - 1)
    {reqOcc : Bool} (hocc : reqOcc = true → t - 1 ≤ lr.length ∨ t - 1 ≤ rr.length) :
    JoinShape t (h + 1) reqOcc (mergeOrShareNode t lf lr sep rf rr) := by
  let all := lr ++ (sep, rf) :: rr
  have hall_good : ∀ e ∈ all, Good t h e.2 := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact hlr e he
    · rcases List.mem_cons.1 he with rfl | he
      · exact hrf
      · exact hrr e he
  set L := all.length with hLdef
  have hall_len : L = lr.length + 1 + rr.length := by
    rw [hLdef]; simp [all]; omega
  unfold mergeOrShareNode
  dsimp only
  change JoinShape t (h + 1) reqOcc
    (if L ≤ 2 * t - 1 then .tree (.node lf all)
     else match all.drop (L / 2) with
       | [] => .tree (.node lf all)
       | (s, c) :: right => .split (.node lf (all.take (L / 2))) s (.node c right))
  by_cases hle : L ≤ 2 * t - 1
  · simp only [hle, ↓reduceIte, JoinShape, width_node]
    have hb : Balanced (.node lf all) :=
      .node hlf.balanced (fun e he ↦ (hall_good e he).balanced)
        (fun e he ↦ (hall_good e he).height_eq.trans hlf.height_eq.symm)
    refine ⟨hb, by rw [hb.height_node, hlf.height_eq], ?_, hle, fun _ ↦ by omega, fun hreq ↦ ?_⟩
    · simp only [children_node, List.mem_cons, List.mem_map]
      rintro c (rfl | ⟨e, he, rfl⟩)
      · exact hlf.occupied
      · exact (hall_good e he).occupied
    · have hor := hocc hreq
      exact .node (by omega) hle hlf.occupied fun e he ↦ (hall_good e he).occupied
  · simp only [hle, ↓reduceIte]
    have hL_ge : 2 * t ≤ L := by omega
    have hL_le : L ≤ 4 * t - 1 := by omega
    split
    · next heq =>
      have hdrop_nil : L ≤ L / 2 := List.drop_eq_nil_iff.1 heq
      omega
    · next s c right heq =>
      have hmem : (s, c) ∈ all := List.mem_of_mem_drop (heq ▸ List.mem_cons_self)
      have hright : ∀ e ∈ right, e ∈ all := fun e he ↦
        List.mem_of_mem_drop (heq ▸ List.mem_cons_of_mem _ he)
      have hrl : right.length + 1 = L - L / 2 := by
        have h := congrArg List.length heq
        simp only [List.length_drop, List.length_cons] at h
        omega
      have htl : (all.take (L / 2)).length = L / 2 := by
        rw [List.length_take]
        omega
      refine ⟨good_node hlf (fun e he ↦ hall_good e (List.mem_of_mem_take he))
          (by omega) (by omega),
        good_node (hall_good _ hmem) (fun e he ↦ hall_good e (hright e he))
          (by omega) (by omega)⟩

/-! ### Algorithm 3 (`alg:join`, Section A.1): `join` on B+-Trees -/

/-- Recursive `joinRight` helper for Algorithm 3 (`main.tex:762-774`): descends `d` steps
along the rightmost spine of `l`, merges/shares at matching height with `r`, and propagates
at most one split upward via `InsertResult.ofNode`. -/
@[expose] def joinRightAux {α β : Type} (t : ℕ) (sep : α) :
    ℕ → BPlusTree α β → BPlusTree α β → TimeM ℕ (InsertResult α β)
  | 0, .leaf ls, .leaf rs => do
    TimeM.tick 2
    pure (mergeOrShareLeaf t ls rs)
  | 0, .node lf lr, .node rf rr => do
    TimeM.tick 2
    pure (mergeOrShareNode t lf lr sep rf rr)
  | 0, l, r => do
    TimeM.tick 2
    pure (.split l sep r)
  | d + 1, .node first rest, r => do
    TimeM.tick 1
    match rest.reverse with
    | [] =>
      let res ← joinRightAux t sep d first r
      TimeM.tick 1
      match res with
      | .tree c => pure (.tree (.node c []))
      | .split a s b => pure (InsertResult.ofNode t a [(s, b)])
    | (sLast, cLast) :: revInit =>
      let init := revInit.reverse
      let res ← joinRightAux t sep d cLast r
      TimeM.tick 1
      match res with
      | .tree c => pure (.tree (.node first (init ++ [(sLast, c)])))
      | .split a s b => pure (InsertResult.ofNode t first (init ++ [(sLast, a), (s, b)]))
  | _ + 1, l, r => do
    TimeM.tick 1
    pure (.split l sep r)

/-- Symmetric recursive `joinLeft` helper for Algorithm 3 (`main.tex:751, 781`): descends `d`
steps along the leftmost spine of `r`, merges/shares at matching height with `l`, and
propagates at most one split upward via `InsertResult.ofNode`. -/
@[expose] def joinLeftAux {α β : Type} (t : ℕ) (sep : α) :
    ℕ → BPlusTree α β → BPlusTree α β → TimeM ℕ (InsertResult α β)
  | 0, .leaf ls, .leaf rs => do
    TimeM.tick 2
    pure (mergeOrShareLeaf t ls rs)
  | 0, .node lf lr, .node rf rr => do
    TimeM.tick 2
    pure (mergeOrShareNode t lf lr sep rf rr)
  | 0, l, r => do
    TimeM.tick 2
    pure (.split l sep r)
  | d + 1, l, .node first rest => do
    TimeM.tick 1
    let res ← joinLeftAux t sep d l first
    TimeM.tick 1
    match res with
    | .tree c => pure (.tree (.node c rest))
    | .split a s b => pure (InsertResult.ofNode t a ((s, b) :: rest))
  | _ + 1, l, r => do
    TimeM.tick 1
    pure (.split l sep r)

/-- Non-empty core of Algorithm 3 (`main.tex:776-783`): links leaves, invokes `joinRightAux`
or `joinLeftAux`, and creates a new root node if the root splits. -/
@[expose] def bPlusJoinCoreM {α β : Type} (t : ℕ) (sep : α) (l r : BPlusTree α β) :
    TimeM ℕ (BPlusTree α β) := do
  TimeM.tick 2
  if r.height ≤ l.height then
    let res ← joinRightAux t sep (l.height - r.height) l r
    match res with
    | .tree tr => pure tr
    | .split a s b => TimeM.tick 1 >>= fun _ ↦ pure (BPlusTree.node a [(s, b)])
  else
    let res ← joinLeftAux t sep (r.height - l.height) l r
    match res with
    | .tree tr => pure tr
    | .split a s b => TimeM.tick 1 >>= fun _ ↦ pure (BPlusTree.node a [(s, b)])

/-- **Algorithm 3 (`alg:join`, `main.tex:758-785`)**: joins two B+-trees `l` and `r` whose
keys in `l` are strictly below all keys in `r`, returning the merged B+-tree in `TimeM ℕ`
counting disk-page accesses. When either tree is empty (`leaf []`), returns the other tree
at `0` page cost (`main.tex:847`). -/
@[expose] def bPlusJoinM {α β : Type} (t : ℕ) (l r : BPlusTree α β) :
    TimeM ℕ (BPlusTree α β) :=
  match l, r with
  | .leaf [], r => pure r
  | l, .leaf [] => pure l
  | l, r =>
    match min? r with
    | none => pure l
    | some (sep, _) => bPlusJoinCoreM t sep l r

/-- Pure version of Algorithm 3 (`bPlusJoinM`). -/
@[expose] def bPlusJoin {α β : Type} (t : ℕ) (l r : BPlusTree α β) : BPlusTree α β :=
  (bPlusJoinM t l r).ret

/-! #### Page-Access Complexity of Algorithm 3 (Theorem 4, `main.tex:787-800`) -/

private theorem time_joinRightAux_le {α β : Type} (t : ℕ) (sep : α) (d : ℕ)
    (l r : BPlusTree α β) :
    (joinRightAux t sep d l r).time ≤ 2 * d + 2 := by
  induction d generalizing l with
  | zero =>
    cases l <;> cases r <;> simp [joinRightAux]
  | succ d ih =>
    cases l with
    | leaf _ => simp [joinRightAux]
    | node first rest =>
      unfold joinRightAux
      simp only [TimeM.time_bind, TimeM.time_tick]
      cases rest.reverse with
      | nil =>
        have hih := ih first
        simp only [TimeM.time_bind, TimeM.time_tick]
        cases (joinRightAux t sep d first r).ret <;> simp <;> omega
      | cons e revInit =>
        rcases e with ⟨sLast, cLast⟩
        have hih := ih cLast
        simp only [TimeM.time_bind, TimeM.time_tick]
        cases (joinRightAux t sep d cLast r).ret <;> simp <;> omega

private theorem time_joinLeftAux_le {α β : Type} (t : ℕ) (sep : α) (d : ℕ)
    (l r : BPlusTree α β) :
    (joinLeftAux t sep d l r).time ≤ 2 * d + 2 := by
  induction d generalizing r with
  | zero =>
    cases l <;> cases r <;> simp [joinLeftAux]
  | succ d ih =>
    cases r with
    | leaf _ => simp [joinLeftAux]
    | node first rest =>
      unfold joinLeftAux
      simp only [TimeM.time_bind, TimeM.time_tick]
      have hih := ih first
      cases (joinLeftAux t sep d l first).ret <;> simp <;> omega

private theorem time_bPlusJoinCoreM_le {α β : Type} (t : ℕ) (sep : α)
    (l r : BPlusTree α β) :
    (bPlusJoinCoreM t sep l r).time ≤
      2 * Int.natAbs ((l.height : ℤ) - (r.height : ℤ)) + 5 := by
  unfold bPlusJoinCoreM
  simp only [TimeM.time_bind, TimeM.time_tick]
  by_cases h : r.height ≤ l.height
  · simp only [h, ↓reduceIte, TimeM.time_bind]
    have habs : Int.natAbs ((l.height : ℤ) - (r.height : ℤ)) = l.height - r.height := by omega
    have h1 := time_joinRightAux_le t sep (l.height - r.height) l r
    rw [habs]
    cases (joinRightAux t sep (l.height - r.height) l r).ret <;> simp <;> omega
  · simp only [h, ↓reduceIte, TimeM.time_bind]
    have habs : Int.natAbs ((l.height : ℤ) - (r.height : ℤ)) = r.height - l.height := by omega
    have h1 := time_joinLeftAux_le t sep (r.height - l.height) l r
    rw [habs]
    cases (joinLeftAux t sep (r.height - l.height) l r).ret <;> simp <;> omega

/-- Exact worst-case disk-page bound for Algorithm 3 (`main.tex:787-800`): accesses at most
`2 · |height(l) - height(r)| + 5` pages (`0` pages if either tree is `leaf []`). -/
theorem time_bPlusJoinM_le {α β : Type} (t : ℕ) (l r : BPlusTree α β) :
    (bPlusJoinM t l r).time ≤ 2 * Int.natAbs ((l.height : ℤ) - (r.height : ℤ)) + 5 := by
  unfold bPlusJoinM
  cases l with
  | leaf ls =>
    cases ls with
    | nil => simp
    | cons _ _ =>
      cases r with
      | leaf rs =>
        cases rs with
        | nil => simp
        | cons _ _ =>
          dsimp only
          cases min? (BPlusTree.leaf (_ :: _)) with
          | none => simp
          | some p => exact time_bPlusJoinCoreM_le t p.1 _ _
      | node _ _ =>
        dsimp only
        cases min? (BPlusTree.node _ _) with
        | none => simp
        | some p => exact time_bPlusJoinCoreM_le t p.1 _ _
  | node _ _ =>
    cases r with
    | leaf rs =>
      cases rs with
      | nil => simp
      | cons _ _ =>
        dsimp only
        cases min? (BPlusTree.leaf (_ :: _)) with
        | none => simp
        | some p => exact time_bPlusJoinCoreM_le t p.1 _ _
    | node _ _ =>
      dsimp only
      cases min? (BPlusTree.node _ _) with
      | none => simp
      | some p => exact time_bPlusJoinCoreM_le t p.1 _ _

/-- Joining with an empty left tree accesses `0` disk pages (`main.tex:847`). -/
@[simp]
theorem time_bPlusJoinM_leaf_nil_left {α β : Type} (t : ℕ) (r : BPlusTree α β) :
    (bPlusJoinM t (.leaf []) r).time = 0 := by
  simp [bPlusJoinM]

/-- Joining with an empty right tree accesses `0` disk pages (`main.tex:847`). -/
@[simp]
theorem time_bPlusJoinM_leaf_nil_right {α β : Type} (t : ℕ) (l : BPlusTree α β) :
    (bPlusJoinM t l (.leaf [])).time = 0 := by
  cases l with
  | leaf ls => cases ls <;> simp [bPlusJoinM]
  | node _ _ => simp [bPlusJoinM]

/-- Joining with an empty left tree returns the right tree unchanged. -/
@[simp]
theorem ret_bPlusJoinM_leaf_nil_left {α β : Type} (t : ℕ) (r : BPlusTree α β) :
    (bPlusJoinM t (.leaf []) r).ret = r := by
  simp [bPlusJoinM]

/-- Joining with an empty right tree returns the left tree unchanged. -/
@[simp]
theorem ret_bPlusJoinM_leaf_nil_right {α β : Type} (t : ℕ) (l : BPlusTree α β) :
    (bPlusJoinM t l (.leaf [])).ret = l := by
  cases l with
  | leaf ls => cases ls <;> simp [bPlusJoinM]
  | node _ _ => simp [bPlusJoinM]

/-- **Theorem 4 (`main.tex:787-800`)**: Algorithm 3 (`join`) accesses
$O(|\mathrm{height}(T_{\mathrm{left}}) - \mathrm{height}(T_{\mathrm{right}})|)$ pages in the
worst case, expressed via `Cslib.CostIsBigO`. -/
theorem bPlusJoinM_costIsBigO {α β : Type} (t : ℕ) :
    CostIsBigO atTop (fun d : ℕ ↦ (d : ℝ))
      (fun p : BPlusTree α β × BPlusTree α β ↦
        Int.natAbs ((p.1.height : ℤ) - (p.2.height : ℤ)))
      (fun p : BPlusTree α β × BPlusTree α β ↦ (bPlusJoinM t p.1 p.2).time) :=
  CostIsBigO.of_le_add_mul 5 2 fun p ↦ by
    have h := time_bPlusJoinM_le t p.1 p.2
    omega

/-! #### Functional Correctness of Algorithm 3 (`bPlusJoin`) -/

private theorem joinRightAux_spec {α β : Type} [LinearOrder α] {t : ℕ} (ht : 2 ≤ t) (sep : α) :
    ∀ (d : ℕ) (l r : BPlusTree α β) (reqOcc : Bool),
      Balanced l → Balanced r →
      l.height = r.height + d →
      (∀ c ∈ l.children, Occupied t c) → (∀ c ∈ r.children, Occupied t c) →
      l.width ≤ 2 * t - 1 → r.width ≤ 2 * t - 1 →
      ((∀ es, l ≠ .leaf es) → 1 ≤ l.width) → ((∀ es, r ≠ .leaf es) → 1 ≤ r.width) →
      (reqOcc = true → Occupied t l) →
      Separated l → Separated r →
      (l.toList ++ r.toList).IsSortedAssoc →
      r.toList ≠ [] →
      (∀ p ∈ l.toList, p.1 < sep) →
      (∀ p ∈ r.toList, sep ≤ p.1) →
      let res := (joinRightAux t sep d l r).ret
      res.toList = l.toList ++ r.toList ∧
      Sep res ∧
      JoinShape t l.height reqOcc res ∧
      (1 ≤ d → l.width ≤ 2 * t - 2 → ∃ tr, res = .tree tr) := by
  intro d
  induction d with
  | zero =>
    intro l r reqOcc hbl hbr hh hol hor hwl hwr hposl hposr hoccl hsepl hsepr hsort hner hlt hle
    have hh' : l.height = r.height := by omega
    cases l with
    | leaf ls =>
      cases r with
      | leaf rs =>
        simp only [joinRightAux, TimeM.ret_bind, TimeM.ret_pure, height_leaf,
          toList_leaf] at hsort ⊢
        refine ⟨toList_mergeOrShareLeaf t ls rs,
          sep_mergeOrShareLeaf t hsort,
          joinShape_mergeOrShareLeaf ht hwl hwr (fun hreq ↦ Or.inl (hoccl hreq).le_width),
          fun h1 _ ↦ absurd h1 (by omega)⟩
      | node rf rr =>
        exfalso
        have := height_pos (tr := rf)
        rw [hbr.height_node, height_leaf] at hh'
        omega
    | node lf lr =>
      cases r with
      | leaf rs =>
        exfalso
        have := height_pos (tr := lf)
        rw [hbl.height_node, height_leaf] at hh'
        omega
      | node rf rr =>
        obtain ⟨hlf, hlr⟩ := good_of_balanced_node hbl hol
        obtain ⟨hrf, hrr⟩ := good_of_balanced_node hbr hor
        have hch : lf.height = rf.height := by
          rw [hbl.height_node, hbr.height_node] at hh'
          omega
        have hneL : ∀ e ∈ lr, e.2.toList ≠ [] := fun e he ↦
          (hlr e he).occupied.toList_ne_nil ht
        have hneRf : rf.toList ≠ [] := hrf.occupied.toList_ne_nil ht
        have hneR : ∀ e ∈ rr, e.2.toList ≠ [] := fun e he ↦
          (hrr e he).occupied.toList_ne_nil ht
        simp only [joinRightAux, TimeM.ret_bind, TimeM.ret_pure]
        refine ⟨toList_mergeOrShareNode t lf lr sep rf rr,
          sep_mergeOrShareNode t hsepl hsepr hneL hneRf hneR hlt hle, ?_,
          fun h1 _ ↦ absurd h1 (by omega)⟩
        rw [hbl.height_node]
        exact joinShape_mergeOrShareNode ht hlf hlr (hch ▸ hrf)
          (fun e he ↦ hch ▸ hrr e he) hwl hwr (fun hreq ↦ Or.inl (hoccl hreq).le_width)
  | succ d ih =>
    intro l r reqOcc hbl hbr hh hol hor hwl hwr hposl hposr hoccl hsepl hsepr hsort hner hlt hle
    cases l with
    | leaf ls =>
      exfalso
      have := height_pos (tr := r)
      rw [height_leaf] at hh
      omega
    | node first rest =>
      have hpos : 1 ≤ rest.length := hposl nofun
      cases hrev : rest.reverse with
      | nil =>
        have hnil : rest = [] := List.reverse_eq_nil_iff.mp hrev
        simp [hnil] at hpos
      | cons e revInit =>
        rcases e with ⟨sLast, cLast⟩
        let init := revInit.reverse
        have hrest_eq : rest = init ++ [(sLast, cLast)] := by
          have := congrArg List.reverse hrev
          simpa [init] using this
        obtain ⟨hf_good, hr_good⟩ := good_of_balanced_node hbl hol
        have hlast_mem : (sLast, cLast) ∈ rest := by
          rw [hrest_eq]; exact List.mem_append_right _ List.mem_cons_self
        have hinit_mem : ∀ x ∈ init, x ∈ rest := fun x hx ↦ by
          rw [hrest_eq]; exact List.mem_append_left _ hx
        have hcLast_good : Good t first.height cLast := hr_good (sLast, cLast) hlast_mem
        have hh_last : cLast.height = r.height + d := by
          rw [hbl.height_node] at hh
          rw [hcLast_good.height_eq]
          omega
        have hsort_last : (cLast.toList ++ r.toList).IsSortedAssoc := by
          have hsub : cLast.toList.Sublist (BPlusTree.node first rest).toList :=
            toList_sublist_of_mem_children (List.mem_cons_of_mem _ (List.mem_map_of_mem hlast_mem))
          exact hsort.sublist (hsub.append (List.Sublist.refl _))
        have hlt_last : ∀ p ∈ cLast.toList, p.1 < sep := fun p hp ↦
          hlt p ((toList_sublist_of_mem_children
            (List.mem_cons_of_mem _ (List.mem_map_of_mem hlast_mem))).mem hp)
        have hrec := ih cLast r true hcLast_good.balanced hbr hh_last
          (fun _ hc' ↦ hcLast_good.occupied.of_mem_children hc') hor
          hcLast_good.occupied.width_le hwr
          (fun _ ↦ by have := hcLast_good.occupied.le_width; omega) hposr
          (fun _ ↦ hcLast_good.occupied) (hsepl.of_mem_rest hlast_mem) hsepr
          hsort_last hner hlt_last hle
        dsimp only at hrec
        obtain ⟨hrec_list, hrec_sep, hrec_shape, _⟩ := hrec
        have hlen_rest : rest.length = init.length + 1 := by
          rw [hrest_eq, List.length_append]; simp
        have hlink_all : Linked first (init ++ [(sLast, cLast)]) := hrest_eq ▸ hsepl.linked
        have htoList_split : (BPlusTree.node first rest).toList =
            (BPlusTree.node first init).toList ++ cLast.toList := by
          rw [hrest_eq]
          simp [List.append_assoc]
        have hlink_replace : ∀ (c' : BPlusTree α β),
            (∀ p ∈ c'.toList, sLast ≤ p.1) →
            Linked first (init ++ [(sLast, c')]) := by
          intro c' hc'
          have haux : ∀ (p0 : BPlusTree α β) (xs : List (Branch α β)),
              Linked p0 (xs ++ [(sLast, cLast)]) → Linked p0 (xs ++ [(sLast, c')]) := by
            intro p0 xs
            induction xs generalizing p0 with
            | nil => intro hL; exact ⟨hL.1, hc', trivial⟩
            | cons x xs ihx =>
              obtain ⟨sx, cx⟩ := x
              intro hL; exact ⟨hL.1, hL.2.1, ihx cx hL.2.2⟩
          exact haux first init hlink_all
        have hlink_replace2 : ∀ (a b : BPlusTree α β) (s : α),
            (∀ p ∈ a.toList, sLast ≤ p.1) →
            (∀ p ∈ a.toList, p.1 < s) →
            (∀ p ∈ b.toList, s ≤ p.1) →
            Linked first (init ++ [(sLast, a), (s, b)]) := by
          intro a b s ha1 ha2 hb1
          have haux : ∀ (p0 : BPlusTree α β) (xs : List (Branch α β)),
              Linked p0 (xs ++ [(sLast, cLast)]) →
              Linked p0 (xs ++ [(sLast, a), (s, b)]) := by
            intro p0 xs
            induction xs generalizing p0 with
            | nil => intro hL; exact ⟨hL.1, ha1, ha2, hb1, trivial⟩
            | cons x xs ihx =>
              obtain ⟨sx, cx⟩ := x
              intro hL; exact ⟨hL.1, hL.2.1, ihx cx hL.2.2⟩
          exact haux first init hlink_all
        have hge_sLast : ∀ p ∈ cLast.toList ++ r.toList, sLast ≤ p.1 := by
          intro p hp
          rcases List.mem_append.1 hp with hp | hp
          · exact hsepl.le_of_mem hlast_mem hp
          · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (hcLast_good.occupied.toList_ne_nil ht)
            exact (hsepl.le_of_mem hlast_mem hq).trans ((hlt_last q hq).le.trans (hle p hp))
        simp only [joinRightAux, hrev, TimeM.ret_bind]
        cases hres : (joinRightAux t sep d cLast r).ret with
        | tree c =>
          rw [hres] at hrec_list hrec_sep hrec_shape
          simp only [InsertResult.toList_tree, BPlusTree.Sep,
            JoinShape] at hrec_list hrec_sep hrec_shape
          obtain ⟨hbc, hhc, _, _, _, hocc_c⟩ := hrec_shape
          have hc_good : Good t first.height c :=
            ⟨hbc, hhc.trans hcLast_good.height_eq, hocc_c trivial⟩
          have hbr_good : ∀ e ∈ init ++ [(sLast, c)], Good t first.height e.2 := by
            intro e he
            rcases List.mem_append.1 he with he | he
            · exact hr_good e (hinit_mem e he)
            · simp only [List.mem_singleton] at he
              subst he
              exact hc_good
          have hsep_new : Separated (.node first (init ++ [(sLast, c)])) := by
            refine separated_node_of_linked
              (hlink_replace c fun p hp ↦ hge_sLast p (hrec_list ▸ hp))
              hsepl.first ?_ ?_
            · intro e he
              rcases List.mem_append.1 he with he | he
              · exact hsepl.of_mem_rest (hinit_mem e he)
              · simp only [List.mem_singleton] at he
                subst he
                exact hrec_sep
            · intro e he
              exact (hbr_good e he).occupied.toList_ne_nil ht
          have hb_new : Balanced (.node first (init ++ [(sLast, c)])) :=
            .node hf_good.balanced (fun e he ↦ (hbr_good e he).balanced)
              (fun e he ↦ (hbr_good e he).height_eq)
          have hlen_new : (init ++ [(sLast, c)]).length = rest.length := by
            rw [List.length_append]; simp [hlen_rest]
          simp only [TimeM.ret_pure, InsertResult.toList_tree, BPlusTree.Sep, JoinShape]
          refine ⟨?_, hsep_new, ?_, fun _ _ ↦ ⟨_, rfl⟩⟩
          · dsimp only [init] at htoList_split
            rw [htoList_split, List.append_assoc, ← hrec_list]
            simp [List.append_assoc]
          · refine ⟨hb_new, by rw [hb_new.height_node, hbl.height_node], ?_,
              by rw [width_node, hlen_new]; exact hwl,
              fun _ ↦ by rw [width_node, hlen_new]; exact hpos,
              fun hreq ↦ .node (by rw [hlen_new]; exact (hoccl hreq).le_width)
                (by rw [hlen_new]; exact hwl) hf_good.occupied
                fun e he ↦ (hbr_good e he).occupied⟩
            simp only [children_node, List.mem_cons, List.mem_map]
            rintro x (rfl | ⟨e, he, rfl⟩)
            · exact hf_good.occupied
            · exact (hbr_good e he).occupied
        | split a s b =>
          rw [hres] at hrec_list hrec_sep hrec_shape
          simp only [InsertResult.toList_split, BPlusTree.Sep,
            JoinShape] at hrec_list hrec_sep hrec_shape
          obtain ⟨hsa, hsb, halt, hble⟩ := hrec_sep
          obtain ⟨ha_good0, hb_good0⟩ := hrec_shape
          have ha_good : Good t first.height a :=
            ⟨ha_good0.balanced, ha_good0.height_eq.trans hcLast_good.height_eq, ha_good0.occupied⟩
          have hb_good : Good t first.height b :=
            ⟨hb_good0.balanced, hb_good0.height_eq.trans hcLast_good.height_eq, hb_good0.occupied⟩
          let rest' : List (Branch α β) := init ++ [(sLast, a), (s, b)]
          have hrest'_len : rest'.length = rest.length + 1 := by
            simp [rest', hlen_rest, Nat.add_assoc]
          have hbr_good : ∀ e ∈ rest', Good t first.height e.2 := by
            intro e he
            rcases List.mem_append.1 he with he | he
            · exact hr_good e (hinit_mem e he)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl
              · exact ha_good
              · exact hb_good
          have hne_rest' : ∀ e ∈ rest', e.2.toList ≠ [] := fun e he ↦
            (hbr_good e he).occupied.toList_ne_nil ht
          have hsep_rest' : Separated (.node first rest') := by
            refine separated_node_of_linked
              (hlink_replace2 a b s
                (fun p hp ↦ hge_sLast p (hrec_list ▸ List.mem_append_left _ hp)) halt hble)
              hsepl.first ?_ hne_rest'
            intro e he
            rcases List.mem_append.1 he with he | he
            · exact hsepl.of_mem_rest (hinit_mem e he)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl
              · exact hsa
              · exact hsb
          simp only [TimeM.ret_pure]
          refine ⟨?_, sep_ofNode hsep_rest' hne_rest', ?_, ?_⟩
          · dsimp only [init] at htoList_split
            rw [InsertResult.toList_ofNode, htoList_split, List.append_assoc, ← hrec_list]
            simp [List.append_assoc]
          · change JoinShape t (BPlusTree.node first rest).height reqOcc
              (InsertResult.ofNode t first rest')
            by_cases hle' : rest'.length ≤ 2 * t - 1
            · simp only [InsertResult.ofNode, hle', ↓reduceIte, JoinShape, width_node]
              have hb_new : Balanced (.node first rest') :=
                .node hf_good.balanced (fun e he ↦ (hbr_good e he).balanced)
                  (fun e he ↦ (hbr_good e he).height_eq)
              refine ⟨hb_new, by rw [hb_new.height_node, hbl.height_node], ?_, trivial,
                fun _ ↦ by omega, fun hreq ↦ .node
                  (by have hlw := (hoccl hreq).le_width; rw [width_node] at hlw; omega)
                  hle' hf_good.occupied fun e he ↦ (hbr_good e he).occupied⟩
              simp only [children_node, List.mem_cons, List.mem_map]
              rintro x (rfl | ⟨e, he, rfl⟩)
              · exact hf_good.occupied
              · exact (hbr_good e he).occupied
            · obtain ⟨l', s', r', heq', hl', hr'⟩ :=
                InsertResult.exists_good_split_ofNode hf_good hbr_good (by omega)
                  (by rw [width_node] at hwl; omega)
              rw [heq', hbl.height_node]
              exact ⟨hl', hr'⟩
          · intro _ hw2
            change ∃ tr, InsertResult.ofNode t first rest' = .tree tr
            rw [width_node] at hw2
            have hle' : rest'.length ≤ 2 * t - 1 := by omega
            exact ⟨.node first rest', by simp [InsertResult.ofNode, hle']⟩

private theorem joinLeftAux_spec {α β : Type} [LinearOrder α] {t : ℕ} (ht : 2 ≤ t) (sep : α) :
    ∀ (d : ℕ) (l r : BPlusTree α β) (reqOcc : Bool),
      Balanced l → Balanced r →
      r.height = l.height + d →
      (∀ c ∈ l.children, Occupied t c) → (∀ c ∈ r.children, Occupied t c) →
      l.width ≤ 2 * t - 1 → r.width ≤ 2 * t - 1 →
      ((∀ es, l ≠ .leaf es) → 1 ≤ l.width) → ((∀ es, r ≠ .leaf es) → 1 ≤ r.width) →
      (reqOcc = true → Occupied t r) →
      Separated l → Separated r →
      (l.toList ++ r.toList).IsSortedAssoc →
      l.toList ≠ [] →
      (∀ p ∈ l.toList, p.1 < sep) →
      (∀ p ∈ r.toList, sep ≤ p.1) →
      let res := (joinLeftAux t sep d l r).ret
      res.toList = l.toList ++ r.toList ∧
      Sep res ∧
      JoinShape t r.height reqOcc res ∧
      (1 ≤ d → r.width ≤ 2 * t - 2 → ∃ tr, res = .tree tr) := by
  intro d
  induction d with
  | zero =>
    intro l r reqOcc hbl hbr hh hol hor hwl hwr hposl hposr hoccr hsepl hsepr hsort hnel hlt hle
    have hh' : r.height = l.height := by omega
    cases l with
    | leaf ls =>
      cases r with
      | leaf rs =>
        simp only [joinLeftAux, TimeM.ret_bind, TimeM.ret_pure, height_leaf, toList_leaf] at hsort ⊢
        refine ⟨toList_mergeOrShareLeaf t ls rs,
          sep_mergeOrShareLeaf t hsort,
          joinShape_mergeOrShareLeaf ht hwl hwr (fun hreq ↦ Or.inr (hoccr hreq).le_width),
          fun h1 _ ↦ absurd h1 (by omega)⟩
      | node rf rr =>
        exfalso
        have := height_pos (tr := rf)
        rw [hbr.height_node, height_leaf] at hh'
        omega
    | node lf lr =>
      cases r with
      | leaf rs =>
        exfalso
        have := height_pos (tr := lf)
        rw [hbl.height_node, height_leaf] at hh'
        omega
      | node rf rr =>
        obtain ⟨hlf, hlr⟩ := good_of_balanced_node hbl hol
        obtain ⟨hrf, hrr⟩ := good_of_balanced_node hbr hor
        have hch : lf.height = rf.height := by
          rw [hbl.height_node, hbr.height_node] at hh'
          omega
        have hneL : ∀ e ∈ lr, e.2.toList ≠ [] := fun e he ↦
          (hlr e he).occupied.toList_ne_nil ht
        have hneRf : rf.toList ≠ [] := hrf.occupied.toList_ne_nil ht
        have hneR : ∀ e ∈ rr, e.2.toList ≠ [] := fun e he ↦
          (hrr e he).occupied.toList_ne_nil ht
        simp only [joinLeftAux, TimeM.ret_bind, TimeM.ret_pure]
        refine ⟨toList_mergeOrShareNode t lf lr sep rf rr,
          sep_mergeOrShareNode t hsepl hsepr hneL hneRf hneR hlt hle, ?_,
          fun h1 _ ↦ absurd h1 (by omega)⟩
        rw [hbr.height_node]
        exact joinShape_mergeOrShareNode ht (hch.symm ▸ hlf)
          (fun e he ↦ hch.symm ▸ hlr e he) hrf hrr hwl hwr
          (fun hreq ↦ Or.inr (hoccr hreq).le_width)
  | succ d ih =>
    intro l r reqOcc hbl hbr hh hol hor hwl hwr hposl hposr hoccr hsepl hsepr hsort hnel hlt hle
    cases r with
    | leaf rs =>
      exfalso
      have := height_pos (tr := l)
      rw [height_leaf] at hh
      omega
    | node first rest =>
      have hpos : 1 ≤ rest.length := hposr nofun
      obtain ⟨hf_good, hr_good⟩ := good_of_balanced_node hbr hor
      have hh_first : first.height = l.height + d := by
        rw [hbr.height_node] at hh
        omega
      have hsort_first : (l.toList ++ first.toList).IsSortedAssoc := by
        have hsub : first.toList.Sublist (BPlusTree.node first rest).toList :=
          toList_sublist_of_mem_children List.mem_cons_self
        exact hsort.sublist ((List.Sublist.refl _).append hsub)
      have hle_first : ∀ p ∈ first.toList, sep ≤ p.1 := fun p hp ↦
        hle p ((toList_sublist_of_mem_children List.mem_cons_self).mem hp)
      have hrec := ih l first true hbl hf_good.balanced hh_first hol
        (fun _ hc' ↦ hf_good.occupied.of_mem_children hc')
        hwl hf_good.occupied.width_le hposl
        (fun _ ↦ by have := hf_good.occupied.le_width; omega)
        (fun _ ↦ hf_good.occupied) hsepl hsepr.first hsort_first hnel hlt hle_first
      dsimp only at hrec
      obtain ⟨hrec_list, hrec_sep, hrec_shape, _⟩ := hrec
      have hlt_rest : ∀ s c rest', rest = (s, c) :: rest' →
          ∀ p ∈ (joinLeftAux t sep d l first).ret.toList, p.1 < s := by
        intro s c rest' hreq p hp
        rw [hrec_list] at hp
        rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (hf_good.occupied.toList_ne_nil ht)
          exact (hlt p hp).trans_le ((hle_first q hq).trans
            (hsepr.lt_of_mem_first (hreq ▸ List.mem_cons_self) hq).le)
        · exact hsepr.lt_of_mem_first (hreq ▸ List.mem_cons_self) hp
      have hlinked := linked_withRest_of_sep hrec_sep hsepr.linked
        (fun e he ↦ hsepr.of_mem_rest he) hlt_rest
      simp only [joinLeftAux, TimeM.ret_bind]
      cases hres : (joinLeftAux t sep d l first).ret with
      | tree c =>
        rw [hres] at hrec_list hrec_sep hrec_shape hlinked
        simp only [InsertResult.toList_tree, InsertResult.withRest, BPlusTree.Sep,
          JoinShape] at hrec_list hrec_sep hrec_shape hlinked
        obtain ⟨hbc, hhc, _, _, _, hocc_c⟩ := hrec_shape
        have hc_good : Good t first.height c := ⟨hbc, hhc, hocc_c trivial⟩
        have hsep_new : Separated (.node c rest) :=
          separated_node_of_linked hlinked.1 hlinked.2.1 hlinked.2.2
            fun e he ↦ (hr_good e he).occupied.toList_ne_nil ht
        have hb_new : Balanced (.node c rest) :=
          .node hc_good.balanced (fun e he ↦ (hr_good e he).balanced)
            (fun e he ↦ (hr_good e he).height_eq.trans hc_good.height_eq.symm)
        simp only [TimeM.ret_pure, InsertResult.toList_tree, BPlusTree.Sep, JoinShape]
        refine ⟨?_, hsep_new, ?_, fun _ _ ↦ ⟨_, rfl⟩⟩
        · simp [hrec_list, List.append_assoc]
        · refine ⟨hb_new, by rw [hb_new.height_node, hbr.height_node, hc_good.height_eq], ?_,
            hwr, fun _ ↦ hpos,
            fun hreq ↦ .node (hoccr hreq).le_width hwr hc_good.occupied
              fun e he ↦ (hr_good e he).occupied⟩
          simp only [children_node, List.mem_cons, List.mem_map]
          rintro x (rfl | ⟨e, he, rfl⟩)
          · exact hc_good.occupied
          · exact (hr_good e he).occupied
      | split a s b =>
        rw [hres] at hrec_list hrec_sep hrec_shape hlinked
        simp only [InsertResult.toList_split, InsertResult.withRest, BPlusTree.Sep,
          JoinShape] at hrec_list hrec_sep hrec_shape hlinked
        obtain ⟨ha_good, hb_good⟩ := hrec_shape
        have hbr_good : ∀ e ∈ (s, b) :: rest, Good t first.height e.2 :=
          List.forall_mem_cons.2 ⟨hb_good, hr_good⟩
        have hne_rest' : ∀ e ∈ (s, b) :: rest, e.2.toList ≠ [] := fun e he ↦
          (hbr_good e he).occupied.toList_ne_nil ht
        have hsep_rest' : Separated (.node a ((s, b) :: rest)) :=
          separated_node_of_linked hlinked.1 hlinked.2.1 hlinked.2.2 hne_rest'
        simp only [TimeM.ret_pure]
        refine ⟨?_, sep_ofNode hsep_rest' hne_rest', ?_, ?_⟩
        · rw [InsertResult.toList_ofNode, toList_node, List.flatMap_cons, ← List.append_assoc,
            hrec_list, toList_node, List.append_assoc]
        · by_cases hle' : ((s, b) :: rest).length ≤ 2 * t - 1
          · simp only [InsertResult.ofNode, hle', ↓reduceIte, JoinShape, width_node]
            have hb_new : Balanced (.node a ((s, b) :: rest)) :=
              .node ha_good.balanced (fun e he ↦ (hbr_good e he).balanced)
                (fun e he ↦ (hbr_good e he).height_eq.trans ha_good.height_eq.symm)
            refine ⟨hb_new, by rw [hb_new.height_node, hbr.height_node, ha_good.height_eq], ?_,
              trivial, fun _ ↦ by simp,
              fun hreq ↦ .node
                (by have hlw := (hoccr hreq).le_width; rw [width_node] at hlw; simp; omega)
                hle' ha_good.occupied fun e he ↦ (hbr_good e he).occupied⟩
            intro x hx
            rw [children_node, List.mem_cons, List.mem_map] at hx
            rcases hx with rfl | ⟨e, he, rfl⟩
            · exact ha_good.occupied
            · exact (hbr_good e he).occupied
          · obtain ⟨l', s', r', heq', hl', hr'⟩ :=
              InsertResult.exists_good_split_ofNode ha_good hbr_good (by omega)
                (by rw [width_node] at hwr; simp; omega)
            rw [heq', hbr.height_node]
            exact ⟨hl', hr'⟩
        · intro _ hw2
          rw [width_node] at hw2
          have hle' : ((s, b) :: rest).length ≤ 2 * t - 1 := by simp; omega
          exact ⟨.node a ((s, b) :: rest),
            by unfold InsertResult.ofNode; simp only [hle', ↓reduceIte]⟩

private theorem isWF_of_joinShape {α β : Type} [LinearOrder α] {t h : ℕ} (ht : 2 ≤ t)
    {res : InsertResult α β} (hsep : Sep res) (hshape : JoinShape t h false res)
    (hsort : res.toList.IsSortedAssoc) :
    let tr := res.toTree
    IsWF t tr ∧ tr.toList = res.toList ∧ h ≤ tr.height ∧ tr.height ≤ h + 1 ∧
    ((∃ c, res = .tree c) → tr.height = h) := by
  cases res with
  | tree c =>
    obtain ⟨hbc, hhc, hoc, hwc, hposc, _⟩ := hshape
    exact ⟨⟨ht, hwc, hposc, hoc, hbc, hsep, hsort⟩, rfl,
      by dsimp only [InsertResult.toTree]; omega,
      by dsimp only [InsertResult.toTree]; omega, fun _ ↦ hhc⟩
  | split a s b =>
    obtain ⟨ha, hb⟩ := hshape
    obtain ⟨hsa, hsb, halt, hble⟩ := hsep
    have hbal : Balanced (.node a [(s, b)]) :=
      .node ha.balanced (by simpa using hb.balanced)
        (by simpa using hb.height_eq.trans ha.height_eq.symm)
    have hsep_n : Separated (.node a [(s, b)]) :=
      .node hsa (by simpa using hsb) (by simpa using hble) (List.pairwise_singleton _ _)
        (by simpa using halt)
    have hocc_n : ∀ c ∈ (BPlusTree.node a [(s, b)]).children, Occupied t c := by
      simp only [children_node, List.map_cons, Branch.child_mk, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro c (rfl | rfl)
      exacts [ha.occupied, hb.occupied]
    have hht : (BPlusTree.node a [(s, b)]).height = h + 1 := by
      rw [hbal.height_node, ha.height_eq]
    refine ⟨⟨ht, by dsimp only [InsertResult.toTree]; rw [width_node]; simp; omega,
        fun _ ↦ by dsimp only [InsertResult.toTree]; rw [width_node]; simp,
        hocc_n, hbal, hsep_n, by simpa [InsertResult.toTree] using hsort⟩,
      by simp [InsertResult.toTree],
      by dsimp only [InsertResult.toTree]; omega,
      by dsimp only [InsertResult.toTree]; omega, ?_⟩
    rintro ⟨_, heq⟩
    cases heq

private theorem bPlusJoinCoreM_correct {α β : Type} [LinearOrder α] {t : ℕ}
    {l r : BPlusTree α β} (hl : IsWF t l) (hr : IsWF t r)
    (hnel : l.toList ≠ []) (hner : r.toList ≠ [])
    {sep : α} (hlt : ∀ p ∈ l.toList, p.1 < sep) (hle : ∀ p ∈ r.toList, sep ≤ p.1)
    (hord : ∀ p ∈ l.toList, ∀ q ∈ r.toList, p.1 < q.1) :
    let tr := (bPlusJoinCoreM t sep l r).ret
    IsWF t tr ∧ tr.toList = l.toList ++ r.toList ∧
    max l.height r.height ≤ tr.height ∧ tr.height ≤ max l.height r.height + 1 ∧
    (r.height < l.height → l.width ≤ 2 * t - 2 → tr.height = l.height) ∧
    (l.height < r.height → r.width ≤ 2 * t - 2 → tr.height = r.height) := by
  have hsort : (l.toList ++ r.toList).IsSortedAssoc :=
    List.isSortedAssoc_append_iff.2 ⟨hl.sorted, hr.sorted, hord⟩
  dsimp only
  by_cases hht : r.height ≤ l.height
  · have hret : (bPlusJoinCoreM t sep l r).ret =
        (joinRightAux t sep (l.height - r.height) l r).ret.toTree := by
      unfold bPlusJoinCoreM
      simp only [TimeM.ret_bind, hht, ↓reduceIte]
      cases (joinRightAux t sep (l.height - r.height) l r).ret <;> rfl
    have hspec := joinRightAux_spec hl.two_le sep (l.height - r.height) l r false
      hl.balanced hr.balanced (by omega) hl.occupied_of_mem_children hr.occupied_of_mem_children
      hl.width_le hr.width_le hl.width_pos hr.width_pos (by simp) hl.separated hr.separated
      hsort hner hlt hle
    obtain ⟨hlist, hsep, hshape, hnosplit⟩ := hspec
    have hwf := isWF_of_joinShape hl.two_le hsep hshape (hlist.symm ▸ hsort)
    rw [hret]
    refine ⟨hwf.1, hwf.2.1.trans hlist, by omega, by omega,
      fun hlt' hw2 ↦ hwf.2.2.2.2 (hnosplit (by omega) hw2), fun hlt' _ ↦ by omega⟩
  · have hret : (bPlusJoinCoreM t sep l r).ret =
        (joinLeftAux t sep (r.height - l.height) l r).ret.toTree := by
      unfold bPlusJoinCoreM
      simp only [TimeM.ret_bind, hht, ↓reduceIte]
      cases (joinLeftAux t sep (r.height - l.height) l r).ret <;> rfl
    have hspec := joinLeftAux_spec hl.two_le sep (r.height - l.height) l r false
      hl.balanced hr.balanced (by omega) hl.occupied_of_mem_children hr.occupied_of_mem_children
      hl.width_le hr.width_le hl.width_pos hr.width_pos (by simp) hl.separated hr.separated
      hsort hnel hlt hle
    obtain ⟨hlist, hsep, hshape, hnosplit⟩ := hspec
    have hwf := isWF_of_joinShape hl.two_le hsep hshape (hlist.symm ▸ hsort)
    rw [hret]
    refine ⟨hwf.1, hwf.2.1.trans hlist, by omega, by omega,
      fun hlt' _ ↦ by omega, fun hlt' hw2 ↦ hwf.2.2.2.2 (hnosplit (by omega) hw2)⟩

private theorem exists_min?_of_isWF_ne_nil {α β : Type} [LinearOrder α] {t : ℕ}
    {tr : BPlusTree α β} (h : IsWF t tr) (hne : tr.toList ≠ []) :
    ∃ p : α × β, min? tr = some p ∧ p ∈ tr.toList ∧ ∀ q ∈ tr.toList, p.1 ≤ q.1 := by
  cases htl : tr.toList with
  | nil => exact absurd htl hne
  | cons hd tl =>
    refine ⟨hd, ?_, List.mem_cons_self, fun q hq ↦ ?_⟩
    · rw [BPlusTree.min?_eq h, htl]; rfl
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact le_rfl
      · exact ((List.isSortedAssoc_cons_iff.1 (htl ▸ h.sorted)).1 q hq).le

private theorem toList_ne_nil_of_isWF_node {α β : Type} [LinearOrder α] {t : ℕ}
    {first : BPlusTree α β} {rest : List (Branch α β)} (h : IsWF t (.node first rest)) :
    (BPlusTree.node first rest).toList ≠ [] := by
  have hf := (h.occupied_of_mem_children first List.mem_cons_self).toList_ne_nil h.two_le
  rw [toList_node]
  exact List.append_ne_nil_of_left_ne_nil hf _

/-- **Full functional correctness of Algorithm 3 (`alg:join`, `main.tex:758-785`)**:
joining two well-formed B+-trees `l` and `r` whose keys in `l` are strictly less than all
keys in `r` produces a well-formed B+-tree `tr` with `tr.toList = l.toList ++ r.toList`,
height in `[max l.height r.height, max l.height r.height + 1]`, and no height increase when
the strictly taller tree has root width `≤ 2 * t - 2`. -/
theorem bPlusJoinM_correct {α β : Type} [LinearOrder α] {t : ℕ} {l r : BPlusTree α β}
    (hl : IsWF t l) (hr : IsWF t r) (hord : ∀ p ∈ l.toList, ∀ q ∈ r.toList, p.1 < q.1) :
    let tr := (bPlusJoinM t l r).ret
    IsWF t tr ∧ tr.toList = l.toList ++ r.toList ∧
    max l.height r.height ≤ tr.height ∧ tr.height ≤ max l.height r.height + 1 ∧
    (r.height < l.height → l.width ≤ 2 * t - 2 → tr.height = l.height) ∧
    (l.height < r.height → r.width ≤ 2 * t - 2 → tr.height = r.height) := by
  dsimp only
  cases l with
  | leaf ls =>
    cases ls with
    | nil =>
      have := height_pos (tr := r)
      simp only [bPlusJoinM, TimeM.ret_pure, toList_leaf, List.nil_append, height_leaf]
      refine ⟨hr, trivial, by omega, by omega, fun h _ ↦ by omega, fun _ _ ↦ trivial⟩
    | cons pL psL =>
      cases r with
      | leaf rs =>
        cases rs with
        | nil =>
          simp only [bPlusJoinM, TimeM.ret_pure, toList_leaf, List.append_nil, height_leaf]
          exact ⟨hl, trivial, by omega, by omega, fun h _ ↦ by omega, fun h _ ↦ by omega⟩
        | cons pR psR =>
          obtain ⟨p, hp_min, hp_mem, hp_le⟩ :=
            exists_min?_of_isWF_ne_nil hr (by simp)
          unfold bPlusJoinM
          dsimp only
          rw [hp_min]
          exact bPlusJoinCoreM_correct hl hr (by simp) (by simp)
            (fun q hq ↦ hord q hq p hp_mem) hp_le hord
      | node rf rr =>
        have hner := toList_ne_nil_of_isWF_node hr
        obtain ⟨p, hp_min, hp_mem, hp_le⟩ := exists_min?_of_isWF_ne_nil hr hner
        unfold bPlusJoinM
        dsimp only
        rw [hp_min]
        exact bPlusJoinCoreM_correct hl hr (by simp) hner
          (fun q hq ↦ hord q hq p hp_mem) hp_le hord
  | node lf lr =>
    have hnel := toList_ne_nil_of_isWF_node hl
    cases r with
    | leaf rs =>
      cases rs with
      | nil =>
        have h1 := height_pos (tr := lf)
        have h2 : 2 ≤ (BPlusTree.node lf lr).height := by rw [hl.balanced.height_node]; omega
        simp only [bPlusJoinM, TimeM.ret_pure, toList_leaf, List.append_nil, height_leaf]
        exact ⟨hl, trivial, by omega, by omega, fun _ _ ↦ trivial, fun h _ ↦ by omega⟩
      | cons pR psR =>
        obtain ⟨p, hp_min, hp_mem, hp_le⟩ :=
          exists_min?_of_isWF_ne_nil hr (by simp)
        unfold bPlusJoinM
        dsimp only
        rw [hp_min]
        exact bPlusJoinCoreM_correct hl hr hnel (by simp)
          (fun q hq ↦ hord q hq p hp_mem) hp_le hord
    | node rf rr =>
      have hner := toList_ne_nil_of_isWF_node hr
      obtain ⟨p, hp_min, hp_mem, hp_le⟩ := exists_min?_of_isWF_ne_nil hr hner
      unfold bPlusJoinM
      dsimp only
      rw [hp_min]
      exact bPlusJoinCoreM_correct hl hr hnel hner
        (fun q hq ↦ hord q hq p hp_mem) hp_le hord

/-- Height/balance summary for `joinRightAux` on well-formed inputs (used by `MetaBPlusTree`). -/
theorem joinRightAux_height_of_isWF {α β : Type} [LinearOrder α] {t : ℕ}
    {l r : BPlusTree α β} (hl : IsWF t l) (hr : IsWF t r)
    (hord : ∀ p ∈ l.toList, ∀ q ∈ r.toList, p.1 < q.1)
    (hht : r.height ≤ l.height) (sep : α) (hlt : ∀ p ∈ l.toList, p.1 < sep)
    (hle : ∀ p ∈ r.toList, sep ≤ p.1) (hner : r.toList ≠ []) :
    match (joinRightAux t sep (l.height - r.height) l r).ret with
    | .tree tr => tr.height = l.height
    | .split a _ b => a.height = l.height ∧ b.height = l.height ∧ Balanced a ∧ Balanced b := by
  have hsort : (l.toList ++ r.toList).IsSortedAssoc :=
    List.isSortedAssoc_append_iff.2 ⟨hl.sorted, hr.sorted, hord⟩
  have hspec := joinRightAux_spec hl.two_le sep (l.height - r.height) l r false
    hl.balanced hr.balanced (by omega) hl.occupied_of_mem_children hr.occupied_of_mem_children
    hl.width_le hr.width_le hl.width_pos hr.width_pos (by simp) hl.separated hr.separated
    hsort hner hlt hle
  obtain ⟨_, _, hshape, _⟩ := hspec
  cases hres : (joinRightAux t sep (l.height - r.height) l r).ret with
  | tree tr =>
    rw [hres] at hshape
    exact hshape.2.1
  | split a s b =>
    rw [hres] at hshape
    exact ⟨hshape.1.height_eq, hshape.2.height_eq, hshape.1.balanced, hshape.2.balanced⟩

/-- Height/balance summary for `joinLeftAux` on well-formed inputs (used by `MetaBPlusTree`). -/
theorem joinLeftAux_height_of_isWF {α β : Type} [LinearOrder α] {t : ℕ}
    {l r : BPlusTree α β} (hl : IsWF t l) (hr : IsWF t r)
    (hord : ∀ p ∈ l.toList, ∀ q ∈ r.toList, p.1 < q.1)
    (hht : l.height ≤ r.height) (sep : α) (hlt : ∀ p ∈ l.toList, p.1 < sep)
    (hle : ∀ p ∈ r.toList, sep ≤ p.1) (hnel : l.toList ≠ []) :
    match (joinLeftAux t sep (r.height - l.height) l r).ret with
    | .tree tr => tr.height = r.height
    | .split a _ b => a.height = r.height ∧ b.height = r.height ∧ Balanced a ∧ Balanced b := by
  have hsort : (l.toList ++ r.toList).IsSortedAssoc :=
    List.isSortedAssoc_append_iff.2 ⟨hl.sorted, hr.sorted, hord⟩
  have hspec := joinLeftAux_spec hl.two_le sep (r.height - l.height) l r false
    hl.balanced hr.balanced (by omega) hl.occupied_of_mem_children hr.occupied_of_mem_children
    hl.width_le hr.width_le hl.width_pos hr.width_pos (by simp) hl.separated hr.separated
    hsort hnel hlt hle
  obtain ⟨_, _, hshape, _⟩ := hspec
  cases hres : (joinLeftAux t sep (r.height - l.height) l r).ret with
  | tree tr =>
    rw [hres] at hshape
    exact hshape.2.1
  | split a s b =>
    rw [hres] at hshape
    exact ⟨hshape.1.height_eq, hshape.2.height_eq, hshape.1.balanced, hshape.2.balanced⟩

/-- Equation lemma for `mergeOrShareNode` (public API for downstream modules). -/
theorem mergeOrShareNode_eq {α β : Type} (t : ℕ)
    (lf : BPlusTree α β) (lr : List (Branch α β)) (sep : α)
    (rf : BPlusTree α β) (rr : List (Branch α β)) :
    mergeOrShareNode t lf lr sep rf rr =
      let all := lr ++ (sep, rf) :: rr
      if all.length ≤ 2 * t - 1 then .tree (.node lf all)
      else
        let mid := all.length / 2
        match all.drop mid with
        | [] => .tree (.node lf all)
        | (s, c) :: right => .split (.node lf (all.take mid)) s (.node c right) := rfl

/-- Equation lemma for `joinRightAux` at depth `0` on two leaves. -/
theorem joinRightAux_zero_leaf {α β : Type} (t : ℕ) (sep : α) (ls rs : List (α × β)) :
    joinRightAux t sep 0 (.leaf ls) (.leaf rs) =
      (TimeM.tick 2 >>= fun _ ↦ pure (mergeOrShareLeaf t ls rs)) := rfl

/-- Equation lemma for `joinRightAux` at depth `0` on two interior nodes. -/
theorem joinRightAux_zero_node {α β : Type} (t : ℕ) (sep : α)
    (lf : BPlusTree α β) (lr : List (Branch α β))
    (rf : BPlusTree α β) (rr : List (Branch α β)) :
    joinRightAux t sep 0 (.node lf lr) (.node rf rr) =
      (TimeM.tick 2 >>= fun _ ↦ pure (mergeOrShareNode t lf lr sep rf rr)) := rfl

/-- Equation lemma for `joinRightAux` at successor depth on an interior left node. -/
theorem joinRightAux_succ_node {α β : Type} (t : ℕ) (sep : α) (d : ℕ)
    (first : BPlusTree α β) (rest : List (Branch α β)) (r : BPlusTree α β) :
    joinRightAux t sep (d + 1) (.node first rest) r = (do
      TimeM.tick 1
      match rest.reverse with
      | [] =>
        let res ← joinRightAux t sep d first r
        TimeM.tick 1
        match res with
        | .tree c => pure (.tree (.node c []))
        | .split a s b => pure (InsertResult.ofNode t a [(s, b)])
      | (sLast, cLast) :: revInit =>
        let init := revInit.reverse
        let res ← joinRightAux t sep d cLast r
        TimeM.tick 1
        match res with
        | .tree c => pure (.tree (.node first (init ++ [(sLast, c)])))
        | .split a s b => pure (InsertResult.ofNode t first (init ++ [(sLast, a), (s, b)]))) :=
  rfl

/-- Equation lemma for `joinLeftAux` at depth `0` on two leaves. -/
theorem joinLeftAux_zero_leaf {α β : Type} (t : ℕ) (sep : α) (ls rs : List (α × β)) :
    joinLeftAux t sep 0 (.leaf ls) (.leaf rs) =
      (TimeM.tick 2 >>= fun _ ↦ pure (mergeOrShareLeaf t ls rs)) := rfl

/-- Equation lemma for `joinLeftAux` at depth `0` on two interior nodes. -/
theorem joinLeftAux_zero_node {α β : Type} (t : ℕ) (sep : α)
    (lf : BPlusTree α β) (lr : List (Branch α β))
    (rf : BPlusTree α β) (rr : List (Branch α β)) :
    joinLeftAux t sep 0 (.node lf lr) (.node rf rr) =
      (TimeM.tick 2 >>= fun _ ↦ pure (mergeOrShareNode t lf lr sep rf rr)) := rfl

/-- Equation lemma for `joinLeftAux` at successor depth on an interior right node. -/
theorem joinLeftAux_succ_node {α β : Type} (t : ℕ) (sep : α) (d : ℕ)
    (l first : BPlusTree α β) (rest : List (Branch α β)) :
    joinLeftAux t sep (d + 1) l (.node first rest) = (do
      TimeM.tick 1
      let res ← joinLeftAux t sep d l first
      TimeM.tick 1
      match res with
      | .tree c => pure (.tree (.node c rest))
      | .split a s b => pure (InsertResult.ofNode t a ((s, b) :: rest))) := rfl

/-- Equation lemma for `bPlusJoinCoreM`. -/
theorem bPlusJoinCoreM_eq {α β : Type} (t : ℕ) (sep : α) (l r : BPlusTree α β) :
    bPlusJoinCoreM t sep l r = (do
      TimeM.tick 2
      if r.height ≤ l.height then
        let res ← joinRightAux t sep (l.height - r.height) l r
        match res with
        | .tree tr => pure tr
        | .split a s b => TimeM.tick 1 >>= fun _ ↦ pure (BPlusTree.node a [(s, b)])
      else
        let res ← joinLeftAux t sep (r.height - l.height) l r
        match res with
        | .tree tr => pure tr
        | .split a s b => TimeM.tick 1 >>= fun _ ↦ pure (BPlusTree.node a [(s, b)])) := rfl

/-- For non-empty `l` and `r` with known `min? r = some p`, `bPlusJoinM` reduces to
`bPlusJoinCoreM t p.1 l r`. -/
theorem bPlusJoinM_eq_core {α β : Type} {t : ℕ} {l r : BPlusTree α β}
    (hl : l ≠ .leaf []) (hr : r ≠ .leaf []) {p : α × β} (hmin : min? r = some p) :
    bPlusJoinM t l r = bPlusJoinCoreM t p.1 l r := by
  cases l with
  | leaf ls =>
    cases ls with
    | nil => exact absurd rfl hl
    | cons _ _ =>
      cases r with
      | leaf rs =>
        cases rs with
        | nil => exact absurd rfl hr
        | cons _ _ => simp [bPlusJoinM, hmin]
      | node _ _ => simp [bPlusJoinM, hmin]
  | node _ _ =>
    cases r with
    | leaf rs =>
      cases rs with
      | nil => exact absurd rfl hr
      | cons _ _ => simp [bPlusJoinM, hmin]
    | node _ _ => simp [bPlusJoinM, hmin]

end Papers.arxiv_2306_13937
