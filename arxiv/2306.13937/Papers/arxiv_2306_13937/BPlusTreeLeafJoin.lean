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
public import Papers.arxiv_2306_13937.BPlusTreeJoin

import Mathlib.Tactic.Linarith

/-!
# Leaf-Chain Lemmas for B+-Tree Join (Appendix A)

Helper lemmas characterizing `tr.leaves` (the ordered list of leaf entry arrays) across
`InsertResult.ofNode`, `mergeOrShareNode`, `joinRightAux`, `joinLeftAux`, and `bPlusJoinM`
from Appendix A.1 (`main.tex:735-785`), shared by `BPlusTreeSplit` and `BPlusTreeMeta`.
-/

public section

namespace Papers.arxiv_2306_13937

open Cslib Cslib.Algorithms.Lean Cslib.DataStructure Cslib.DataStructure.BPlusTree

/-- Every B+-tree has at least one leaf in `tr.leaves`. -/
theorem leaves_ne_nil {α β : Type} (tr : BPlusTree α β) : tr.leaves ≠ [] := by
  induction tr with
  | leaf entries => simp
  | node first rest ih _ =>
    rw [leaves_node]
    exact List.append_ne_nil_of_left_ne_nil ih _

private theorem toTree_tree {α β : Type} (c : BPlusTree α β) :
    (InsertResult.tree c).toTree = c := rfl

private theorem toTree_split {α β : Type} (l : BPlusTree α β) (s : α) (r : BPlusTree α β) :
    (InsertResult.split l s r).toTree = BPlusTree.node l [(s, r)] := rfl

/-- `InsertResult.ofNode` preserves the left-to-right leaf list `leaves`. -/
theorem leaves_toTree_ofNode {α β : Type} (t : ℕ) (first : BPlusTree α β)
    (rest : List (Branch α β)) :
    (InsertResult.ofNode t first rest).toTree.leaves = (BPlusTree.node first rest).leaves := by
  unfold InsertResult.ofNode
  split_ifs with h
  · rfl
  · cases hdrop : rest.drop t with
    | nil => rfl
    | cons sc right =>
      rcases sc with ⟨s, c⟩
      rw [toTree_split, leaves_node, leavesRest_eq_flatMap, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Branch.child_mk]
      have happ := congrArg (List.flatMap fun e : Branch α β ↦ e.child.leaves)
        (List.take_append_drop t rest).symm
      rw [hdrop, List.flatMap_append, List.flatMap_cons, Branch.child_mk] at happ
      simp only [leaves_node, leavesRest_eq_flatMap]
      rw [happ, List.append_assoc]

/-- `mergeOrShareNode` concatenates the leaf lists of the two interior nodes. -/
theorem leaves_mergeOrShareNode {α β : Type} (t : ℕ)
    (lf : BPlusTree α β) (lr : List (Branch α β)) (sep : α)
    (rf : BPlusTree α β) (rr : List (Branch α β)) :
    (mergeOrShareNode t lf lr sep rf rr).toTree.leaves =
      (BPlusTree.node lf lr).leaves ++ (BPlusTree.node rf rr).leaves := by
  rw [mergeOrShareNode_eq]
  dsimp only
  split_ifs with h
  · simp [toTree_tree, leaves_node]
  · set all := lr ++ (sep, rf) :: rr
    cases hdrop : all.drop (all.length / 2) with
    | nil => simp [toTree_tree, leaves_node, all]
    | cons sc right =>
      rcases sc with ⟨s, c⟩
      rw [toTree_split, leaves_node, leavesRest_eq_flatMap, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Branch.child_mk]
      have happ : (all.take (all.length / 2)).flatMap (fun e : Branch α β ↦ e.child.leaves) ++
          (c.leaves ++ right.flatMap (fun e : Branch α β ↦ e.child.leaves)) =
          all.flatMap (fun e : Branch α β ↦ e.child.leaves) := by
        have h1 := congrArg (List.flatMap fun e : Branch α β ↦ e.child.leaves)
          (hdrop ▸ List.take_append_drop (all.length / 2) all)
        simp only [List.flatMap_append, List.flatMap_cons, Branch.child_mk] at h1
        exact h1
      simp only [leaves_node, leavesRest_eq_flatMap, List.append_assoc]
      rw [happ]
      simp [all, List.flatMap_append, Branch.child_mk]

/-- `joinRightAux` concatenates `l.leaves ++ r.leaves` whenever `2 ≤ r.height`. -/
theorem leaves_joinRightAux_of_two_le {α β : Type} (t : ℕ) (sep : α) :
    ∀ (d : ℕ) (l r : BPlusTree α β),
      Balanced l → 2 ≤ r.height → l.height = r.height + d →
      (joinRightAux t sep d l r).ret.toTree.leaves = l.leaves ++ r.leaves := by
  intro d
  induction d with
  | zero =>
    intro l r _ hr2 hlh
    cases l with
    | leaf ls =>
      simp only [height_leaf] at hlh
      omega
    | node lf lr =>
      cases r with
      | leaf rs =>
        simp only [height_leaf] at hr2
        omega
      | node rf rr =>
        rw [joinRightAux_zero_node, TimeM.ret_bind, TimeM.ret_pure]
        exact leaves_mergeOrShareNode t lf lr sep rf rr
  | succ d ih =>
    intro l r hbl hr2 hlh
    cases l with
    | leaf ls =>
      simp only [height_leaf] at hlh
      omega
    | node lf lr =>
      cases hrev : lr.reverse with
      | nil =>
        have hnil : lr = [] := List.reverse_eq_nil_iff.mp hrev
        subst hnil
        have hfl : lf.height = r.height + d := by
          rw [hbl.height_node] at hlh
          omega
        rw [joinRightAux_succ_node, hrev]
        simp only [TimeM.ret_bind]
        have hih := ih lf r hbl.first hr2 hfl
        cases hres : (joinRightAux t sep d lf r).ret with
        | tree c =>
          dsimp only
          rw [TimeM.ret_pure, toTree_tree]
          rw [hres, toTree_tree] at hih
          simpa [leaves_node] using hih
        | split a s b =>
          dsimp only
          rw [TimeM.ret_pure, leaves_toTree_ofNode]
          rw [hres, toTree_split] at hih
          simpa [leaves_node] using hih
      | cons last revInit =>
        rcases last with ⟨sLast, cLast⟩
        have hlr : lr = revInit.reverse ++ [(sLast, cLast)] := by
          have := congrArg List.reverse hrev
          simpa using this
        have hc_mem : (sLast, cLast) ∈ lr := by rw [hlr]; simp
        have hcl : cLast.height = lf.height := hbl.height_of_mem_rest hc_mem
        have hch : cLast.height = r.height + d := by
          rw [hbl.height_node] at hlh
          omega
        have hih := ih cLast r (hbl.of_mem_rest hc_mem) hr2 hch
        rw [joinRightAux_succ_node, hrev]
        simp only [TimeM.ret_bind]
        cases hres : (joinRightAux t sep d cLast r).ret with
        | tree c =>
          dsimp only
          rw [TimeM.ret_pure, toTree_tree]
          rw [hres, toTree_tree] at hih
          simp only [leaves_node, leavesRest_eq_flatMap, List.flatMap_append,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, Branch.child_mk]
          rw [hih]
          conv_rhs => rw [hlr]
          simp [List.flatMap_append, Branch.child_mk, List.append_assoc]
        | split a s b =>
          dsimp only
          rw [TimeM.ret_pure, leaves_toTree_ofNode]
          rw [hres, toTree_split, leaves_node] at hih
          simp only [leaves_node, leavesRest_eq_flatMap, List.flatMap_append,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, Branch.child_mk]
          have hih' : a.leaves ++ b.leaves = cLast.leaves ++ r.leaves := by
            simpa [leavesRest_cons, leavesRest_nil, Branch.child_mk] using hih
          rw [hih']
          conv_rhs => rw [hlr]
          simp [List.flatMap_append, Branch.child_mk, List.append_assoc]

/-- `joinLeftAux` concatenates `l.leaves ++ r.leaves` whenever `2 ≤ l.height`. -/
theorem leaves_joinLeftAux_of_two_le {α β : Type} (t : ℕ) (sep : α) :
    ∀ (d : ℕ) (l r : BPlusTree α β),
      Balanced r → 2 ≤ l.height → r.height = l.height + d →
      (joinLeftAux t sep d l r).ret.toTree.leaves = l.leaves ++ r.leaves := by
  intro d
  induction d with
  | zero =>
    intro l r _ hl2 hrh
    cases l with
    | leaf ls =>
      simp only [height_leaf] at hl2
      omega
    | node lf lr =>
      cases r with
      | leaf rs =>
        simp only [height_leaf] at hrh
        omega
      | node rf rr =>
        rw [joinLeftAux_zero_node, TimeM.ret_bind, TimeM.ret_pure]
        exact leaves_mergeOrShareNode t lf lr sep rf rr
  | succ d ih =>
    intro l r hbr hl2 hrh
    cases r with
    | leaf rs =>
      simp only [height_leaf] at hrh
      omega
    | node rf rr =>
      have hrf : rf.height = l.height + d := by
        rw [hbr.height_node] at hrh
        omega
      have hih := ih l rf hbr.first hl2 hrf
      rw [joinLeftAux_succ_node]
      simp only [TimeM.ret_bind]
      cases hres : (joinLeftAux t sep d l rf).ret with
      | tree c =>
        dsimp only
        rw [TimeM.ret_pure, toTree_tree]
        rw [hres, toTree_tree] at hih
        simp only [leaves_node, leavesRest_eq_flatMap]
        rw [hih, List.append_assoc]
      | split a s b =>
        dsimp only
        rw [TimeM.ret_pure, leaves_toTree_ofNode]
        rw [hres, toTree_split, leaves_node] at hih
        simp only [leavesRest_cons, leavesRest_nil, List.append_nil] at hih
        simp only [leaves_node, leavesRest_eq_flatMap, List.flatMap_cons, Branch.child_mk]
        rw [← List.append_assoc, hih, List.append_assoc]

theorem dropLast_append_singleton_getLast {γ : Type*} {xs : List γ} (hne : xs ≠ []) :
    xs.dropLast ++ [xs.getLast hne] = xs := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hne' : y :: ys ≠ [] := List.cons_ne_nil _ _
      simpa [List.dropLast_cons_of_ne_nil hne', List.getLast_cons hne'] using ih hne'

private theorem dropLast_append_of_ne_nil' {γ : Type*} (xs : List γ) {ys : List γ}
    (hys : ys ≠ []) :
    (xs ++ ys).dropLast = xs ++ ys.dropLast := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have happ : xs ++ ys ≠ [] := List.append_ne_nil_of_right_ne_nil xs hys
    rw [List.cons_append, List.dropLast_cons_of_ne_nil happ, ih, List.cons_append]

theorem head_append_tail_eq {γ : Type*} {xs : List γ} (hne : xs ≠ []) :
    [xs.head hne] ++ xs.tail = xs := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x xs => simp

/-- Exact leaf-list formula for `joinRightAux` when the right operand is a single leaf. -/
theorem leaves_joinRightAux_leaf {α β : Type} (t : ℕ) (sep : α) :
    ∀ (d : ℕ) (l : BPlusTree α β) (rs : List (α × β)),
      Balanced l → l.height = 1 + d →
      (joinRightAux t sep d l (.leaf rs)).ret.toTree.leaves =
        l.leaves.dropLast ++
          (mergeOrShareLeaf t (l.leaves.getLast (leaves_ne_nil l)) rs).toTree.leaves := by
  intro d
  induction d with
  | zero =>
    intro l rs _ hlh
    cases l with
    | leaf ls =>
      rw [joinRightAux_zero_leaf, TimeM.ret_bind, TimeM.ret_pure]
      simp
    | node lf lr =>
      have := height_pos (tr := lf)
      simp only [height_node] at hlh
      omega
  | succ d ih =>
    intro l rs hbl hlh
    cases l with
    | leaf ls =>
      simp only [height_leaf] at hlh
      omega
    | node lf lr =>
      cases hrev : lr.reverse with
      | nil =>
        have hnil : lr = [] := List.reverse_eq_nil_iff.mp hrev
        subst hnil
        have hfl : lf.height = 1 + d := by rw [hbl.height_node] at hlh; omega
        have hih := ih lf rs hbl.first hfl
        rw [joinRightAux_succ_node, hrev]
        simp only [TimeM.ret_bind]
        cases hres : (joinRightAux t sep d lf (.leaf rs)).ret with
        | tree c =>
          dsimp only
          rw [TimeM.ret_pure, toTree_tree]
          rw [hres, toTree_tree] at hih
          simpa [leaves_node] using hih
        | split a s b =>
          dsimp only
          rw [TimeM.ret_pure, leaves_toTree_ofNode]
          rw [hres, toTree_split] at hih
          simpa [leaves_node] using hih
      | cons last revInit =>
        rcases last with ⟨sLast, cLast⟩
        have hlr : lr = revInit.reverse ++ [(sLast, cLast)] := by
          have := congrArg List.reverse hrev
          simpa using this
        have hc_mem : (sLast, cLast) ∈ lr := by rw [hlr]; simp
        have hcl : cLast.height = lf.height := hbl.height_of_mem_rest hc_mem
        have hch : cLast.height = 1 + d := by rw [hbl.height_node] at hlh; omega
        have hih := ih cLast rs (hbl.of_mem_rest hc_mem) hch
        have hneC : cLast.leaves ≠ [] := leaves_ne_nil cLast
        have hl_leaves : (BPlusTree.node lf lr).leaves =
            (lf.leaves ++ revInit.reverse.flatMap fun e ↦ e.2.leaves) ++ cLast.leaves := by
          rw [leaves_node, leavesRest_eq_flatMap, hlr, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, Branch.child_mk, List.append_assoc]
        have hdl : (BPlusTree.node lf lr).leaves.dropLast =
            (lf.leaves ++ revInit.reverse.flatMap fun e ↦ e.2.leaves) ++
              cLast.leaves.dropLast := by
          rw [hl_leaves, dropLast_append_of_ne_nil' _ hneC]
        have hgl : (BPlusTree.node lf lr).leaves.getLast (leaves_ne_nil _) =
            cLast.leaves.getLast hneC := by
          simp_rw [hl_leaves]
          exact List.getLast_append_of_ne_nil _ hneC
        rw [hdl, hgl]
        rw [joinRightAux_succ_node, hrev]
        simp only [TimeM.ret_bind]
        cases hres : (joinRightAux t sep d cLast (.leaf rs)).ret with
        | tree c =>
          dsimp only
          rw [TimeM.ret_pure, toTree_tree]
          rw [hres, toTree_tree] at hih
          simp only [leaves_node, leavesRest_eq_flatMap, List.flatMap_append,
            List.flatMap_cons, List.flatMap_nil, List.append_nil]
          rw [hih]
          simp only [Branch.child, List.append_assoc]
        | split a s b =>
          dsimp only
          rw [TimeM.ret_pure, leaves_toTree_ofNode]
          rw [hres, toTree_split, leaves_node] at hih
          have hih' : a.leaves ++ b.leaves =
              cLast.leaves.dropLast ++
                (mergeOrShareLeaf t (cLast.leaves.getLast hneC) rs).toTree.leaves := by
            simpa [leavesRest_cons, leavesRest_nil, Branch.child_mk] using hih
          simp only [leaves_node, leavesRest_eq_flatMap, List.flatMap_append,
            List.flatMap_cons, List.flatMap_nil, List.append_nil]
          rw [hih']
          simp only [Branch.child, List.append_assoc]

/-- Exact leaf-list formula for `joinLeftAux` when the left operand is a single leaf. -/
theorem leaves_joinLeftAux_leaf {α β : Type} (t : ℕ) (sep : α) :
    ∀ (d : ℕ) (ls : List (α × β)) (r : BPlusTree α β),
      Balanced r → r.height = 1 + d →
      (joinLeftAux t sep d (.leaf ls) r).ret.toTree.leaves =
        (mergeOrShareLeaf t ls (r.leaves.head (leaves_ne_nil r))).toTree.leaves ++
          r.leaves.tail := by
  intro d
  induction d with
  | zero =>
    intro ls r _ hrh
    cases r with
    | leaf rs =>
      rw [joinLeftAux_zero_leaf, TimeM.ret_bind, TimeM.ret_pure]
      simp
    | node rf rr =>
      have := height_pos (tr := rf)
      simp only [height_node] at hrh
      omega
  | succ d ih =>
    intro ls r hbr hrh
    cases r with
    | leaf rs =>
      simp only [height_leaf] at hrh
      omega
    | node rf rr =>
      have hrf : rf.height = 1 + d := by rw [hbr.height_node] at hrh; omega
      have hih := ih ls rf hbr.first hrf
      have hneF : rf.leaves ≠ [] := leaves_ne_nil rf
      have hr_leaves : (BPlusTree.node rf rr).leaves = rf.leaves ++ leavesRest rr := by
        rw [leaves_node]
      have hhd : (BPlusTree.node rf rr).leaves.head (leaves_ne_nil _) =
          rf.leaves.head hneF := by
        simp_rw [hr_leaves]
        exact List.head_append_of_ne_nil hneF
      have htl : (BPlusTree.node rf rr).leaves.tail = rf.leaves.tail ++ leavesRest rr := by
        rw [hr_leaves]
        cases hfl : rf.leaves with
        | nil => exact absurd hfl hneF
        | cons _ _ => simp
      rw [hhd, htl]
      rw [joinLeftAux_succ_node]
      simp only [TimeM.ret_bind]
      cases hres : (joinLeftAux t sep d (.leaf ls) rf).ret with
      | tree c =>
        dsimp only
        rw [TimeM.ret_pure, toTree_tree]
        rw [hres, toTree_tree] at hih
        simp only [leaves_node]
        rw [hih, List.append_assoc]
      | split a s b =>
        dsimp only
        rw [TimeM.ret_pure, leaves_toTree_ofNode]
        rw [hres, toTree_split, leaves_node] at hih
        simp only [leavesRest_cons, leavesRest_nil, List.append_nil] at hih
        simp only [leaves_node, leavesRest_eq_flatMap, List.flatMap_cons, Branch.child_mk]
        rw [← List.append_assoc, hih, List.append_assoc, ← leavesRest_eq_flatMap]

/-- Every leaf in `mergeOrShareLeaf` produces at most `2` leaves. -/
theorem leaves_mergeOrShareLeaf_length_le_two {α β : Type} (t : ℕ) (ls rs : List (α × β)) :
    (mergeOrShareLeaf t ls rs).toTree.leaves.length ≤ 2 := by
  have hdef : mergeOrShareLeaf t ls rs =
      if (ls ++ rs).length ≤ 2 * t - 1 then .tree (.leaf (ls ++ rs))
      else match (ls ++ rs).drop ((ls ++ rs).length / 2) with
        | [] => .tree (.leaf (ls ++ rs))
        | p :: right =>
          .split (.leaf ((ls ++ rs).take ((ls ++ rs).length / 2))) p.1 (.leaf (p :: right)) :=
    rfl
  rw [hdef]
  split_ifs with h
  · simp [toTree_tree]
  · cases (ls ++ rs).drop ((ls ++ rs).length / 2) with
    | nil => simp [toTree_tree]
    | cons p right =>
      simp [toTree_split, leaves_node]

/-- Every leaf of a non-empty well-formed B+-tree is non-empty. -/
theorem mem_leaves_ne_nil_of_isWF {α β : Type} [LinearOrder α] {t : ℕ}
    {tr : BPlusTree α β} (hwf : IsWF t tr) (hne : tr ≠ .leaf []) :
    ∀ x ∈ tr.leaves, x ≠ [] := by
  have ht : 2 ≤ t := hwf.two_le
  cases tr with
  | leaf entries =>
    intro x hx
    simp only [leaves_leaf, List.mem_singleton] at hx
    subst hx
    exact fun h ↦ hne (congrArg BPlusTree.leaf h)
  | node first rest =>
    have hocc : ∀ c ∈ (BPlusTree.node first rest).children, Occupied t c :=
      hwf.occupied_of_mem_children
    clear hwf hne
    have hsub : ∀ c : BPlusTree α β, Occupied t c → ∀ x ∈ c.leaves, x ≠ [] := by
      intro c hc
      induction c with
      | leaf es =>
        cases hc with
        | leaf hlo _ =>
          intro x hx
          simp only [leaves_leaf, List.mem_singleton] at hx
          subst hx
          intro hnil
          simp [hnil] at hlo
          omega
      | node f r ihf ihr =>
        cases hc with
        | node _ _ hf hr =>
          intro x hx
          rw [leaves_node, List.mem_append] at hx
          rcases hx with hx | hx
          · exact ihf hf x hx
          · rw [leavesRest_eq_flatMap, List.mem_flatMap] at hx
            rcases hx with ⟨e, he, hxe⟩
            exact ihr e he (hr e he) x hxe
    intro x hx
    rw [leaves_node, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hsub first (hocc first List.mem_cons_self) x hx
    · rw [leavesRest_eq_flatMap, List.mem_flatMap] at hx
      rcases hx with ⟨e, he, hxe⟩
      exact hsub e.2 (hocc e.2 (List.mem_cons_of_mem _ (List.mem_map_of_mem he))) x hxe

/-- Minimum element witness for a non-empty well-formed B+-tree. -/
theorem exists_min?_of_isWF_ne_nil' {α β : Type} [LinearOrder α] {t : ℕ}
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

/-- Non-empty `toList` for any non-empty well-formed B+-tree. -/
theorem toList_ne_nil_of_isWF_ne_leaf_nil {α β : Type} [LinearOrder α] {t : ℕ}
    {tr : BPlusTree α β} (h : IsWF t tr) (hne : tr ≠ .leaf []) : tr.toList ≠ [] := by
  cases tr with
  | leaf es =>
    simpa [toList_leaf] using fun heq ↦ hne (congrArg BPlusTree.leaf heq)
  | node first rest =>
    have hf := (h.occupied_of_mem_children first List.mem_cons_self).toList_ne_nil h.two_le
    rw [toList_node]
    exact List.append_ne_nil_of_left_ne_nil hf _

private theorem leaves_finishJoin_of_toTree_eq {α β : Type}
    (res : InsertResult α β) (lvs : List (List (α × β)))
    (heq : res.toTree.leaves = lvs) :
    (match res with
      | .tree tr => (pure tr : TimeM ℕ (BPlusTree α β))
      | .split a s b =>
          TimeM.tick 1 >>= fun _ ↦ pure (BPlusTree.node a [(s, b)])).ret.leaves = lvs := by
  cases res with
  | tree c => simpa [TimeM.ret_pure, toTree_tree] using heq
  | split a s b =>
    simpa [TimeM.ret_bind, TimeM.ret_pure, leaves_node, leavesRest_cons, leavesRest_nil,
      toTree_split] using heq

/-- Exact leaf-list characterization of `bPlusJoinM` when `r` is a non-empty single leaf. -/
theorem leaves_bPlusJoinM_of_leaf_right {α β : Type} [LinearOrder α] {t : ℕ}
    {l : BPlusTree α β} {rs : List (α × β)} (hl : IsWF t l) (hr : IsWF t (.leaf rs))
    (hnl : l ≠ .leaf []) (hrs : rs ≠ []) (_hord : ∀ p ∈ l.toList, ∀ q ∈ rs, p.1 < q.1) :
    (bPlusJoinM t l (.leaf rs)).ret.leaves =
      l.leaves.dropLast ++
        (mergeOrShareLeaf t (l.leaves.getLast (leaves_ne_nil l)) rs).toTree.leaves := by
  have hner : (BPlusTree.leaf rs).toList ≠ [] := by simpa [toList_leaf] using hrs
  obtain ⟨p, hp_min, _, _⟩ := exists_min?_of_isWF_ne_nil' hr hner
  have hnr : BPlusTree.leaf rs ≠ .leaf [] := fun heq ↦ hrs (BPlusTree.leaf.inj heq)
  have hcore := congrArg TimeM.ret (bPlusJoinM_eq_core (t := t) hnl hnr hp_min)
  rw [hcore, bPlusJoinCoreM_eq]
  have hht : (BPlusTree.leaf rs).height ≤ l.height := by
    have := height_pos (tr := l)
    rw [height_leaf]
    omega
  simp only [TimeM.ret_bind, hht, ↓reduceIte]
  rw [height_leaf]
  exact leaves_finishJoin_of_toTree_eq _ _
    (leaves_joinRightAux_leaf t p.1 (l.height - 1) l rs hl.balanced
      (by have := height_pos (tr := l); omega))

/-- Exact leaf-list characterization of `bPlusJoinM` when `l` is a non-empty single leaf and
`2 ≤ r.height`. -/
theorem leaves_bPlusJoinM_of_leaf_left {α β : Type} [LinearOrder α] {t : ℕ}
    {ls : List (α × β)} {r : BPlusTree α β} (_hl : IsWF t (.leaf ls)) (hr : IsWF t r)
    (hls : ls ≠ []) (hr2 : 2 ≤ r.height) (_hord : ∀ p ∈ ls, ∀ q ∈ r.toList, p.1 < q.1) :
    (bPlusJoinM t (.leaf ls) r).ret.leaves =
      (mergeOrShareLeaf t ls (r.leaves.head (leaves_ne_nil r))).toTree.leaves ++
        r.leaves.tail := by
  have hnr : r ≠ .leaf [] := by
    intro heq
    rw [heq, height_leaf] at hr2
    omega
  have hner : r.toList ≠ [] := toList_ne_nil_of_isWF_ne_leaf_nil hr hnr
  obtain ⟨p, hp_min, _, _⟩ := exists_min?_of_isWF_ne_nil' hr hner
  have hnl : BPlusTree.leaf ls ≠ .leaf [] := fun heq ↦ hls (BPlusTree.leaf.inj heq)
  have hcore := congrArg TimeM.ret (bPlusJoinM_eq_core (t := t) hnl hnr hp_min)
  rw [hcore, bPlusJoinCoreM_eq]
  have hht : ¬ r.height ≤ (BPlusTree.leaf ls).height := by rw [height_leaf]; omega
  simp only [TimeM.ret_bind, hht, ↓reduceIte]
  rw [height_leaf]
  exact leaves_finishJoin_of_toTree_eq _ _
    (leaves_joinLeftAux_leaf t p.1 (r.height - 1) ls r hr.balanced (by omega))

/-- Literal leaf-list concatenation for `bPlusJoinM` whenever `2 ≤ l.height` and `2 ≤ r.height`. -/
theorem leaves_bPlusJoinM_of_two_le_eq {α β : Type} [LinearOrder α] {t : ℕ}
    {l r : BPlusTree α β} (hl : IsWF t l) (hr : IsWF t r)
    (hl2 : 2 ≤ l.height) (hr2 : 2 ≤ r.height) :
    (bPlusJoinM t l r).ret.leaves = l.leaves ++ r.leaves := by
  have hnl : l ≠ .leaf [] := by intro heq; rw [heq, height_leaf] at hl2; omega
  have hnr : r ≠ .leaf [] := by intro heq; rw [heq, height_leaf] at hr2; omega
  have hner : r.toList ≠ [] := toList_ne_nil_of_isWF_ne_leaf_nil hr hnr
  obtain ⟨p, hp_min, _, _⟩ := exists_min?_of_isWF_ne_nil' hr hner
  have hcore := congrArg TimeM.ret (bPlusJoinM_eq_core (t := t) hnl hnr hp_min)
  rw [hcore, bPlusJoinCoreM_eq]
  by_cases hht : r.height ≤ l.height
  · simp only [TimeM.ret_bind, hht, ↓reduceIte]
    exact leaves_finishJoin_of_toTree_eq _ _
      (leaves_joinRightAux_of_two_le t p.1 (l.height - r.height) l r hl.balanced hr2 (by omega))
  · simp only [TimeM.ret_bind, hht, ↓reduceIte]
    exact leaves_finishJoin_of_toTree_eq _ _
      (leaves_joinLeftAux_of_two_le t p.1 (r.height - l.height) l r hr.balanced hl2 (by omega))

end Papers.arxiv_2306_13937
