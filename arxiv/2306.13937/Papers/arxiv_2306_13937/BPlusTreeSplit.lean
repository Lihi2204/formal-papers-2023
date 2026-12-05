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
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2306_13937.BPlusTreeJoin

import CslibFrontier.DataStructure.BPlusTree.Height
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith

/-!
# B+-Tree Split Operation (Appendix A.2)

Formalization of Appendix A.2 (`subsec:split`, `main.tex:802-853`) of Brito, Albertini, and
Travençolo, *"A Dynamic Data Structure for Representing Timed Transitive Closures on Disk"*
(`arXiv:2306.13937`), built on `Cslib.DataStructure.BPlusTree`, `Cslib.Algorithms.Lean.TimeM`,
and `Papers.arxiv_2306_13937.BPlusTreeJoin`:

* **Algorithm 4 (`alg:split`, `main.tex:816-833`)**: `bPlusSplitM` (`bPlusSplit`), recursively
  splitting around a key `k` into `(T_left, T_right)` with all keys `< k` in `T_left` and all
  keys `≥ k` in `T_right`, collapsing single-child roots, and joining partial trees via
  Algorithm 3 (`bPlusJoinM`);
* **Full functional correctness (`bPlusSplitM_correct`)**: preserves `BPlusTree.IsWF`,
  partitions `tr.toList` exactly at `k`, and never increases tree height;
* **Theorem 5 (`main.tex:835-851`)**: `time_bPlusSplitM_le_height`,
  `time_bPlusSplitM_le_natLog`, `time_bPlusSplitM_le_logb`, and `bPlusSplitM_costIsBigO`,
  establishing the $O(\log_B(\tau))$ worst-case disk-page complexity via the telescoping
  height-difference potential and `Cslib.DataStructure.BPlusTree.IsWF.height_le_log`.

## Main definitions

* `Papers.arxiv_2306_13937.splitLeaf`, `splitNonLeaf`, `mkCollapsedNode`: node-partitioning
  primitives for Algorithm 4 (`main.tex:808-812`).
* `Papers.arxiv_2306_13937.bPlusSplitM`, `bPlusSplit`: Algorithm 4 (`alg:split`).
* `Papers.arxiv_2306_13937.WFBPlusTree`: well-formed B+-tree carrier for `CostIsBigO`.

## Main results

* `bPlusSplitM_correct`: full well-formedness, key-partition, and height invariants.
* `time_bPlusSplitM_le_height`, `time_bPlusSplitM_le_natLog`, `time_bPlusSplitM_le_logb`,
  `bPlusSplitM_costIsBigO`: **Theorem 5** (`main.tex:835-851`).
-/

public section

namespace Papers.arxiv_2306_13937

open Cslib Cslib.Algorithms.Lean Cslib.DataStructure Cslib.DataStructure.BPlusTree Filter

/-! ### Node-Partitioning Primitives (`split_leaf` and `split_non_leaf` in Algorithm 4) -/

/-- Collapse a possibly empty or single-child branch list into a valid B+-tree root
(`main.tex:812`): `[] ↦ leaf []`, `[(_, c)] ↦ c`, and `(_, c) :: e :: es ↦ node c (e :: es)`. -/
@[expose] def mkCollapsedNode {α β : Type} : List (Branch α β) → BPlusTree α β
  | [] => .leaf []
  | [(_, c)] => c
  | (_, c) :: e :: es => .node c (e :: es)

/-- Partition a leaf's entries into `(T_left, T_right)` with keys `< k` on the left and
keys `≥ k` on the right (`main.tex:805, 808`). -/
@[expose] def splitLeaf {α β : Type} [LinearOrder α] (k : α) (entries : List (α × β)) :
    BPlusTree α β × BPlusTree α β :=
  (.leaf (entries.takeWhile fun p ↦ decide (p.1 < k)),
   .leaf (entries.dropWhile fun p ↦ decide (p.1 < k)))

/-- Partition an interior node `(first, rest)` around key `k` into `(T_left, T_child, T_right)`
where `T_child` is the unique child whose key range can straddle `k`, all keys in `T_left` are
`< k`, all keys in `T_right` are `≥ k`, and single-child roots are collapsed
(`main.tex:811-812`). -/
@[expose] def splitNonLeaf {α β : Type} [LinearOrder α] (k : α)
    (first : BPlusTree α β) (rest : List (Branch α β)) :
    BPlusTree α β × BPlusTree α β × BPlusTree α β :=
  let leftBr := rest.takeWhile fun e ↦ decide (e.1 < k)
  let rightBr := rest.dropWhile fun e ↦ decide (e.1 < k)
  match leftBr.reverse with
  | [] => (.leaf [], first, mkCollapsedNode rightBr)
  | (_, cLast) :: revInit =>
    let init := revInit.reverse
    let tLeft := match init with
      | [] => first
      | _ :: _ => .node first init
    (tLeft, cLast, mkCollapsedNode rightBr)

/-- The descending child chosen by `splitNonLeaf` has strictly smaller height than the node. -/
theorem height_splitNonLeaf_child_lt {α β : Type} [LinearOrder α] (k : α)
    (first : BPlusTree α β) (rest : List (Branch α β)) :
    (splitNonLeaf k first rest).2.1.height < (BPlusTree.node first rest).height := by
  unfold splitNonLeaf
  dsimp only
  cases hrev : (rest.takeWhile fun e ↦ decide (e.1 < k)).reverse with
  | nil =>
    dsimp only
    have h := height_succ_le_of_mem_children (tr := BPlusTree.node first rest) List.mem_cons_self
    omega
  | cons e revInit =>
    rcases e with ⟨sLast, cLast⟩
    dsimp only
    have hmem_take : (sLast, cLast) ∈ rest.takeWhile (fun e ↦ decide (e.1 < k)) := by
      have : (sLast, cLast) ∈ (rest.takeWhile fun e ↦ decide (e.1 < k)).reverse := by
        rw [hrev]; exact List.mem_cons_self
      exact List.mem_reverse.1 this
    have hmem_rest : (sLast, cLast) ∈ rest := (List.takeWhile_prefix _).sublist.mem hmem_take
    have hmem_ch : cLast ∈ (BPlusTree.node first rest).children :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem hmem_rest)
    have h := height_succ_le_of_mem_children hmem_ch
    omega

/-! ### Algorithm 4 (`alg:split`, Section A.2): `split` on B+-Trees -/

/-- **Algorithm 4 (`alg:split`, `main.tex:816-833`)**: splits a B+-tree `tr` around key `k`
into `(T_left, T_right)` containing all entries with keys `< k` and `≥ k` respectively,
tracking disk-page accesses in `TimeM ℕ`. -/
@[expose] def bPlusSplitM {α β : Type} [LinearOrder α] (t : ℕ) (k : α) :
    BPlusTree α β → TimeM ℕ (BPlusTree α β × BPlusTree α β)
  | .leaf entries => do
    TimeM.tick 3
    pure (splitLeaf k entries)
  | .node first rest => do
    TimeM.tick 3
    let sp := splitNonLeaf k first rest
    let (l', r') ← bPlusSplitM t k sp.2.1
    let resL ← bPlusJoinM t sp.1 l'
    let resR ← bPlusJoinM t r' sp.2.2
    pure (resL, resR)
termination_by tr => tr.height
decreasing_by
  exact height_splitNonLeaf_child_lt k first rest

/-- Pure version of Algorithm 4 (`bPlusSplitM`). -/
@[expose] def bPlusSplit {α β : Type} [LinearOrder α] (t : ℕ) (k : α) (tr : BPlusTree α β) :
    BPlusTree α β × BPlusTree α β :=
  (bPlusSplitM t k tr).ret

/-! ### Structural Lemmas for `takeWhile`, `dropWhile`, `mkCollapsedNode`, and `splitNonLeaf` -/

private theorem pred_of_mem_takeWhile {γ : Type*} (p : γ → Bool) (xs : List γ)
    {x : γ} (hx : x ∈ xs.takeWhile p) : p x = true := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.takeWhile_cons] at hx
    cases hp : p y with
    | true =>
      simp only [hp, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hp
      · exact ih hx
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hx

private theorem not_pred_head_dropWhile {γ : Type*} (p : γ → Bool) (xs : List γ)
    {hd : γ} {tl : List γ} (h : xs.dropWhile p = hd :: tl) : p hd = false := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.dropWhile_cons] at h
    cases hp : p x with
    | true =>
      simp only [hp, ↓reduceIte] at h
      exact ih h
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
      exact h.1 ▸ hp

private theorem toList_mkCollapsedNode {α β : Type} (br : List (Branch α β)) :
    (mkCollapsedNode br).toList = br.flatMap (fun e ↦ e.2.toList) := by
  match br with
  | [] => rfl
  | [(_, c)] => simp [mkCollapsedNode]
  | (_, c) :: e :: es => simp [mkCollapsedNode]

private theorem isWF_of_good {α β : Type} [LinearOrder α] {t h : ℕ} (ht : 2 ≤ t)
    {tr : BPlusTree α β} (hg : Good t h tr) (hsep : Separated tr)
    (hsort : tr.toList.IsSortedAssoc) : IsWF t tr :=
  ⟨ht, hg.occupied.width_le, fun _ ↦ by have := hg.occupied.le_width; omega,
    fun _ hc ↦ hg.occupied.of_mem_children hc, hg.balanced, hsep, hsort⟩

private theorem isWF_leaf_nil {α β : Type} [LinearOrder α] {t : ℕ} (ht : 2 ≤ t) :
    IsWF t (BPlusTree.leaf ([] : List (α × β))) :=
  ⟨ht, by simp, fun h ↦ absurd rfl (h []), by simp, .leaf, .leaf, List.isSortedAssoc_nil⟩

private theorem sep_of_sublist_branches {α β : Type} [LinearOrder α]
    {first : BPlusTree α β} {rest : List (Branch α β)} (hsep : Separated (.node first rest))
    {xs : List (Branch α β)} (hsub : xs.Sublist rest) :
    Separated (.node first xs) :=
  .node hsep.first (fun _ he ↦ hsep.of_mem_rest (hsub.mem he))
    (fun _ he _ hp ↦ hsep.le_of_mem (hsub.mem he) hp)
    (hsep.pairwise.sublist hsub)
    (fun _ he _ hp ↦ hsep.lt_of_mem_first (hsub.mem he) hp)

private theorem sep_mkCollapsedNode {α β : Type} [LinearOrder α]
    {first : BPlusTree α β} {rest : List (Branch α β)} (hsep : Separated (.node first rest))
    {br : List (Branch α β)} (hsub : br.Sublist rest) :
    Separated (mkCollapsedNode br) := by
  match br with
  | [] => exact .leaf
  | [(_, c)] => exact hsep.of_mem_rest (hsub.mem List.mem_cons_self)
  | (s₀, c₀) :: e₁ :: es =>
    have hp : ((s₀, c₀) :: e₁ :: es).Pairwise fun a b : Branch α β ↦
        ∀ p ∈ a.2.toList, p.1 < b.1 :=
      hsep.pairwise.sublist hsub
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.1 hp
    exact .node (hsep.of_mem_rest (hsub.mem List.mem_cons_self))
      (fun e he ↦ hsep.of_mem_rest (hsub.mem (List.mem_cons_of_mem _ he)))
      (fun e he p hp' ↦ hsep.le_of_mem (hsub.mem (List.mem_cons_of_mem _ he)) hp')
      htail (fun e he p hp' ↦ hhead e he p hp')

private theorem splitNonLeaf_spec {α β : Type} [LinearOrder α] {t : ℕ} (k : α)
    {first : BPlusTree α β} {rest : List (Branch α β)}
    (hwf : IsWF t (.node first rest)) :
    let (tLeft, tChild, tRight) := splitNonLeaf k first rest
    let H := (BPlusTree.node first rest).height
    let h := first.height
    IsWF t tLeft ∧ IsWF t tChild ∧ IsWF t tRight ∧
    tLeft.toList ++ tChild.toList ++ tRight.toList = (BPlusTree.node first rest).toList ∧
    tChild.height = h ∧
    (∀ p ∈ tLeft.toList, p.1 < k) ∧
    (∀ p ∈ tRight.toList, k ≤ p.1) ∧
    (tLeft = .leaf [] ∨ tLeft.height = h ∨ (tLeft.height = H ∧ tLeft.width ≤ 2 * t - 2)) ∧
    (tRight = .leaf [] ∨ tRight.height = h ∨ (tRight.height = H ∧ tRight.width ≤ 2 * t - 2)) := by
  set leftBr := rest.takeWhile (fun e ↦ decide (e.1 < k)) with hleftDef
  set rightBr := rest.dropWhile (fun e ↦ decide (e.1 < k)) with hrightDef
  have hsplit_br : leftBr ++ rightBr = rest := List.takeWhile_append_dropWhile
  have hleft_sub : leftBr.Sublist rest := hsplit_br ▸ List.sublist_append_left leftBr rightBr
  have hright_sub : rightBr.Sublist rest := hsplit_br ▸ List.sublist_append_right leftBr rightBr
  have ht := hwf.two_le
  have hw_rest : rest.length ≤ 2 * t - 1 := hwf.width_le
  obtain ⟨hf_good, hr_good⟩ := good_of_balanced_node hwf.balanced hwf.occupied_of_mem_children
  have hH_eq : (BPlusTree.node first rest).height = first.height + 1 := hwf.balanced.height_node
  have hright_wf : IsWF t (mkCollapsedNode rightBr) ∧
      (mkCollapsedNode rightBr = .leaf [] ∨
        (mkCollapsedNode rightBr).height = first.height ∨
        ((mkCollapsedNode rightBr).height = (BPlusTree.node first rest).height ∧
          (mkCollapsedNode rightBr).width ≤ 2 * t - 2)) := by
    have hsort_r : (mkCollapsedNode rightBr).toList.IsSortedAssoc := by
      rw [toList_mkCollapsedNode]
      have hsub1 : (rightBr.flatMap fun e ↦ e.2.toList).Sublist
          (rest.flatMap fun e ↦ e.2.toList) := hright_sub.flatMap _
      have hsub2 : (rest.flatMap fun e ↦ e.2.toList).Sublist
          (BPlusTree.node first rest).toList := by
        rw [toList_node]; exact List.sublist_append_right _ _
      exact hwf.sorted.sublist (hsub1.trans hsub2)
    have hsep_r : Separated (mkCollapsedNode rightBr) :=
      sep_mkCollapsedNode hwf.separated hright_sub
    match hrb : rightBr with
    | [] =>
      exact ⟨isWF_leaf_nil ht, Or.inl rfl⟩
    | [(s₀, c₀)] =>
      have hg : Good t first.height c₀ :=
        hr_good (s₀, c₀) (hright_sub.mem List.mem_cons_self)
      exact ⟨isWF_of_good ht hg hsep_r hsort_r, Or.inr (Or.inl hg.height_eq)⟩
    | (s₀, c₀) :: e₁ :: es =>
      have hg₀ : Good t first.height c₀ :=
        hr_good (s₀, c₀) (hright_sub.mem List.mem_cons_self)
      have hges : ∀ e ∈ e₁ :: es, Good t first.height e.2 := fun e he ↦
        hr_good e (hright_sub.mem (List.mem_cons_of_mem _ he))
      have hlen_rb : ((s₀, c₀) :: e₁ :: es).length ≤ rest.length := hright_sub.length_le
      have hlen_es : (e₁ :: es).length ≤ 2 * t - 2 := by
        rw [List.length_cons] at hlen_rb
        omega
      have hbal : Balanced (.node c₀ (e₁ :: es)) :=
        .node hg₀.balanced (fun e he ↦ (hges e he).balanced)
          (fun e he ↦ (hges e he).height_eq.trans hg₀.height_eq.symm)
      have hocc : ∀ c ∈ (BPlusTree.node c₀ (e₁ :: es)).children, Occupied t c := by
        intro c hc
        rw [children_node, List.mem_cons, List.mem_map] at hc
        rcases hc with rfl | ⟨e, he, rfl⟩
        · exact hg₀.occupied
        · exact (hges e he).occupied
      have hht : (BPlusTree.node c₀ (e₁ :: es)).height = (BPlusTree.node first rest).height := by
        rw [hbal.height_node, hg₀.height_eq, hH_eq]
      dsimp only [mkCollapsedNode]
      exact ⟨⟨ht, by rw [width_node]; omega, fun _ ↦ by rw [width_node]; simp,
          hocc, hbal, hsep_r, hsort_r⟩,
        Or.inr (Or.inr ⟨hht, by rw [width_node]; exact hlen_es⟩)⟩
  have hright_ge : ∀ p ∈ (mkCollapsedNode rightBr).toList, k ≤ p.1 := by
    intro p hp
    rw [toList_mkCollapsedNode, List.mem_flatMap] at hp
    rcases hp with ⟨e, he, hp⟩
    cases hrb : rightBr with
    | nil => simp [hrb] at he
    | cons e₀ es =>
      have hnot : decide (e₀.1 < k) = false := not_pred_head_dropWhile _ rest (hrightDef ▸ hrb)
      have hge₀ : k ≤ e₀.1 := by
        simp only [decide_eq_false_iff_not, not_lt] at hnot
        exact hnot
      rw [hrb, List.mem_cons] at he
      rcases he with rfl | he
      · exact hge₀.trans (hwf.separated.le_of_mem (hright_sub.mem (hrb ▸ List.mem_cons_self)) hp)
      · have hp_rb : (e₀ :: es).Pairwise fun a b : Branch α β ↦
            ∀ q ∈ a.2.toList, q.1 < b.1 :=
          hwf.separated.pairwise.sublist (hrb ▸ hright_sub)
        have hlt_e : ∀ q ∈ e₀.2.toList, q.1 < e.1 := (List.pairwise_cons.1 hp_rb).1 e he
        have hg₀ := hr_good e₀ (hright_sub.mem (hrb ▸ List.mem_cons_self))
        obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (hg₀.occupied.toList_ne_nil ht)
        have h1 : e₀.1 ≤ q.1 :=
          hwf.separated.le_of_mem (hright_sub.mem (hrb ▸ List.mem_cons_self)) hq
        have h2 : e.1 ≤ p.1 :=
          hwf.separated.le_of_mem (hright_sub.mem (hrb ▸ List.mem_cons_of_mem _ he)) hp
        exact hge₀.trans (h1.trans ((hlt_e q hq).le.trans h2))
  unfold splitNonLeaf
  dsimp only
  rw [← hleftDef, ← hrightDef]
  cases hrev : leftBr.reverse with
  | nil =>
    have hnil : leftBr = [] := List.reverse_eq_nil_iff.1 hrev
    have hrb_eq : rightBr = rest := by rw [← hsplit_br, hnil, List.nil_append]
    have hsort_f : first.toList.IsSortedAssoc :=
      hwf.sorted.sublist (toList_sublist_of_mem_children List.mem_cons_self)
    refine ⟨isWF_leaf_nil ht, isWF_of_good ht hf_good hwf.separated.first hsort_f,
      hright_wf.1, ?_, rfl, by simp, hright_ge, Or.inl rfl, hright_wf.2⟩
    rw [toList_leaf, List.nil_append, toList_mkCollapsedNode, hrb_eq, toList_node]
  | cons eLast revInit =>
    rcases eLast with ⟨sLast, cLast⟩
    set init := revInit.reverse with hinitDef
    have hleft_eq : leftBr = init ++ [(sLast, cLast)] := by
      have := congrArg List.reverse hrev
      simpa [hinitDef] using this
    have hinit_sub : init.Sublist rest :=
      (hleft_eq ▸ List.sublist_append_left init [(sLast, cLast)]).trans hleft_sub
    have hlast_mem_left : (sLast, cLast) ∈ leftBr := by
      rw [hleft_eq]; exact List.mem_append_right _ List.mem_cons_self
    have hlast_mem : (sLast, cLast) ∈ rest := hleft_sub.mem hlast_mem_left
    have hsLast_lt : sLast < k := by
      have h := pred_of_mem_takeWhile (fun e : Branch α β ↦ decide (e.1 < k)) rest
        (hleftDef ▸ hlast_mem_left)
      simpa using h
    have hcLast_good : Good t first.height cLast := hr_good (sLast, cLast) hlast_mem
    have hsort_cLast : cLast.toList.IsSortedAssoc :=
      hwf.sorted.sublist (toList_sublist_of_mem_children
        (List.mem_cons_of_mem _ (List.mem_map_of_mem hlast_mem)))
    have hcLast_wf : IsWF t cLast :=
      isWF_of_good ht hcLast_good (hwf.separated.of_mem_rest hlast_mem) hsort_cLast
    have htLeft_toList :
        (match init with | [] => first | _ :: _ => BPlusTree.node first init).toList =
        first.toList ++ init.flatMap (fun e ↦ e.2.toList) := by
      cases init <;> simp
    have htoList_eq :
        (match init with | [] => first | _ :: _ => BPlusTree.node first init).toList ++
          cLast.toList ++ (mkCollapsedNode rightBr).toList =
        (BPlusTree.node first rest).toList := by
      rw [htLeft_toList, toList_mkCollapsedNode, toList_node, ← hsplit_br, hleft_eq]
      simp [List.append_assoc]
    have htLeft_lt : ∀ p ∈ (match init with
        | [] => first | _ :: _ => BPlusTree.node first init).toList, p.1 < k := by
      intro p hp
      rw [htLeft_toList, List.mem_append, List.mem_flatMap] at hp
      rcases hp with hp | ⟨e, he, hp⟩
      · exact (hwf.separated.lt_of_mem_first hlast_mem hp).trans hsLast_lt
      · have hpw := hwf.separated.pairwise.sublist (hleft_eq ▸ hleft_sub)
        have hlt := (List.pairwise_append.1 hpw).2.2 e he (sLast, cLast) List.mem_cons_self p hp
        exact hlt.trans hsLast_lt
    have htLeft_wf : IsWF t (match init with
          | [] => first | _ :: _ => BPlusTree.node first init) ∧
        ((match init with | [] => first | _ :: _ => BPlusTree.node first init) = .leaf [] ∨
          (match init with | [] => first | _ :: _ => BPlusTree.node first init).height =
            first.height ∨
          ((match init with | [] => first | _ :: _ => BPlusTree.node first init).height =
              (BPlusTree.node first rest).height ∧
            (match init with | [] => first | _ :: _ => BPlusTree.node first init).width ≤
              2 * t - 2)) := by
      cases hinit : init with
      | nil =>
        have hsort_f : first.toList.IsSortedAssoc :=
          hwf.sorted.sublist (toList_sublist_of_mem_children List.mem_cons_self)
        exact ⟨isWF_of_good ht hf_good hwf.separated.first hsort_f, Or.inr (Or.inl rfl)⟩
      | cons e₁ es =>
        have hlen_init : (e₁ :: es).length ≤ 2 * t - 2 := by
          have h1 : leftBr.length ≤ rest.length := hleft_sub.length_le
          rw [hleft_eq, hinit, List.length_append] at h1
          simp only [List.length_singleton] at h1
          omega
        have hbal : Balanced (.node first (e₁ :: es)) :=
          .node hf_good.balanced (fun e he ↦ (hr_good e (hinit_sub.mem (hinit ▸ he))).balanced)
            (fun e he ↦ (hr_good e (hinit_sub.mem (hinit ▸ he))).height_eq)
        have hocc : ∀ c ∈ (BPlusTree.node first (e₁ :: es)).children, Occupied t c := by
          intro c hc
          rw [children_node, List.mem_cons, List.mem_map] at hc
          rcases hc with rfl | ⟨e, he, rfl⟩
          · exact hf_good.occupied
          · exact (hr_good e (hinit_sub.mem (hinit ▸ he))).occupied
        have hsep_l : Separated (.node first (e₁ :: es)) :=
          sep_of_sublist_branches hwf.separated (hinit ▸ hinit_sub)
        have hsort_l : (BPlusTree.node first (e₁ :: es)).toList.IsSortedAssoc := by
          have hsub : (BPlusTree.node first (e₁ :: es)).toList.Sublist
              (BPlusTree.node first rest).toList := by
            rw [← htoList_eq, hinit]
            exact (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
          exact hwf.sorted.sublist hsub
        have hht : (BPlusTree.node first (e₁ :: es)).height =
            (BPlusTree.node first rest).height := by
          rw [hbal.height_node, hH_eq]
        exact ⟨⟨ht, by rw [width_node]; omega, fun _ ↦ by simp, hocc, hbal, hsep_l, hsort_l⟩,
          Or.inr (Or.inr ⟨hht, by rw [width_node]; exact hlen_init⟩)⟩
    exact ⟨htLeft_wf.1, hcLast_wf, hright_wf.1, htoList_eq, hcLast_good.height_eq,
      htLeft_lt, hright_ge, htLeft_wf.2, hright_wf.2⟩

/-! ### Correctness and Telescoping Potential Bound for Algorithm 4 -/

private theorem join_left_step_bound {α β : Type} [LinearOrder α] {t h : ℕ}
    {tLeft l' : BPlusTree α β} (htL : IsWF t tLeft) (hl' : IsWF t l')
    (hord : ∀ p ∈ tLeft.toList, ∀ q ∈ l'.toList, p.1 < q.1)
    (hl'_le : l'.height ≤ h)
    (hshape : tLeft = .leaf [] ∨ tLeft.height = h ∨
      (tLeft.height = h + 1 ∧ tLeft.width ≤ 2 * t - 2)) :
    let res := bPlusJoinM t tLeft l'
    IsWF t res.ret ∧
    res.ret.toList = tLeft.toList ++ l'.toList ∧
    l'.height ≤ res.ret.height ∧
    res.ret.height ≤ h + 1 ∧
    res.time + 2 * l'.height ≤ 2 * res.ret.height + 5 := by
  have hcorr := bPlusJoinM_correct htL hl' hord
  obtain ⟨hwf, hlist, hmax_le, hle_max, hsharpL, _⟩ := hcorr
  rcases hshape with rfl | hh | ⟨hh, hw⟩
  · have hret : (bPlusJoinM t (.leaf []) l').ret = l' := ret_bPlusJoinM_leaf_nil_left t l'
    refine ⟨hwf, hlist, by rw [hret], by rw [hret]; omega, ?_⟩
    rw [time_bPlusJoinM_leaf_nil_left, hret]
    omega
  · have htime := time_bPlusJoinM_le t tLeft l'
    have hdiff : Int.natAbs ((tLeft.height : ℤ) - (l'.height : ℤ)) = h - l'.height := by omega
    rw [hdiff] at htime
    refine ⟨hwf, hlist, by omega, by omega, by omega⟩
  · have htime := time_bPlusJoinM_le t tLeft l'
    have hdiff : Int.natAbs ((tLeft.height : ℤ) - (l'.height : ℤ)) = h + 1 - l'.height := by omega
    rw [hdiff] at htime
    have heq : (bPlusJoinM t tLeft l').ret.height = h + 1 :=
      (hsharpL (by omega) hw).trans hh
    refine ⟨hwf, hlist, by omega, by omega, by omega⟩

private theorem join_right_step_bound {α β : Type} [LinearOrder α] {t h : ℕ}
    {r' tRight : BPlusTree α β} (hr' : IsWF t r') (htR : IsWF t tRight)
    (hord : ∀ p ∈ r'.toList, ∀ q ∈ tRight.toList, p.1 < q.1)
    (hr'_le : r'.height ≤ h)
    (hshape : tRight = .leaf [] ∨ tRight.height = h ∨
      (tRight.height = h + 1 ∧ tRight.width ≤ 2 * t - 2)) :
    let res := bPlusJoinM t r' tRight
    IsWF t res.ret ∧
    res.ret.toList = r'.toList ++ tRight.toList ∧
    r'.height ≤ res.ret.height ∧
    res.ret.height ≤ h + 1 ∧
    res.time + 2 * r'.height ≤ 2 * res.ret.height + 5 := by
  have hcorr := bPlusJoinM_correct hr' htR hord
  obtain ⟨hwf, hlist, hmax_le, hle_max, _, hsharpR⟩ := hcorr
  rcases hshape with rfl | hh | ⟨hh, hw⟩
  · have hret : (bPlusJoinM t r' (.leaf [])).ret = r' := ret_bPlusJoinM_leaf_nil_right t r'
    refine ⟨hwf, hlist, by rw [hret], by rw [hret]; omega, ?_⟩
    rw [time_bPlusJoinM_leaf_nil_right, hret]
    omega
  · have htime := time_bPlusJoinM_le t r' tRight
    have hdiff : Int.natAbs ((r'.height : ℤ) - (tRight.height : ℤ)) = h - r'.height := by omega
    rw [hdiff] at htime
    refine ⟨hwf, hlist, by omega, by omega, by omega⟩
  · have htime := time_bPlusJoinM_le t r' tRight
    have hdiff : Int.natAbs ((r'.height : ℤ) - (tRight.height : ℤ)) = h + 1 - r'.height := by omega
    rw [hdiff] at htime
    have heq : (bPlusJoinM t r' tRight).ret.height = h + 1 :=
      (hsharpR (by omega) hw).trans hh
    refine ⟨hwf, hlist, by omega, by omega, by omega⟩

/-- Simultaneous correctness and telescoping potential bound for Algorithm 4 (`bPlusSplitM`). -/
private theorem bPlusSplitM_spec {α β : Type} [LinearOrder α] {t : ℕ} (k : α) :
    ∀ (tr : BPlusTree α β), IsWF t tr →
      let out := bPlusSplitM t k tr
      let A := out.ret.1
      let B := out.ret.2
      IsWF t A ∧ IsWF t B ∧
      A.toList ++ B.toList = tr.toList ∧
      (∀ p ∈ A.toList, p.1 < k) ∧
      (∀ p ∈ B.toList, k ≤ p.1) ∧
      A.height ≤ tr.height ∧
      B.height ≤ tr.height ∧
      out.time ≤ 13 * tr.height + 2 * A.height + 2 * B.height := by
  intro tr
  induction hH : tr.height using Nat.strong_induction_on generalizing tr with
  | _ H ih =>
    intro hwf
    cases tr with
    | leaf entries =>
      have ht := hwf.two_le
      have hlen : entries.length ≤ 2 * t - 1 := hwf.width_le
      set ls := entries.takeWhile (fun p ↦ decide (p.1 < k)) with hlsDef
      set rs := entries.dropWhile (fun p ↦ decide (p.1 < k)) with hrsDef
      have hcat : ls ++ rs = entries := List.takeWhile_append_dropWhile
      have hsorted : entries.IsSortedAssoc := by simpa [toList_leaf] using hwf.sorted
      have hsort_both := List.isSortedAssoc_append_iff.1 (hcat.symm ▸ hsorted)
      have hls_len : ls.length ≤ 2 * t - 1 :=
        (List.takeWhile_prefix _).sublist.length_le.trans hlen
      have hrs_len : rs.length ≤ 2 * t - 1 := by
        have : rs.Sublist entries := hcat ▸ List.sublist_append_right ls rs
        exact this.length_le.trans hlen
      have hwfL : IsWF t (.leaf ls) :=
        ⟨ht, hls_len, fun h ↦ absurd rfl (h ls), by simp, .leaf, .leaf,
          by simpa [toList_leaf] using hsort_both.1⟩
      have hwfR : IsWF t (.leaf rs) :=
        ⟨ht, hrs_len, fun h ↦ absurd rfl (h rs), by simp, .leaf, .leaf,
          by simpa [toList_leaf] using hsort_both.2.1⟩
      have hltL : ∀ p ∈ ls, p.1 < k := fun p hp ↦ by
        have := pred_of_mem_takeWhile (fun q : α × β ↦ decide (q.1 < k)) entries (hlsDef ▸ hp)
        simpa using this
      have hgeR : ∀ p ∈ rs, k ≤ p.1 := by
        intro p hp
        cases hrs : rs with
        | nil => simp [hrs] at hp
        | cons hd tl =>
          have hnot := not_pred_head_dropWhile (fun q : α × β ↦ decide (q.1 < k)) entries
            (hrsDef ▸ hrs)
          have hge : k ≤ hd.1 := by simpa using hnot
          rw [hrs, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hge
          · exact hge.trans ((List.isSortedAssoc_cons_iff.1 (hrs ▸ hsort_both.2.1)).1 p hp).le
      rw [← hH]
      dsimp only
      rw [bPlusSplitM]
      simp only [splitLeaf, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, toList_leaf, height_leaf]
      exact ⟨hwfL, hwfR, hcat, hltL, hgeR, le_rfl, le_rfl, by omega⟩
    | node first rest =>
      have hsp := splitNonLeaf_spec k hwf
      dsimp only at hsp
      set sp := splitNonLeaf k first rest with hspDef
      set tLeft := sp.1
      set tChild := sp.2.1
      set tRight := sp.2.2
      obtain ⟨htL_wf, htC_wf, htR_wf, htoList_sp, htC_h, htL_lt, htR_ge, htL_sh, htR_sh⟩ := hsp
      have hH_node : (BPlusTree.node first rest).height = first.height + 1 :=
        hwf.balanced.height_node
      have hrec := ih tChild.height (by omega) tChild rfl htC_wf
      set outRec := bPlusSplitM t k tChild
      set l' := outRec.ret.1
      set r' := outRec.ret.2
      obtain ⟨hl'_wf, hr'_wf, hcat_rec, hl'_lt, hr'_ge, hl'_h, hr'_h, htime_rec⟩ := hrec
      have hsort_all : (tLeft.toList ++ (l'.toList ++ r'.toList) ++ tRight.toList).IsSortedAssoc :=
        by rw [hcat_rec, htoList_sp]; exact hwf.sorted
      have hordL : ∀ p ∈ tLeft.toList, ∀ q ∈ l'.toList, p.1 < q.1 := by
        have h1 := (List.isSortedAssoc_append_iff.1 hsort_all).1
        have h2 := (List.isSortedAssoc_append_iff.1 h1).2.2
        exact fun p hp q hq ↦ h2 p hp q (List.mem_append_left _ hq)
      have hordR : ∀ p ∈ r'.toList, ∀ q ∈ tRight.toList, p.1 < q.1 := by
        have h2 := (List.isSortedAssoc_append_iff.1 hsort_all).2.2
        exact fun p hp q hq ↦ h2 p (List.mem_append_right _ (List.mem_append_right _ hp)) q hq
      have hstepL := join_left_step_bound htL_wf hl'_wf hordL (htC_h ▸ hl'_h)
        (by rwa [hH_node] at htL_sh)
      have hstepR := join_right_step_bound hr'_wf htR_wf hordR (htC_h ▸ hr'_h)
        (by rwa [hH_node] at htR_sh)
      obtain ⟨hAL_wf, hAL_list, hAL_ge, hAL_le, hAL_time⟩ := hstepL
      obtain ⟨hAR_wf, hAR_list, hAR_ge, hAR_le, hAR_time⟩ := hstepR
      have hret_eq : (bPlusSplitM t k (.node first rest)).ret =
          ((bPlusJoinM t tLeft l').ret, (bPlusJoinM t r' tRight).ret) := by
        rw [bPlusSplitM]
        simp [hspDef, tLeft, tChild, tRight, outRec, l', r']
      have htime_eq : (bPlusSplitM t k (.node first rest)).time =
          3 + outRec.time + (bPlusJoinM t tLeft l').time + (bPlusJoinM t r' tRight).time := by
        rw [bPlusSplitM]
        simp [hspDef, tLeft, tChild, tRight, outRec, l', r', Nat.add_assoc]
      rw [← hH]
      dsimp only
      rw [hret_eq, htime_eq]
      dsimp only [l', r'] at hAL_ge hAL_le hAL_time hAR_ge hAR_le hAR_time htime_rec ⊢
      refine ⟨hAL_wf, hAR_wf, ?_, ?_, ?_, by omega, by omega, ?_⟩
      · rw [hAL_list, hAR_list, List.append_assoc, ← List.append_assoc l'.toList, hcat_rec,
          ← List.append_assoc, htoList_sp]
      · intro p hp
        rw [hAL_list, List.mem_append] at hp
        rcases hp with hp | hp
        · exact htL_lt p hp
        · exact hl'_lt p hp
      · intro p hp
        rw [hAR_list, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hr'_ge p hp
        · exact htR_ge p hp
      · rw [hH_node]
        rw [htC_h] at htime_rec
        omega

/-! ### Public Correctness and Theorem 5 (`main.tex:835-851`) -/

/-- **Full functional correctness of Algorithm 4 (`alg:split`, `main.tex:816-833`)**:
splitting a well-formed B+-tree `tr` around key `k` yields two well-formed B+-trees `(A, B)`
with `A.toList ++ B.toList = tr.toList`, all keys in `A` strictly less than `k`, all keys in
`B` at least `k`, and heights bounded by `tr.height`. -/
theorem bPlusSplitM_correct {α β : Type} [LinearOrder α] {t : ℕ} (k : α)
    {tr : BPlusTree α β} (hwf : IsWF t tr) :
    let A := (bPlusSplitM t k tr).ret.1
    let B := (bPlusSplitM t k tr).ret.2
    IsWF t A ∧ IsWF t B ∧
    A.toList ++ B.toList = tr.toList ∧
    (∀ p ∈ A.toList, p.1 < k) ∧
    (∀ p ∈ B.toList, k ≤ p.1) ∧
    A.height ≤ tr.height ∧
    B.height ≤ tr.height := by
  have h := bPlusSplitM_spec k tr hwf
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- Linear-in-height worst-case page-access bound for Algorithm 4 via telescoping potential:
`(bPlusSplitM t k tr).time ≤ 17 * tr.height` (`main.tex:844-849`). -/
theorem time_bPlusSplitM_le_height {α β : Type} [LinearOrder α] {t : ℕ} (k : α)
    {tr : BPlusTree α β} (hwf : IsWF t tr) :
    (bPlusSplitM t k tr).time ≤ 17 * tr.height := by
  have h := bPlusSplitM_spec k tr hwf
  have hA := h.2.2.2.2.2.1
  have hB := h.2.2.2.2.2.2.1
  have ht := h.2.2.2.2.2.2.2
  omega

/-- Discrete logarithmic page-access bound for Algorithm 4 using upstream
`Cslib.DataStructure.BPlusTree.IsWF.height_le_log`: for any `tr` with `tr.size ≤ τ`,
`(bPlusSplitM t k tr).time ≤ 17 * (Nat.log t τ + 1)`. -/
theorem time_bPlusSplitM_le_natLog {α β : Type} [LinearOrder α] {t : ℕ} (k : α)
    {tr : BPlusTree α β} (hwf : IsWF t tr) {τ : ℕ} (hsize : tr.size ≤ τ) :
    (bPlusSplitM t k tr).time ≤ 17 * (Nat.log t τ + 1) := by
  have h1 := time_bPlusSplitM_le_height k hwf
  have h2 := hwf.height_le_log
  have h3 := Nat.log_mono_right (b := t) hsize
  omega

private theorem natLog_le_two_mul_logb {t B τ : ℕ} (ht : 2 ≤ t) (hB : 2 ≤ B) (hBt : B ≤ 2 * t) :
    (Nat.log t τ : ℝ) ≤ 2 * Real.logb (B : ℝ) (τ : ℝ) := by
  by_cases h0 : Nat.log t τ = 0
  · rw [h0, Nat.cast_zero]
    rcases eq_or_ne τ 0 with rfl | hτ
    · simp
    · have h1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hτ
      have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (show 1 < B by omega)
      have := Real.logb_nonneg hB1 h1
      linarith
  · have hτ0 : τ ≠ 0 := by
      rintro rfl
      simp at h0
    have hpow : t ^ Nat.log t τ ≤ τ := Nat.pow_log_le_self t hτ0
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have hpow_pos : (0 : ℝ) < ((t : ℝ) ^ Nat.log t τ) := pow_pos ht_pos _
    have hpow_le : (t : ℝ) ^ Nat.log t τ ≤ (τ : ℝ) := by exact_mod_cast hpow
    have hlog1 : (Nat.log t τ : ℝ) * Real.log (t : ℝ) ≤ Real.log (τ : ℝ) := by
      have := Real.log_le_log hpow_pos hpow_le
      rwa [Real.log_pow] at this
    have hBt2 : B ≤ t ^ 2 := by nlinarith
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
    have hlogB_le : Real.log (B : ℝ) ≤ 2 * Real.log (t : ℝ) := by
      have hle : (B : ℝ) ≤ (t : ℝ) ^ (2 : ℕ) := by exact_mod_cast hBt2
      have := Real.log_le_log hB_pos hle
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hlogB_pos : 0 < Real.log (B : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < B by omega))
    have hmul : (Nat.log t τ : ℝ) * Real.log (B : ℝ) ≤ 2 * Real.log (τ : ℝ) := by
      have hk_nn : (0 : ℝ) ≤ (Nat.log t τ : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [Real.logb]
    have hdiv : (Nat.log t τ : ℝ) ≤ (2 * Real.log (τ : ℝ)) / Real.log (B : ℝ) :=
      (le_div_iff₀ hlogB_pos).mpr hmul
    linarith [mul_div_assoc (2 : ℝ) (Real.log (τ : ℝ)) (Real.log (B : ℝ))]

/-- Real-valued base-`B` logarithmic bound for Algorithm 4 (`main.tex:835`): for any B+-tree
of minimum degree `t ≥ 2` fitting in disk pages of branching parameter `2 ≤ B ≤ 2 * t` and
holding at most `τ` keys, `bPlusSplitM` accesses at most `34 * log_B(τ) + 17` pages. -/
theorem time_bPlusSplitM_le_logb {α β : Type} [LinearOrder α] {t B : ℕ} (k : α)
    {tr : BPlusTree α β} (hwf : IsWF t tr) {τ : ℕ} (hsize : tr.size ≤ τ)
    (hB : 2 ≤ B) (hBt : B ≤ 2 * t) :
    ((bPlusSplitM t k tr).time : ℝ) ≤ 34 * Real.logb (B : ℝ) (τ : ℝ) + 17 := by
  have h1 : ((bPlusSplitM t k tr).time : ℝ) ≤ 17 * ((Nat.log t τ : ℝ) + 1) := by
    exact_mod_cast time_bPlusSplitM_le_natLog k hwf hsize
  have h2 := natLog_le_two_mul_logb (τ := τ) hwf.two_le hB hBt
  linarith

/-- Well-formed B+-tree carrier bundling a `Cslib.DataStructure.BPlusTree` together with its
`IsWF` invariant, used to state Theorem 5 via `Cslib.CostIsBigO`. -/
@[ext]
structure WFBPlusTree (α β : Type) [LinearOrder α] (t : ℕ) where
  /-- Underlying `Cslib.DataStructure.BPlusTree`. -/
  tree : BPlusTree α β
  /-- Well-formedness invariant (`Cslib.DataStructure.BPlusTree.IsWF`). -/
  wf : IsWF t tree

/-- **Theorem 5 (`main.tex:835-851`)**: Algorithm 4 (`split`) accesses $O(\log_B(\tau))$ disk
pages in the worst case on well-formed B+-trees of minimum degree `t ≥ 2` with page parameter
`2 ≤ B ≤ 2 * t`, expressed via `Cslib.CostIsBigO`. -/
theorem bPlusSplitM_costIsBigO {α β : Type} [LinearOrder α] {t B : ℕ}
    (hB : 2 ≤ B) (hBt : B ≤ 2 * t) :
    CostIsBigO atTop (fun τ : ℕ ↦ Real.logb (B : ℝ) (τ : ℝ))
      (fun p : WFBPlusTree α β t × α ↦ p.1.tree.size)
      (fun p : WFBPlusTree α β t × α ↦ (bPlusSplitM t p.2 p.1.tree).time) := by
  refine ⟨fun τ ↦ 34 * Real.logb (B : ℝ) (τ : ℝ) + 17, ?_, ?_, ?_, fun p ↦ ?_⟩
  · intro τ₁ τ₂ hle
    have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (show 1 < B by omega)
    rcases eq_or_ne τ₁ 0 with rfl | h1
    · rcases eq_or_ne τ₂ 0 with rfl | h2
      · exact le_rfl
      · have hnn : 0 ≤ Real.logb (B : ℝ) (τ₂ : ℝ) :=
          Real.logb_nonneg hB1 (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h2)
        simp only [Nat.cast_zero, Real.logb_zero]
        linarith
    · have hpos : (0 : ℝ) < (τ₁ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h1
      have hle' : (τ₁ : ℝ) ≤ (τ₂ : ℝ) := by exact_mod_cast hle
      have hlog := Real.logb_le_logb_of_le hB1 hpos hle'
      linarith
  · intro τ
    dsimp only [Pi.zero_apply]
    rcases eq_or_ne τ 0 with rfl | hτ
    · simp
    · have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (show 1 < B by omega)
      have h1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hτ
      have hnn := Real.logb_nonneg hB1 h1
      linarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨51, (eventually_ge_atTop B).mono fun τ hτ ↦ ?_⟩
    have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (show 1 < B by omega)
    have hBpos : (0 : ℝ) < (B : ℝ) := by linarith
    have h1 : (1 : ℝ) ≤ Real.logb (B : ℝ) (τ : ℝ) := by
      have hBτ : (B : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
      have hle := Real.logb_le_logb_of_le hB1 hBpos hBτ
      rwa [Real.logb_self_eq_one hB1] at hle
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    linarith
  · exact time_bPlusSplitM_le_logb p.2 p.1.wf le_rfl hB hBt

end Papers.arxiv_2306_13937
