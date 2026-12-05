module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "Generalised $T\bar{T}$-deformations of classical free particles",
   arXiv:2312.14855 (v1), https://arxiv.org/abs/2312.14855. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.Cayley
public import PaperLib.Combinatorics.LabeledTree.RootedAut
public import PaperLib.Combinatorics.LabeledTree.RootedCanonLabel
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.LabeledTree.RootedForest
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Cast.Field
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Canonical Rooted Trees, Symmetry Factors, and Cayley Sum

This module formalizes the enumeration and symmetry-factor theory of canonical unlabeled rooted
trees used in Section 5.3 and Appendix A of Doyon–Hübner–Yoshimura (`arXiv:2312.14855v1`),
under standard Lean axioms:

- `rootDegree`, `childrenList`, `countable_canonTree`
- `canonLabel_root_size`, `canonLabel_size_eq_natCard_subtreeVerts`
- `canonTreesOfSize`, `mem_canonTreesOfSize_iff`
- `repTree`, `isTree_repTree`, `canonLabel_repTree`
- `symFactor`, `symFactor_pos`, `natCard_rootedAutSubgroup_eq_symFactor`
- `sum_inv_symFactor_eq_cayley` (`\eqref{eq:countingtrees}`)

## Source correspondence

- `main.tex`, Section 5.3, lines 1209–1230.

## Formalization notes

None.
-/

public section

open scoped BigOperators Nat
open SimpleGraph

namespace Papers.arxiv_2312_14855

section CanonicalTrees

/-- Root degree (number of children of the root) of a canonical tree `CanonTree.node cs`. -/
@[expose] def rootDegree : CanonTree → ℕ
  | .node cs => cs.length

/-- List of root-child canonical subtrees of `CanonTree.node cs`. -/
@[expose] def childrenList : CanonTree → List CanonTree
  | .node cs => cs

@[simp] theorem rootDegree_node (cs : List CanonTree) :
    rootDegree (.node cs) = cs.length := rfl

@[simp] theorem childrenList_node (cs : List CanonTree) :
    childrenList (.node cs) = cs := rfl

private lemma list_size_sum_lt_of_mem {c : CanonTree} {cs : List CanonTree} (hc : c ∈ cs) :
    c.size < (CanonTree.node cs).size := by
  rw [CanonTree.size_node]
  have hle : c.size ≤ (cs.map CanonTree.size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hc)
  omega

private def canonEncode : CanonTree → List ℕ
  | .node cs => cs.length :: (cs.attach.map fun c ↦ canonEncode c.1).flatten
termination_by t => t.size
decreasing_by exact list_size_sum_lt_of_mem c.2

private lemma canonEncode_node (cs : List CanonTree) :
    canonEncode (.node cs) = cs.length :: (cs.map canonEncode).flatten := by
  rw [canonEncode]
  congr 2
  rw [List.map_attach_eq_pmap, List.pmap_eq_map]

private lemma canonEncode_append_inj :
    ∀ n (a b : CanonTree) (u v : List ℕ), a.size + b.size ≤ n →
      canonEncode a ++ u = canonEncode b ++ v → a = b ∧ u = v := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b u v hsz heq
    cases a with | node as => cases b with | node bs =>
    rw [canonEncode_node, canonEncode_node, List.cons_append, List.cons_append,
      List.cons.injEq] at heq
    have hlen : as.length = bs.length := heq.1
    have haux : ∀ (xs ys : List CanonTree) (u' v' : List ℕ),
        xs.length = ys.length →
        (∀ x ∈ xs, x.size < (CanonTree.node as).size) →
        (∀ y ∈ ys, y.size < (CanonTree.node bs).size) →
        (xs.map canonEncode).flatten ++ u' = (ys.map canonEncode).flatten ++ v' →
        xs = ys ∧ u' = v' := by
      intro xs ys u' v' hl hxs hys hflat
      induction xs generalizing ys with
      | nil =>
        cases ys with
        | nil => exact ⟨rfl, by simpa using hflat⟩
        | cons _ _ => simp at hl
      | cons x xs ihx =>
        cases ys with
        | nil => simp at hl
        | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
          simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hflat
          have hlt : x.size + y.size < n := by
            have := hxs x List.mem_cons_self
            have := hys y List.mem_cons_self
            omega
          obtain ⟨hxy, hrest⟩ := ih _ hlt x y _ _ le_rfl hflat
          obtain ⟨hxsys, huv⟩ := ihx ys hl
            (fun z hz ↦ hxs z (List.mem_cons_of_mem _ hz))
            (fun z hz ↦ hys z (List.mem_cons_of_mem _ hz)) hrest
          exact ⟨by subst hxy; subst hxsys; rfl, huv⟩
    obtain ⟨habs, huv⟩ := haux as bs u v hlen
      (fun _ hz ↦ list_size_sum_lt_of_mem hz) (fun _ hz ↦ list_size_sum_lt_of_mem hz) heq.2
    exact ⟨by subst habs; rfl, huv⟩

/-- Countability of canonical rooted trees `CanonTree`. -/
theorem countable_canonTree : Countable CanonTree :=
  Function.Injective.countable fun a b hab ↦
    (canonEncode_append_inj (a.size + b.size) a b [] [] le_rfl (by simpa using hab)).1

private lemma canonLabel_root_size_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r : V),
      Nat.card V ≤ n → (canonLabel T hT r r).size = Nat.card V := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ T hT r hle
    classical
    have _ := Fintype.ofFinite V
    rw [canonLabel_eq_node_sort T hT r r, CanonTree.size_node]
    have hsum_ms : ((Multiset.sort ((hT.children r r).toFinset.val.map (canonLabel T hT r))
        (· ≤ ·)).map CanonTree.size).sum =
        ∑ c : T.neighborSet r, (canonLabel T hT r c.1).size := by
      have hcoe : ((Multiset.sort ((hT.children r r).toFinset.val.map (canonLabel T hT r))
          (· ≤ ·)).map CanonTree.size : Multiset ℕ) =
          ((hT.children r r).toFinset.val.map (canonLabel T hT r)).map CanonTree.size := by
        rw [← Multiset.map_coe, Multiset.sort_eq]
      rw [← Multiset.sum_coe, hcoe, Multiset.map_map]
      have hchild : (hT.children r r).toFinset = T.neighborFinset r := by
        ext c; simp [hT.isChild_root_iff_mem_neighborSet]
      rw [hchild]
      change ∑ c ∈ T.neighborFinset r, (canonLabel T hT r c).size = _
      rw [← Finset.sum_coe_sort (T.neighborFinset r)]
      let eN : T.neighborFinset r ≃ T.neighborSet r :=
        { toFun := fun c ↦ ⟨c.1, (mem_neighborFinset T r c.1).mp c.2⟩
          invFun := fun c ↦ ⟨c.1, (mem_neighborFinset T r c.1).mpr c.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact Fintype.sum_equiv eN _ _ fun _ ↦ rfl
    rw [hsum_ms]
    have hc_eq : ∀ c : T.neighborSet r,
        (canonLabel T hT r c.1).size = Nat.card (subtreeVerts T hT r c.1) := by
      intro c
      have hlt : Nat.card (subtreeVerts T hT r c.1) < Nat.card V := by
        have hss : subtreeVerts T hT r c.1 ⊂ Set.univ :=
          ⟨Set.subset_univ _,
            fun h ↦ hT.root_notMem_subtreeVerts_neighborSet c.2 (h (Set.mem_univ r))⟩
        have h1 : Nat.card (subtreeVerts T hT r c.1) = (subtreeVerts T hT r c.1).toFinset.card := by
          rw [Nat.card_eq_fintype_card, Set.toFinset_card]
        have h2 : Nat.card V = (Set.univ : Set V).toFinset.card := by
          rw [Nat.card_eq_fintype_card]; simp
        rw [h1, h2]
        exact Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr hss)
      have hsub := ih (Nat.card (subtreeVerts T hT r c.1)) (lt_of_lt_of_le hlt hle)
        (hT.isTree_subtreeGraph r c.1) ⟨c.1, self_mem_subtreeVerts hT r c.1⟩ le_rfl
      rwa [canonLabel_subtreeGraph] at hsub
    simp_rw [hc_eq]
    have eV : V ≃ Unit ⊕ (Σ c : T.neighborSet r, subtreeVerts T hT r c.1) :=
      { toFun := fun v ↦
          if hv : v = r then Sum.inl ()
          else Sum.inr ((hT.rootChildrenSubtreeSigmaEquiv r).symm ⟨v, hv⟩)
        invFun := fun
          | Sum.inl () => r
          | Sum.inr p => ((hT.rootChildrenSubtreeSigmaEquiv r) p).1
        left_inv := fun v ↦ by
          by_cases hv : v = r
          · simp [hv]
          · simp [hv]
        right_inv := fun
          | Sum.inl () => by simp
          | Sum.inr p => by
            have hne := ((hT.rootChildrenSubtreeSigmaEquiv r) p).2
            dsimp only
            split_ifs with hv
            · exact absurd hv hne
            · have heq : (⟨((hT.rootChildrenSubtreeSigmaEquiv r) p).1, hv⟩ : {w : V // w ≠ r}) =
                  (hT.rootChildrenSubtreeSigmaEquiv r) p := Subtype.ext rfl
              change Sum.inr ((hT.rootChildrenSubtreeSigmaEquiv r).symm
                ⟨((hT.rootChildrenSubtreeSigmaEquiv r) p).1, hv⟩) = Sum.inr p
              rw [heq, Equiv.symm_apply_apply] }
    rw [Nat.card_congr eV, Nat.card_sum, Nat.card_unique, Nat.card_sigma]

/-- For any finite tree `T` rooted at `r`, `(canonLabel T hT r r).size = Nat.card V`. -/
theorem canonLabel_root_size {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) : (canonLabel T hT r r).size = Nat.card V :=
  canonLabel_root_size_aux (Nat.card V) hT r le_rfl

/-- For any vertex `v` of a finite tree `T` rooted at `r`,
`(canonLabel T hT r v).size = Nat.card (subtreeVerts T hT r v)`. -/
theorem canonLabel_size_eq_natCard_subtreeVerts {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) :
    (canonLabel T hT r v).size = Nat.card (subtreeVerts T hT r v) := by
  rw [← canonLabel_subtreeGraph T hT r v ⟨v, self_mem_subtreeVerts hT r v⟩]
  exact canonLabel_root_size (hT.isTree_subtreeGraph r v) _

private def validPaths : CanonTree → Finset (List ℕ)
  | .node cs =>
    insert [] <| (Finset.univ : Finset (Fin cs.length)).biUnion fun i ↦
      (validPaths cs[i]).image (i.1 :: ·)
termination_by τ => τ.size
decreasing_by exact list_size_sum_lt_of_mem (List.getElem_mem i.isLt)

private lemma validPaths_node (cs : List CanonTree) :
    validPaths (.node cs) =
      insert [] ((Finset.univ : Finset (Fin cs.length)).biUnion fun i ↦
        (validPaths cs[i]).image (i.1 :: ·)) := by
  rw [validPaths]

private lemma nil_mem_validPaths (τ : CanonTree) : [] ∈ validPaths τ := by
  cases τ with | node cs => rw [validPaths_node]; exact Finset.mem_insert_self _ _

private lemma sum_fin_getElem_size (cs : List CanonTree) :
    (∑ i : Fin cs.length, cs[i].size) = (cs.map CanonTree.size).sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) (fun i hi₁ hi₂ ↦ by simp)

private lemma card_validPaths (τ : CanonTree) : (validPaths τ).card = τ.size := by
  match τ with
  | .node cs =>
    rw [validPaths_node, CanonTree.size_node, Finset.card_insert_of_notMem, Nat.add_comm _ 1]
    · congr 1
      rw [Finset.card_biUnion]
      · have hcard : (fun i : Fin cs.length ↦
            ((validPaths cs[i]).image (i.1 :: ·)).card) = fun i ↦ cs[i].size := by
          funext i
          rw [Finset.card_image_of_injective _ List.cons_injective]
          exact card_validPaths cs[i]
        simp_rw [hcard]
        exact sum_fin_getElem_size cs
      · intro i _ j _ hij
        refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
        rcases Finset.mem_image.mp hp1 with ⟨q₁, -, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨q₂, -, hq⟩
        exact hij (Fin.ext (List.cons.inj hq).1.symm)
    · simp
termination_by τ.size
decreasing_by exact list_size_sum_lt_of_mem (List.getElem_mem i.isLt)

private lemma dropLast_mem_validPaths :
    ∀ n (τ : CanonTree) {p : List ℕ},
      τ.size ≤ n → p ∈ validPaths τ → p.dropLast ∈ validPaths τ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro τ p hsz hp
    cases τ with | node cs =>
    rw [validPaths_node, Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact nil_mem_validPaths _
    · rcases Finset.mem_biUnion.mp hp with ⟨i, -, hpi⟩
      rcases Finset.mem_image.mp hpi with ⟨q, hq, rfl⟩
      cases q with
      | nil => exact nil_mem_validPaths _
      | cons a as =>
        have hlt : cs[i].size < n :=
          lt_of_lt_of_le (list_size_sum_lt_of_mem (List.getElem_mem i.isLt)) hsz
        have hdrop := ih _ hlt cs[i] le_rfl hq
        rw [validPaths_node]
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨(a :: as).dropLast, hdrop, by simp [List.dropLast]⟩⟩)

private def pathParent (τ : CanonTree) (p : validPaths τ) : validPaths τ :=
  ⟨p.1.dropLast, dropLast_mem_validPaths τ.size τ le_rfl p.2⟩

private def pathTree (τ : CanonTree) : SimpleGraph (validPaths τ) :=
  graphOfParentMap (pathParent τ)

private lemma iterate_dropLast_length (l : List ℕ) (k : ℕ) :
    (List.dropLast^[k] l).length = l.length - k := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, List.length_dropLast]
    omega

private lemma isTree_pathTree (τ : CanonTree) : (pathTree τ).IsTree := by
  let root : validPaths τ := ⟨[], nil_mem_validPaths τ⟩
  refine isTree_graphOfParentMap (r := root) (Subtype.ext rfl) fun p ↦ ⟨p.1.length, ?_⟩
  apply Subtype.ext
  have hval : ∀ k (q : validPaths τ), ((pathParent τ)^[k] q).1 = List.dropLast^[k] q.1 := by
    intro k q
    induction k generalizing q with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, ih]
      rfl
  rw [hval]
  exact List.length_eq_zero_iff.mp (by rw [iterate_dropLast_length, Nat.sub_self])

private lemma pathTree_adj_iff {τ : CanonTree} (p q : validPaths τ) :
    (pathTree τ).Adj p q ↔ p ≠ q ∧ (p.1.dropLast = q.1 ∨ q.1.dropLast = p.1) := by
  rw [pathTree, graphOfParentMap_adj]
  simp only [pathParent, ne_eq, Subtype.ext_iff]

private lemma path_dropLast_isPath {τ : CanonTree} :
    ∀ k (p : validPaths τ), p.1.length ≤ k →
      ∃ w : (pathTree τ).Walk ⟨[], nil_mem_validPaths τ⟩ p, w.IsPath ∧
        ∀ q ∈ w.support, q.1 <:+: p.1 ∧ (q.1 = [] ∨ p.1.head? = q.1.head?) := by
  intro k
  induction k with
  | zero =>
    intro p hp
    have hnil : p = ⟨[], nil_mem_validPaths τ⟩ :=
      Subtype.ext (List.length_eq_zero_iff.mp (by omega))
    subst hnil
    exact ⟨.nil, Walk.IsPath.nil, fun q hq ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hq
      subst hq; exact ⟨List.infix_refl _, Or.inl rfl⟩⟩
  | succ k ih =>
    intro p hp
    rcases Nat.eq_zero_or_pos p.1.length with h0 | hpos
    · have hnil : p = ⟨[], nil_mem_validPaths τ⟩ := Subtype.ext (List.length_eq_zero_iff.mp h0)
      subst hnil
      exact ⟨.nil, Walk.IsPath.nil, fun q hq ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hq
        subst hq; exact ⟨List.infix_refl _, Or.inl rfl⟩⟩
    · have hlen_par : (pathParent τ p).1.length ≤ k := by
        simp only [pathParent, List.length_dropLast]; omega
      obtain ⟨w, hw_path, hw_supp⟩ := ih (pathParent τ p) hlen_par
      have hadj : (pathTree τ).Adj (pathParent τ p) p := by
        rw [pathTree_adj_iff]
        refine ⟨fun heq ↦ ?_, Or.inr rfl⟩
        have hl := congrArg (fun x : validPaths τ ↦ x.1.length) heq
        simp only [pathParent, List.length_dropLast] at hl
        omega
      let w' := w.concat hadj
      have hnot : p ∉ w.support := fun hm ↦ by
        have hlen := (hw_supp p hm).1.length_le
        simp only [pathParent, List.length_dropLast] at hlen
        omega
      refine ⟨w', hw_path.concat hnot hadj, fun q hq ↦ ?_⟩
      rw [Walk.support_concat] at hq
      rcases List.mem_append.mp hq with hqw | hqp
      · obtain ⟨hinf, hhd⟩ := hw_supp q hqw
        refine ⟨hinf.trans (List.dropLast_prefix p.1).isInfix, ?_⟩
        rcases hhd with h0 | heq
        · exact Or.inl h0
        · rcases hp1 : p.1 with _ | ⟨a, as⟩
          · simp [hp1] at hpos
          · rcases as with _ | ⟨b, bs⟩
            · simp only [pathParent, hp1, List.dropLast] at heq
              exact Or.inl (List.head?_eq_none_iff.mp heq.symm)
            · right
              simp only [pathParent, hp1, List.dropLast_cons_cons, List.head?_cons] at heq
              simpa [hp1] using heq
      · rw [List.mem_singleton.mp hqp]
        exact ⟨List.infix_refl _, Or.inr rfl⟩

private lemma cons_dropLast_eq_iff (a : ℕ) (l₁ l₂ : List ℕ) :
    (a :: l₁).dropLast = a :: l₂ ↔ l₁.dropLast = l₂ ∧ l₁ ≠ [] := by
  cases l₁ with
  | nil => simp [List.dropLast]
  | cons x xs => simp [List.dropLast]

private lemma canonLabel_pathTree_eq :
    ∀ n (τ : CanonTree), τ.size ≤ n → τ.IsCanon →
      canonLabel (pathTree τ) (isTree_pathTree τ)
        ⟨[], nil_mem_validPaths τ⟩ ⟨[], nil_mem_validPaths τ⟩ = τ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro τ hsz hτ
    classical
    cases τ with | node cs =>
    rw [CanonTree.isCanon_node] at hτ
    let T := pathTree (.node cs)
    let hT := isTree_pathTree (.node cs)
    let r : validPaths (.node cs) := ⟨[], nil_mem_validPaths (.node cs)⟩
    have hchild_eq : (hT.children r r).toFinset = T.neighborFinset r := by
      ext c
      rw [Set.mem_toFinset, mem_neighborFinset]
      exact (isTree_pathTree (.node cs)).isChild_root_iff_mem_neighborSet
    have hmem_i : ∀ i : Fin cs.length, [i.1] ∈ validPaths (.node cs) := fun i ↦ by
      rw [validPaths_node]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨[], nil_mem_validPaths cs[i], rfl⟩⟩)
    let cOf (i : Fin cs.length) : validPaths (.node cs) := ⟨[i.1], hmem_i i⟩
    have hlab_i : ∀ i : Fin cs.length, canonLabel T hT r (cOf i) = cs[i] := fun i ↦ by
      let S : Set (validPaths (.node cs)) := {p | ∃ q ∈ validPaths cs[i], p.1 = i.1 :: q}
      have hsub_eq : subtreeVerts T hT r (cOf i) = S := by
        ext p
        rw [mem_subtreeVerts_iff]
        obtain ⟨w, hw_path, hw_supp⟩ := path_dropLast_isPath p.1.length p le_rfl
        rw [← hT.uniquePath_eq_of_isPath hw_path]
        constructor
        · intro hm
          obtain ⟨_, hhd⟩ := hw_supp (cOf i) hm
          have hhead : p.1.head? = some i.1 := by
            rcases hhd with h0 | h1
            · simp [cOf] at h0
            · simpa [cOf] using h1
          have hp_mem : p.1 ∈ insert [] ((Finset.univ : Finset (Fin cs.length)).biUnion
              fun j ↦ (validPaths cs[j]).image (j.1 :: ·)) := by
            simpa only [← validPaths_node] using p.2
          rw [Finset.mem_insert] at hp_mem
          rcases hp_mem with hp0 | hp1
          · simp [hp0] at hhead
          · rcases Finset.mem_biUnion.mp hp1 with ⟨j, -, hj⟩
            rcases Finset.mem_image.mp hj with ⟨q, hq, hqj⟩
            have hj_eq : j = i :=
              Fin.ext (Option.some.inj (by simpa [← hqj] using hhead))
            subst hj_eq
            exact ⟨q, hq, hqj.symm⟩
        · rintro ⟨q, hq, hqp⟩
          have hmem_aux : ∀ k (l : validPaths (.node cs)), l.1.length = k →
              l.1.head? = some i.1 → cOf i ∈ (hT.uniquePath r l).support := by
            intro k
            induction k with
            | zero => intro l hl hh; cases hl' : l.1 <;> simp_all
            | succ k ihk =>
              intro l hl hh
              rcases Nat.eq_zero_or_pos k with rfl | hk
              · have hl1 : l = cOf i := Subtype.ext (by
                  rcases hl' : l.1 with _ | ⟨a, as⟩ <;> simp_all [cOf])
                subst hl1
                exact Walk.end_mem_support _
              · have hpar_len : (pathParent (.node cs) l).1.length = k := by
                  simp [pathParent, List.length_dropLast, hl]
                have hpar_hd : (pathParent (.node cs) l).1.head? = some i.1 := by
                  rcases hl' : l.1 with _ | ⟨a, as⟩
                  · simp [hl'] at hl
                  · rcases as with _ | ⟨b, bs⟩
                    · simp [hl'] at hl; omega
                    · simpa [pathParent, List.dropLast, hl'] using hh
                have hadj : T.Adj (pathParent (.node cs) l) l := by
                  rw [pathTree_adj_iff]
                  refine ⟨fun heq ↦ ?_, Or.inr rfl⟩
                  have := congrArg (fun x : validPaths (.node cs) ↦ x.1.length) heq
                  simp [pathParent, List.length_dropLast, hl] at this
                have hnot : l ∉ (hT.uniquePath r (pathParent (.node cs) l)).support := fun hm ↦ by
                  obtain ⟨w0, hw0p, hw0s⟩ :=
                    path_dropLast_isPath _ (pathParent (.node cs) l) le_rfl
                  rw [← hT.uniquePath_eq_of_isPath hw0p] at hm
                  have hle := (hw0s l hm).1.length_le
                  simp only [pathParent, List.length_dropLast] at hle
                  omega
                have hp_is : ((hT.uniquePath r (pathParent (.node cs) l)).concat hadj).IsPath :=
                  (hT.uniquePath_isPath r (pathParent (.node cs) l)).concat hnot hadj
                rw [← hT.uniquePath_eq_of_isPath hp_is, Walk.support_concat]
                exact List.mem_append_left _ (ihk _ hpar_len hpar_hd)
          rw [hT.uniquePath_eq_of_isPath hw_path]
          exact hmem_aux p.1.length p rfl (by simp [hqp])
      let mkin : validPaths cs[i] → subtreeVerts T hT r (cOf i) := fun q ↦
        ⟨⟨i.1 :: q.1, by
            rw [validPaths_node]
            exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨q.1, q.2, rfl⟩⟩)⟩,
          by rw [hsub_eq]; exact ⟨q.1, q.2, rfl⟩⟩
      let iso : RootedTreeIso (pathTree cs[i]) ⟨[], nil_mem_validPaths cs[i]⟩
          (subtreeGraph T hT r (cOf i)) ⟨cOf i, self_mem_subtreeVerts hT r (cOf i)⟩ :=
        ⟨{ toFun := mkin
           invFun := fun p ↦ ⟨p.1.1.tail, by
             have hS : p.1 ∈ S := hsub_eq ▸ p.2
             rcases hS with ⟨q, hq, hqp⟩
             simpa [hqp] using hq⟩
           left_inv := fun q ↦ Subtype.ext rfl
           right_inv := fun p ↦ Subtype.ext (Subtype.ext (by
             have hS : p.1 ∈ S := hsub_eq ▸ p.2
             rcases hS with ⟨q, hq, hqp⟩
             simp [mkin, hqp]))
           map_rel_iff' := fun {q₁ q₂} ↦ by
             change T.Adj (mkin q₁).1 (mkin q₂).1 ↔ (pathTree cs[i]).Adj q₁ q₂
             simp only [T, pathTree_adj_iff, ne_eq, Subtype.ext_iff, mkin]
             rcases q₁ with ⟨l₁, hl₁⟩; rcases q₂ with ⟨l₂, hl₂⟩
             dsimp only
             constructor
             · rintro ⟨hne, h | h⟩
               · refine ⟨fun h' ↦ hne (congrArg (i.1 :: ·) h'), Or.inl ?_⟩
                 rcases l₁ with _ | ⟨a, as⟩
                 · cases l₂ <;> simp_all
                 · exact ((cons_dropLast_eq_iff i.1 (a :: as) l₂).mp h).1
               · refine ⟨fun h' ↦ hne (congrArg (i.1 :: ·) h'), Or.inr ?_⟩
                 rcases l₂ with _ | ⟨b, bs⟩
                 · cases l₁ <;> simp_all
                 · exact ((cons_dropLast_eq_iff i.1 (b :: bs) l₁).mp h).1
             · rintro ⟨hne, h | h⟩
               · refine ⟨fun h' ↦ hne (List.cons.inj h').2, Or.inl ?_⟩
                 cases l₁ with
                 | nil => exfalso; exact hne (by simpa [List.dropLast] using h)
                 | cons a as => simpa [List.dropLast] using h
               · refine ⟨fun h' ↦ hne (List.cons.inj h').2, Or.inr ?_⟩
                 cases l₂ with
                 | nil => exfalso; exact hne (by simpa [List.dropLast] using h.symm)
                 | cons b bs => simpa [List.dropLast] using h }, Subtype.ext (Subtype.ext rfl)⟩
      have hc_eq : canonLabel T hT r (cOf i) =
          canonLabel (subtreeGraph T hT r (cOf i)) (hT.isTree_subtreeGraph r (cOf i))
            ⟨cOf i, self_mem_subtreeVerts hT r (cOf i)⟩
            ⟨cOf i, self_mem_subtreeVerts hT r (cOf i)⟩ :=
        (canonLabel_subtreeGraph T hT r (cOf i) ⟨cOf i, self_mem_subtreeVerts hT r (cOf i)⟩).symm
      rw [hc_eq, ((canonLabel_eq_iff_nonempty_rootedTreeIso (hT.isTree_subtreeGraph r (cOf i))
        (isTree_pathTree cs[i])).mpr ⟨iso.symm⟩)]
      exact ih cs[i].size
        (lt_of_lt_of_le (list_size_sum_lt_of_mem (List.getElem_mem i.isLt)) hsz)
        cs[i] le_rfl (hτ.2 cs[i] (List.getElem_mem i.isLt))
    rw [canonLabel_eq_node_sort T hT r r]
    congr 1
    have hc_len_one : ∀ c : T.neighborFinset r, c.1.1.length = 1 := fun c ↦ by
      have hc := (mem_neighborFinset T r c.1).mp c.2
      rw [pathTree_adj_iff] at hc
      rcases hc.2 with h1 | h2
      · simp only [r, List.dropLast_nil] at h1
        exact absurd (Subtype.ext h1) hc.1
      · have h2' : c.1.1.dropLast = [] := h2
        cases h0 : c.1.1 with
        | nil => exact absurd (Subtype.ext h0.symm) hc.1
        | cons _ as =>
          cases as with
          | nil => simp
          | cons _ _ => simp [h0] at h2'
    let eN : Fin cs.length ≃ T.neighborFinset r :=
      { toFun := fun i ↦ ⟨cOf i, (mem_neighborFinset T r _).mpr <| by
          rw [pathTree_adj_iff]
          exact ⟨by simp [cOf, r], Or.inr rfl⟩⟩
        invFun := fun c ↦
          have hc1 := hc_len_one c
          let k := c.1.1[0]'(by rw [hc1]; decide)
          have hck : c.1.1 = [k] := List.length_eq_one_iff.mp hc1 |>.elim fun x hx ↦ by
            have hx0 : k = x := by simp [k, hx]
            rw [hx, hx0]
          have hk_mem : ∃ i : Fin cs.length, k = i.1 := by
            have hmem : c.1.1 ∈ insert [] ((Finset.univ : Finset (Fin cs.length)).biUnion
                fun j ↦ (validPaths cs[j]).image (j.1 :: ·)) := by
              simpa only [← validPaths_node] using c.1.2
            rw [hck, Finset.mem_insert] at hmem
            rcases hmem with hn | hbi
            · simp at hn
            · rcases Finset.mem_biUnion.mp hbi with ⟨j, -, hj⟩
              rcases Finset.mem_image.mp hj with ⟨q, -, hqj⟩
              exact ⟨j, (List.cons.inj hqj).1.symm⟩
          ⟨k, by obtain ⟨j, hj⟩ := hk_mem; exact hj ▸ j.isLt⟩
        left_inv := fun i ↦ Fin.ext (by simp [cOf])
        right_inv := fun c ↦ by
          apply Subtype.ext; apply Subtype.ext
          have hc1 := hc_len_one c
          obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hc1
          simp [cOf, hx] }
    have hfin_eq : (Finset.univ : Finset (Fin cs.length)).map
        ⟨fun i ↦ (eN i).1, fun i j h ↦ eN.injective (Subtype.ext h)⟩ = T.neighborFinset r := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eN i).2, fun hx ↦ ⟨eN.symm ⟨x, hx⟩, congrArg Subtype.val
        (eN.apply_symm_apply ⟨x, hx⟩)⟩⟩
    have hms : ((hT.children r r).toFinset.val.map (canonLabel T hT r)) =
        (cs : Multiset CanonTree) := by
      rw [hchild_eq, ← hfin_eq, Finset.map_val, Multiset.map_map]
      change (Finset.univ : Finset (Fin cs.length)).val.map
          (fun i ↦ canonLabel T hT r (eN i).1) = (cs : Multiset CanonTree)
      have hcongr : (Finset.univ : Finset (Fin cs.length)).val.map
          (fun i ↦ canonLabel T hT r (eN i).1) =
          (Finset.univ : Finset (Fin cs.length)).val.map (fun i ↦ cs[i]) := by
        congr 1; funext i; exact hlab_i i
      have hlist : (Finset.univ : Finset (Fin cs.length)).val.map (fun i ↦ cs[i]) =
          (cs : Multiset CanonTree) := by
        rw [show (Finset.univ : Finset (Fin cs.length)).val =
          ((List.finRange cs.length : List (Fin cs.length)) : Multiset (Fin cs.length)) from by
            simp [Fin.univ_def], Multiset.map_coe (fun i : Fin cs.length ↦ cs[i])
          (List.finRange cs.length)]
        congr 1
        exact List.ext_getElem (by simp) (fun i _ _ ↦ by simp)
      rw [hcongr, hlist]
    rw [hms]
    have hsort := Multiset.coe_eq_coe.mp (Multiset.sort_eq (cs : Multiset CanonTree) (· ≤ ·))
    exact hsort.eq_of_pairwise' (Multiset.pairwise_sort _ _) hτ.1

/-- Finset of all canonical unlabeled rooted trees on `n` vertices (`∅` when `n = 0`). -/
noncomputable def canonTreesOfSize (n : ℕ) : Finset CanonTree :=
  if hn : 0 < n then
    let _ : Fintype {T : SimpleGraph (Fin n) // T.IsTree} := Fintype.ofFinite _
    Finset.univ.image fun T : {T : SimpleGraph (Fin n) // T.IsTree} ↦
      canonLabel T.1 T.2 ⟨0, hn⟩ ⟨0, hn⟩
  else ∅

/-- Every tree in `canonTreesOfSize n` has `size = n`. -/
theorem mem_canonTreesOfSize_size {n : ℕ} {τ : CanonTree} (hτ : τ ∈ canonTreesOfSize n) :
    τ.size = n := by
  by_cases hn : 0 < n
  · simp only [canonTreesOfSize, hn, ↓reduceDIte, Finset.mem_image, Finset.mem_univ,
      true_and] at hτ
    rcases hτ with ⟨T, rfl⟩
    rw [canonLabel_root_size, Nat.card_fin]
  · simp only [canonTreesOfSize, hn, ↓reduceDIte, Finset.notMem_empty] at hτ

/-- Every tree in `canonTreesOfSize n` satisfies `CanonTree.IsCanon`. -/
theorem isCanon_of_mem_canonTreesOfSize {n : ℕ} {τ : CanonTree}
    (hτ : τ ∈ canonTreesOfSize n) : τ.IsCanon := by
  by_cases hn : 0 < n
  · simp only [canonTreesOfSize, hn, ↓reduceDIte, Finset.mem_image, Finset.mem_univ,
      true_and] at hτ
    rcases hτ with ⟨T, rfl⟩
    exact isCanon_canonLabel T.1 T.2 ⟨0, hn⟩ ⟨0, hn⟩
  · simp only [canonTreesOfSize, hn, ↓reduceDIte, Finset.notMem_empty] at hτ

/-- Every rooted finite nonempty tree `(T, r)` has its canonical label in
`canonTreesOfSize (Fintype.card V)`. -/
theorem canonLabel_mem_canonTreesOfSize {V : Type*} [Fintype V] [Nonempty V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    canonLabel T hT r r ∈ canonTreesOfSize (Fintype.card V) := by
  classical
  have hn : 0 < Fintype.card V := Fintype.card_pos
  simp only [canonTreesOfSize, hn, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
  let e0 := Fintype.equivFin V
  let e : V ≃ Fin (Fintype.card V) := e0.trans (Equiv.swap (e0 r) ⟨0, hn⟩)
  let T' : SimpleGraph (Fin (Fintype.card V)) := T.comap e.symm
  let iso : T ≃g T' := { toEquiv := e, map_rel_iff' := by simp [T'] }
  have hT' : T'.IsTree := (SimpleGraph.Iso.isTree_iff iso).mp hT
  have her : iso r = ⟨0, hn⟩ := by
    change Equiv.swap (e0 r) ⟨0, hn⟩ (e0 r) = ⟨0, hn⟩
    exact Equiv.swap_apply_left _ _
  exact ⟨⟨T', hT'⟩,
    ((canonLabel_eq_iff_nonempty_rootedTreeIso hT hT').mpr ⟨⟨iso, her⟩⟩).symm⟩

/-- Characterization of `canonTreesOfSize n`:
`τ ∈ canonTreesOfSize n ↔ 0 < n ∧ τ.IsCanon ∧ τ.size = n`. -/
theorem mem_canonTreesOfSize_iff {n : ℕ} {τ : CanonTree} :
    τ ∈ canonTreesOfSize n ↔ 0 < n ∧ τ.IsCanon ∧ τ.size = n := by
  refine ⟨fun h ↦ ⟨?_, isCanon_of_mem_canonTreesOfSize h, mem_canonTreesOfSize_size h⟩,
    fun ⟨_, hcanon, hsz⟩ ↦ ?_⟩
  · by_contra h0; simp only [canonTreesOfSize, h0, ↓reduceDIte, Finset.notMem_empty] at h
  · have _ : Nonempty (validPaths τ) := ⟨⟨[], nil_mem_validPaths τ⟩⟩
    have hmem := canonLabel_mem_canonTreesOfSize (isTree_pathTree τ)
      ⟨[], nil_mem_validPaths τ⟩
    rwa [canonLabel_pathTree_eq τ.size τ le_rfl hcanon, Fintype.card_coe,
      card_validPaths, hsz] at hmem

private noncomputable def validPathsEquivFin (τ : CanonTree) : validPaths τ ≃ Fin τ.size :=
  let e0 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_validPaths])
  e0.trans (Equiv.swap (e0 ⟨[], nil_mem_validPaths τ⟩) ⟨0, τ.size_pos⟩)

/-- Canonical labeled tree representative on `Fin τ.size` for any `τ : CanonTree`
(with root `0`). -/
noncomputable def repTree (τ : CanonTree) : SimpleGraph (Fin τ.size) :=
  (pathTree τ).comap (validPathsEquivFin τ).symm

/-- `repTree τ` is a tree on `Fin τ.size`. -/
theorem isTree_repTree (τ : CanonTree) : (repTree τ).IsTree := by
  let iso : pathTree τ ≃g repTree τ :=
    { toEquiv := validPathsEquivFin τ, map_rel_iff' := by simp [repTree] }
  exact (SimpleGraph.Iso.isTree_iff iso).mp (isTree_pathTree τ)

/-- For any canonical tree `τ` (`τ.IsCanon`), the canonical label of `repTree τ` rooted at `0`
equals `τ`. -/
theorem canonLabel_repTree {τ : CanonTree} (hτ : τ.IsCanon) :
    canonLabel (repTree τ) (isTree_repTree τ) ⟨0, τ.size_pos⟩ ⟨0, τ.size_pos⟩ = τ := by
  let e := validPathsEquivFin τ
  let iso : RootedTreeIso (pathTree τ) ⟨[], nil_mem_validPaths τ⟩ (repTree τ) ⟨0, τ.size_pos⟩ :=
    ⟨{ toEquiv := e, map_rel_iff' := by simp [repTree, e] }, by simp [e, validPathsEquivFin]⟩
  rw [← (canonLabel_eq_iff_nonempty_rootedTreeIso (isTree_pathTree τ)
    (isTree_repTree τ)).mpr ⟨iso⟩, canonLabel_pathTree_eq τ.size τ le_rfl hτ]

/-- Internal rooted symmetry factor `S_τ = |Aut(repTree τ, 0)|`. -/
noncomputable def symFactor (τ : CanonTree) : ℕ :=
  Nat.card (rootedAutSubgroup (repTree τ) ⟨0, τ.size_pos⟩)

/-- Every canonical tree has strictly positive symmetry factor. -/
theorem symFactor_pos (τ : CanonTree) : 0 < symFactor τ := by
  rw [symFactor, Nat.card_pos_iff]
  refine ⟨⟨1⟩, ?_⟩
  have _ : Finite (repTree τ ≃g repTree τ) :=
    Finite.of_injective (fun f : repTree τ ≃g repTree τ ↦ (f : Fin τ.size → Fin τ.size))
      DFunLike.coe_injective
  exact Subtype.finite

/-- For any finite rooted tree `(T, r)`, `Nat.card (rootedAutSubgroup T r)` equals
`symFactor (canonLabel T hT r r)`. -/
theorem natCard_rootedAutSubgroup_eq_symFactor {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    Nat.card (rootedAutSubgroup T r) = symFactor (canonLabel T hT r r) := by
  let τ := canonLabel T hT r r
  have hcanon : canonLabel T hT r r =
      canonLabel (repTree τ) (isTree_repTree τ) ⟨0, τ.size_pos⟩ ⟨0, τ.size_pos⟩ :=
    (canonLabel_repTree (isCanon_canonLabel T hT r r)).symm
  obtain ⟨f⟩ := (canonLabel_eq_iff_nonempty_rootedTreeIso hT (isTree_repTree τ)).mp hcanon
  let e : rootedAutSubgroup T r ≃ rootedAutSubgroup (repTree τ) ⟨0, τ.size_pos⟩ :=
    { toFun := fun ψ ↦
        ⟨(f.1.symm.trans ψ.1).trans f.1, by
          change f.1 (ψ.1 (f.1.symm ⟨0, τ.size_pos⟩)) = ⟨0, τ.size_pos⟩
          rw [f.1.symm_apply_eq.mpr f.2.symm, ψ.2, f.2]⟩
      invFun := fun ψ ↦
        ⟨(f.1.trans ψ.1).trans f.1.symm, by
          change f.1.symm (ψ.1 (f.1 r)) = r
          rw [f.2, ψ.2, f.1.symm_apply_eq.mpr f.2.symm]⟩
      left_inv := fun ψ ↦ rootedAutSubgroup_ext fun v ↦ by
        change f.1.symm (f.1 (ψ.1 (f.1.symm (f.1 v)))) = ψ.1 v
        simp only [RelIso.symm_apply_apply]
      right_inv := fun ψ ↦ rootedAutSubgroup_ext fun v ↦ by
        change f.1 (f.1.symm (ψ.1 (f.1 (f.1.symm v)))) = ψ.1 v
        simp only [RelIso.apply_symm_apply] }
  exact Nat.card_congr e

/-- Multiplicative wreath decomposition of `symFactor` for a canonical tree
`CanonTree.node cs`: `S_{node cs} = (∏ c ∈ cs, S_c) * ∏ s ∈ cs.toFinset, (count s cs)!`. -/
theorem symFactor_node {cs : List CanonTree} (hcs : (CanonTree.node cs).IsCanon) :
    symFactor (.node cs) =
      (cs.map symFactor).prod * ∏ s ∈ cs.toFinset, ((cs : Multiset CanonTree).count s)! := by
  classical
  let T := repTree (.node cs)
  let hT := isTree_repTree (.node cs)
  let r : Fin (CanonTree.node cs).size := ⟨0, (CanonTree.node cs).size_pos⟩
  have hcanon : canonLabel T hT r r = .node cs := canonLabel_repTree hcs
  have hchild : (hT.children r r).toFinset = T.neighborFinset r := by
    ext c
    rw [Set.mem_toFinset, mem_neighborFinset]
    exact (isTree_repTree (.node cs)).isChild_root_iff_mem_neighborSet
  have hms : (T.neighborFinset r).val.map (canonLabel T hT r) = (cs : Multiset CanonTree) := by
    have hsort_eq : Multiset.sort ((hT.children r r).toFinset.val.map (canonLabel T hT r))
        (· ≤ ·) = cs := by
      have h0 := hcanon
      rw [canonLabel_eq_node_sort T hT r r] at h0
      exact CanonTree.node.inj h0
    have hcoe := Multiset.sort_eq ((hT.children r r).toFinset.val.map (canonLabel T hT r)) (· ≤ ·)
    rw [hsort_eq, hchild] at hcoe
    exact hcoe.symm
  rw [symFactor, natCard_rootedAutSubgroup_eq hT r]
  congr 1
  · have hsub : ∀ c : T.neighborSet r,
        Nat.card (rootedAutSubgroup (subtreeGraph T hT r c.1)
          ⟨c.1, self_mem_subtreeVerts hT r c.1⟩) = symFactor (canonLabel T hT r c.1) := by
      intro c
      have _ : Nonempty (subtreeVerts T hT r c.1) := ⟨⟨c.1, self_mem_subtreeVerts hT r c.1⟩⟩
      rw [natCard_rootedAutSubgroup_eq_symFactor (hT.isTree_subtreeGraph r c.1)
        ⟨c.1, self_mem_subtreeVerts hT r c.1⟩, canonLabel_subtreeGraph]
    rw [Fintype.prod_congr _ _ hsub]
    let eN : T.neighborSet r ≃ T.neighborFinset r :=
      { toFun := fun c ↦ ⟨c.1, (mem_neighborFinset T r c.1).mpr c.2⟩
        invFun := fun c ↦ ⟨c.1, (mem_neighborFinset T r c.1).mp c.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.prod_equiv eN (fun c : T.neighborSet r ↦ symFactor (canonLabel T hT r c.1))
      (fun c : T.neighborFinset r ↦ symFactor (canonLabel T hT r c.1)) (fun _ ↦ rfl),
      Finset.prod_coe_sort (T.neighborFinset r) (fun c ↦ symFactor (canonLabel T hT r c))]
    change ((T.neighborFinset r).val.map (symFactor ∘ canonLabel T hT r)).prod = _
    rw [← Multiset.map_map, hms, Multiset.map_coe, Multiset.prod_coe]
  · have himg : (T.neighborFinset r).image (canonLabel T hT r) = cs.toFinset := by
      ext s
      simp only [Finset.mem_image, List.mem_toFinset]
      rw [← Multiset.mem_coe, ← hms, Multiset.mem_map]
      exact ⟨fun ⟨c, hc, hcs'⟩ ↦ ⟨c, Finset.mem_val.mpr hc, hcs'⟩,
        fun ⟨c, hc, hcs'⟩ ↦ ⟨c, Finset.mem_val.mp hc, hcs'⟩⟩
    rw [himg]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    congr 1
    rw [← hms, Multiset.count_map, Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun _ _ ↦ eq_comm

/-- Every canonical tree `τ` of size `N` has `(N - 1)! / symFactor τ` labeled realizations on
`Fin N` with canonical label `τ` at root `r₀`. -/
theorem card_trees_with_canonLabel {N : ℕ} (r₀ : Fin N)
    {τ : CanonTree} (hτ : τ ∈ canonTreesOfSize N) :
    symFactor τ ∣ (N - 1)! ∧
      Nat.card {T : {T : SimpleGraph (Fin N) // T.IsTree} //
        canonLabel T.1 T.2 r₀ r₀ = τ} = (N - 1)! / symFactor τ := by
  classical
  let G := Equiv.Perm {i : Fin N // i ≠ r₀}
  let ι : G →* Equiv.Perm (Fin N) :=
    { toFun := Equiv.Perm.ofSubtype
      map_one' := by ext i; by_cases hi : i = r₀ <;> simp [hi, Equiv.Perm.ofSubtype]
      map_mul' := fun σ₁ σ₂ ↦ by
        ext i
        by_cases hi : i = r₀
        · subst hi; simp [Equiv.Perm.ofSubtype_apply_of_not_mem]
        · simp [Equiv.Perm.ofSubtype_apply_of_mem, hi] }
  let X := {T : SimpleGraph (Fin N) // T.IsTree}
  let act : MulAction G X :=
    { smul := fun σ T ↦ ⟨T.1.comap (ι σ).symm,
        (SimpleGraph.Iso.isTree_iff
          ({ toEquiv := ι σ, map_rel_iff' := by simp } : T.1 ≃g T.1.comap (ι σ).symm)).mp T.2⟩
      one_smul := fun T ↦ Subtype.ext <| by
        ext a b; change T.1.Adj ((ι 1).symm a) ((ι 1).symm b) ↔ T.1.Adj a b; rw [map_one]; rfl
      mul_smul := fun σ₁ σ₂ T ↦ Subtype.ext <| by
        ext a b
        change T.1.Adj ((ι (σ₁ * σ₂))⁻¹ a) ((ι (σ₁ * σ₂))⁻¹ b) ↔
          T.1.Adj ((ι σ₂)⁻¹ ((ι σ₁)⁻¹ a)) ((ι σ₂)⁻¹ ((ι σ₁)⁻¹ b))
        rw [map_mul, mul_inv_rev]; rfl }
  let _ : MulAction G X := act
  have hex : ∃ T₀ : X, canonLabel T₀.1 T₀.2 r₀ r₀ = τ := by
    obtain ⟨_, hcanon, hsz⟩ := mem_canonTreesOfSize_iff.mp hτ
    let e := (Fin.castOrderIso hsz).toEquiv.trans
      (Equiv.swap ((Fin.castOrderIso hsz).toEquiv ⟨0, τ.size_pos⟩) r₀)
    let T₀ : SimpleGraph (Fin N) := (repTree τ).comap e.symm
    let hiso : RootedTreeIso (repTree τ) ⟨0, τ.size_pos⟩ T₀ r₀ :=
      ⟨{ toEquiv := e, map_rel_iff' := by simp [T₀] }, by simp [e]⟩
    have hT₀ : T₀.IsTree := (SimpleGraph.Iso.isTree_iff hiso.1).mp (isTree_repTree τ)
    exact ⟨⟨T₀, hT₀⟩, by
      rw [← (canonLabel_eq_iff_nonempty_rootedTreeIso (isTree_repTree τ) hT₀).mpr ⟨hiso⟩,
        canonLabel_repTree hcanon]⟩
  obtain ⟨T₀, hT₀⟩ := hex
  have horb_eq : ∀ T : X, T ∈ MulAction.orbit G T₀ ↔ canonLabel T.1 T.2 r₀ r₀ = τ := by
    intro T; constructor
    · rintro ⟨σ, rfl⟩
      have hiso : RootedTreeIso T₀.1 r₀ (σ • T₀).1 r₀ :=
        ⟨{ toEquiv := ι σ, map_rel_iff' := fun {a b} ↦ by
             change T₀.1.Adj ((ι σ).symm (ι σ a)) ((ι σ).symm (ι σ b)) ↔ T₀.1.Adj a b; simp },
          Equiv.Perm.ofSubtype_apply_of_not_mem σ (by simp)⟩
      rw [← hT₀]
      exact ((canonLabel_eq_iff_nonempty_rootedTreeIso T₀.2 (σ • T₀).2).mpr ⟨hiso⟩).symm
    · intro hT
      obtain ⟨f⟩ := (canonLabel_eq_iff_nonempty_rootedTreeIso T₀.2 T.2).mp (hT₀.trans hT.symm)
      let g : {i : Fin N // i ≠ r₀} → {i : Fin N // i ≠ r₀} :=
        fun i ↦ ⟨f.1 i.1, fun h ↦ i.2 (f.1.injective (h.trans f.2.symm))⟩
      let σ : G := Equiv.ofBijective g (Finite.injective_iff_bijective.mp fun a b h ↦
        Subtype.ext (f.1.injective (congrArg Subtype.val h)))
      have hισ : ι σ = f.1.toEquiv := by
        ext i; by_cases hi : i = r₀
        · subst hi; simp [ι, Equiv.Perm.ofSubtype_apply_of_not_mem, f.2]
        · simp [ι, Equiv.Perm.ofSubtype_apply_of_mem, hi, σ, g]
      refine ⟨σ, Subtype.ext <| by
        ext a b; change T₀.1.Adj ((ι σ).symm a) ((ι σ).symm b) ↔ T.1.Adj a b
        have hsym : (ι σ).symm = f.1.toEquiv.symm := congrArg Equiv.symm hισ
        rw [hsym]
        have hrel := (f.1.map_rel_iff (a := f.1.symm a) (b := f.1.symm b)).symm
        simp only [RelIso.apply_symm_apply] at hrel; exact hrel⟩
  have hstab_card : Fintype.card (MulAction.stabilizer G T₀) = symFactor τ := by
    let mkStab (ψ : rootedAutSubgroup T₀.1 r₀) : G :=
      Equiv.ofBijective (fun i : {i : Fin N // i ≠ r₀} ↦
          ⟨ψ.1 i.1, fun h ↦ i.2 (ψ.1.injective (h.trans ψ.2.symm))⟩)
        (Finite.injective_iff_bijective.mp fun a b h ↦
          Subtype.ext (ψ.1.injective (congrArg Subtype.val h)))
    have hmkStab : ∀ ψ i, ι (mkStab ψ) i = ψ.1 i := fun ψ i ↦ by
      by_cases hi : i = r₀
      · subst hi
        change Equiv.Perm.ofSubtype (mkStab ψ) i = ψ.1 i
        exact (Equiv.Perm.ofSubtype_apply_of_not_mem (mkStab ψ) (by simp)).trans ψ.2.symm
      · change Equiv.Perm.ofSubtype (mkStab ψ) i = ψ.1 i
        exact Equiv.Perm.ofSubtype_apply_of_mem (mkStab ψ) hi
    let eStab : MulAction.stabilizer G T₀ ≃ rootedAutSubgroup T₀.1 r₀ :=
      { toFun := fun ⟨σ, hσ⟩ ↦
          ⟨{ toEquiv := ι σ
             map_rel_iff' := fun {a b} ↦ by
               have h := congrArg (fun S : X ↦ S.1.Adj (ι σ a) (ι σ b))
                 (MulAction.mem_stabilizer_iff.mp hσ)
               change T₀.1.Adj ((ι σ).symm (ι σ a)) ((ι σ).symm (ι σ b)) =
                 T₀.1.Adj (ι σ a) (ι σ b) at h
               simp only [Equiv.symm_apply_apply] at h; exact iff_of_eq h.symm },
            Equiv.Perm.ofSubtype_apply_of_not_mem σ (by simp)⟩
        invFun := fun ψ ↦
          ⟨mkStab ψ, MulAction.mem_stabilizer_iff.mpr <| Subtype.ext <| by
            ext a b; change T₀.1.Adj ((ι (mkStab ψ)).symm a) ((ι (mkStab ψ)).symm b) ↔ T₀.1.Adj a b
            have hsym : (ι (mkStab ψ)).symm = ψ.1.toEquiv.symm :=
              congrArg Equiv.symm (Equiv.ext (hmkStab ψ))
            rw [hsym]
            have hrel := (ψ.1.map_rel_iff (a := ψ.1.symm a) (b := ψ.1.symm b)).symm
            simp only [RelIso.apply_symm_apply] at hrel; exact hrel⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext <| Equiv.ext fun x ↦ Subtype.ext <|
          Equiv.Perm.ofSubtype_apply_of_mem σ x.2
        right_inv := fun ψ ↦ rootedAutSubgroup_ext fun i ↦ hmkStab ψ i }
    have _ : Nonempty (Fin N) := ⟨r₀⟩
    rw [← Nat.card_eq_fintype_card, Nat.card_congr eStab,
      natCard_rootedAutSubgroup_eq_symFactor T₀.2 r₀, hT₀]
  have hG_card : Fintype.card G = (N - 1)! := by
    rw [Fintype.card_perm]
    congr 1
    have h1 : Fintype.card {i : Fin N // i = r₀} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨r₀, rfl⟩, fun x ↦ Subtype.ext x.2⟩
    have := Fintype.card_subtype_compl (fun i : Fin N ↦ i = r₀)
    rw [Fintype.card_fin, h1] at this
    exact this
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G T₀
  rw [hstab_card, hG_card] at hos
  have eFib : {T : X // canonLabel T.1 T.2 r₀ r₀ = τ} ≃ MulAction.orbit G T₀ :=
    { toFun := fun T ↦ ⟨T.1, (horb_eq T.1).mpr T.2⟩
      invFun := fun T ↦ ⟨T.1, (horb_eq T.1).mp T.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨⟨Fintype.card (MulAction.orbit G T₀), by rw [← hos, mul_comm]⟩, ?_⟩
  rw [Nat.card_congr eFib, Nat.card_eq_fintype_card]
  exact (Nat.eq_div_of_mul_eq_left (symFactor_pos τ).ne' hos)

/-- **Cayley Inverse-Symmetry-Factor Sum (`\eqref{eq:countingtrees}`)**: for every `N ≥ 1`,
`∑ τ ∈ canonTreesOfSize N, (1 : ℝ) / symFactor τ = (N : ℝ) ^ (N - 1) / (N ! : ℝ)`. -/
theorem sum_inv_symFactor_eq_cayley {N : ℕ} (hN : 1 ≤ N) :
    ∑ τ ∈ canonTreesOfSize N, (1 : ℝ) / symFactor τ = (N : ℝ) ^ (N - 1) / (N ! : ℝ) := by
  classical
  have hpos : 0 < N := hN
  let r₀ : Fin N := ⟨0, hpos⟩
  let _ : Nonempty (Fin N) := ⟨r₀⟩
  let _ : Fintype {T : SimpleGraph (Fin N) // T.IsTree} := Fintype.ofFinite _
  let degMap : {T : SimpleGraph (Fin N) // T.IsTree} → canonTreesOfSize N :=
    fun T ↦ ⟨canonLabel T.1 T.2 r₀ r₀,
      by simpa [Fintype.card_fin] using canonLabel_mem_canonTreesOfSize T.2 r₀⟩
  have htotal := Nat.card_congr (Equiv.sigmaFiberEquiv degMap)
  rw [Nat.card_sigma, Nat.card_eq_fintype_card, fintypeCard_isTree, Fintype.card_fin] at htotal
  have hfib : ∀ τ : canonTreesOfSize N,
      Nat.card {T : {T : SimpleGraph (Fin N) // T.IsTree} // degMap T = τ} =
        (N - 1)! / symFactor τ.1 := fun τ ↦ by
    have heq : {T : {T : SimpleGraph (Fin N) // T.IsTree} // degMap T = τ} ≃
        {T : {T : SimpleGraph (Fin N) // T.IsTree} // canonLabel T.1 T.2 r₀ r₀ = τ.1} :=
      Equiv.subtypeEquivRight fun T ↦ Subtype.ext_iff
    rw [Nat.card_congr heq]
    exact (card_trees_with_canonLabel r₀ τ.2).2
  simp_rw [hfib] at htotal
  have hsum_nat : ∑ τ ∈ canonTreesOfSize N, (N - 1)! / symFactor τ = N ^ (N - 2) := by
    rw [← Finset.sum_coe_sort (canonTreesOfSize N)]
    exact htotal
  have hsum_real : ∑ τ ∈ canonTreesOfSize N, ((N - 1)! : ℝ) / (symFactor τ : ℝ) =
      (N : ℝ) ^ (N - 2) := by
    have hcast := congrArg (Nat.cast : ℕ → ℝ) hsum_nat
    push_cast at hcast ⊢
    rw [← hcast]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hdvd := (card_trees_with_canonLabel r₀ hτ).1
    have hS0 : (symFactor τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (symFactor_pos τ).ne'
    exact (Nat.cast_div hdvd hS0).symm
  have hfac_ne : ((N - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : ∑ τ ∈ canonTreesOfSize N, (1 : ℝ) / (symFactor τ : ℝ) =
      (N : ℝ) ^ (N - 2) / ((N - 1)! : ℝ) := by
    rw [eq_div_iff hfac_ne, Finset.sum_mul]
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hsum_real
  rw [hmul]
  have hfac : (N ! : ℝ) = (N : ℝ) * ((N - 1)! : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [Nat.factorial_succ]
    push_cast
    simp
  have hpow : (N : ℝ) ^ (N - 1) = (N : ℝ) ^ (N - 2) * (N : ℝ) := by
    rcases eq_or_lt_of_le hN with rfl | hN2
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [show k + 1 + 1 - 1 = (k + 1 + 1 - 2) + 1 by omega, pow_succ]
  rw [hfac, hpow, div_eq_div_iff hfac_ne (mul_ne_zero hN_ne hfac_ne)]
  ring

end CanonicalTrees

end Papers.arxiv_2312_14855
