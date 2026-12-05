module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.TreeQuotientBridge
public import Papers.arxiv_2301_01696.TreeStructure

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Primitive-Recursive Tree Analysis Utilities for Section 4

This module provides shared primitive-recursive (`Primrec`) graph/tree primitives and their exact
semantic characterizations on finite trees (`T.induced.IsTree`), reused by Section 4.1
(`TreeCaseH`), Section 4.2 (`TreeCaseStar`), and Section 4.3 (`TreeCaseFork`):

1. Generic `Primrec` combinators (`primrec_list_filter`, `primrec_list_filterMap`,
   `primrec_list_findSome?`, `primrec_graphVerts`, `primrec_adjBool`).
2. Neighbour listing `treeNbrs` and degree equality `treeNbrs_length_eq_degree`.
3. Ray tracer `rayEndLen` with exact characterization `rayEndLen_eq_some_props`, plus boolean
   testers `isRayNbrBool`, `isRayNbrLenBool`, `isForkBool`, `isABForkBool`.
4. Shortest-path / unique-tree-path finder `treePath` (`treePath_spec`) and BFS 2-colouring
   `bfsParity` (`bfsParity_ne_of_adj`) for extracting independent sets of forks in trees.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 1. Generic `Primrec` List & Graph Combinators -/

section PrimrecListHelpers

theorem primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).filter (p a)) := by
  have hg : Primrec₂ (fun a (b : β) => if p a b = true then [b] else ([] : List β)) :=
    (Primrec.ite (Primrec.eq.comp hp (Primrec.const true))
      (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List β)))
      (Primrec.const ([] : List β))).to₂
  exact (Primrec.list_flatMap hf hg).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.filter_cons]
      cases p a x <;> simp [ih]

theorem primrec_list_filterMap {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → Option γ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).filterMap (g a)) := by
  have hg' := (Primrec.option_casesOn (o := fun p : α × β => g p.1 p.2) hg
    (Primrec.const ([] : List γ))
    (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List γ))).to₂).to₂
  exact (Primrec.list_flatMap hf hg').of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.filterMap_cons]
      cases g a x <;> simp [ih]

theorem primrec_list_findSome? {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → Option γ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).findSome? (g a)) := by
  exact (Primrec.list_head?.comp (primrec_list_filterMap hf hg)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, List.findSome?_cons]
      cases g a x <;> simp [ih]

theorem primrec_bool_and : Primrec₂ (fun a b : Bool => a && b) :=
  (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).to₂.of_eq fun a b => by
    cases a <;> cases b <;> rfl

theorem primrec_bool_or : Primrec₂ (fun a b : Bool => a || b) :=
  (Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd).to₂.of_eq fun a b => by
    cases a <;> cases b <;> rfl

theorem primrec_bool_not : Primrec (fun a : Bool => !a) :=
  (Primrec.cond Primrec.id (Primrec.const false) (Primrec.const true)).of_eq fun a => by
    cases a <;> rfl

theorem primrec_decide_mem {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f : α → List β} {g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (g a ∈ f a)) := by
  have h := Primrec.list_any hf
    ((Primrec.ite (Primrec.eq.comp (hg.comp Primrec.fst) Primrec.snd)
      (Primrec.const true) (Primrec.const false)).to₂)
  exact h.of_eq fun a => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.any_eq_true]
    simp only [ite_eq_left_iff, Bool.false_eq_true, imp_false, Decidable.not_not]
    constructor
    · rintro ⟨x, hx, hxeq⟩; exact hxeq ▸ hx
    · intro hga; exact ⟨g a, hga, rfl⟩

theorem primrec_list_dedup {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec (fun l : List α =>
      l.foldr (fun x acc => if decide (x ∈ acc) then acc else x :: acc) []) := by
  have hstep : Primrec₂ (fun (_ : List α) (p : α × List α) =>
      if decide (p.1 ∈ p.2) then p.2 else p.1 :: p.2) :=
    (Primrec.ite
      (Primrec.eq.comp (primrec_decide_mem (Primrec.snd.comp Primrec.snd)
        (Primrec.fst.comp Primrec.snd)) (Primrec.const true))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to₂
  exact Primrec.list_foldr Primrec.id (Primrec.const ([] : List α)) hstep

/-- Executable duplicate-free vertex list matching `G.vertices` as a set, cleanly `Primrec`. -/
@[expose]
def graphVerts (G : Graph) : List ℕ :=
  G.vertices.foldr (fun x acc => if decide (x ∈ acc) then acc else x :: acc) []

theorem graphVerts_nodup (G : Graph) : (graphVerts G).Nodup := by
  unfold graphVerts
  induction G.vertices with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.foldr_cons]
    split_ifs with h
    · exact ih
    · rw [decide_eq_true_eq] at h
      exact List.nodup_cons.mpr ⟨h, ih⟩

theorem mem_graphVerts_iff (G : Graph) (v : ℕ) : v ∈ graphVerts G ↔ v ∈ G.vertices := by
  unfold graphVerts
  induction G.vertices with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    split_ifs with h
    · rw [decide_eq_true_eq] at h
      constructor
      · intro hv; exact List.mem_cons_of_mem _ (ih.mp hv)
      · intro hv
        rcases List.mem_cons.mp hv with rfl | hxs
        · exact h
        · exact ih.mpr hxs
    · simp only [List.mem_cons, ih]

theorem primrec_graphVerts : Primrec graphVerts :=
  primrec_list_dedup.comp primrec_graph_vertices

theorem primrec_adjBool : Primrec (fun p : Graph × ℕ × ℕ => p.1.adjBool p.2.1 p.2.2) := by
  have hG : Primrec (fun p : Graph × ℕ × ℕ => p.1) := Primrec.fst
  have hu : Primrec (fun p : Graph × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have hv : Primrec (fun p : Graph × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have hE : Primrec (fun p : Graph × ℕ × ℕ => p.1.edges) := primrec_graph_edges.comp hG
  have hne := primrec_bool_not.comp
    (Primrec.ite (Primrec.eq.comp hu hv) (Primrec.const true) (Primrec.const false))
  have hm1 := primrec_decide_mem hE (hu.pair hv)
  have hm2 := primrec_decide_mem hE (hv.pair hu)
  exact (primrec_bool_and.comp hne (primrec_bool_or.comp hm1 hm2)).of_eq fun p => by
    rw [Bool.eq_iff_iff, Graph.adjBool_eq_true_iff, Graph.toSimpleGraph_adj]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      ite_eq_right_iff, Bool.true_eq_false, imp_false]

/-- Duplicate-free list of neighbours of `v` in `G` (within `G.vertices`). -/
@[expose]
def treeNbrs (G : Graph) (v : ℕ) : List ℕ :=
  (graphVerts G).filter fun w => G.adjBool v w

theorem primrec_treeNbrs : Primrec₂ treeNbrs :=
  (primrec_list_filter (primrec_graphVerts.comp Primrec.fst)
    (primrec_adjBool.comp
      ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂).to₂

theorem treeNbrs_nodup (G : Graph) (v : ℕ) : (treeNbrs G v).Nodup :=
  (graphVerts_nodup G).filter _

theorem mem_treeNbrs_iff (G : Graph) (v w : ℕ) :
    w ∈ treeNbrs G v ↔ w ∈ G.vertices ∧ G.toSimpleGraph.Adj v w := by
  simp only [treeNbrs, List.mem_filter, mem_graphVerts_iff, Graph.adjBool_eq_true_iff]

theorem treeNbrs_length_eq_degree (G : Graph) (v : {x // x ∈ G.vertices}) :
    (treeNbrs G v.1).length = G.induced.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← List.toFinset_card_of_nodup (treeNbrs_nodup G v.1)]
  refine Finset.card_bij
    (fun w hw => ⟨w, ((mem_treeNbrs_iff G v.1 w).mp (List.mem_toFinset.mp hw)).1⟩)
    (fun w hw => ?_) (fun _ _ _ _ h => congrArg Subtype.val h) (fun w hw => ?_)
  · rw [SimpleGraph.mem_neighborFinset]
    exact ((mem_treeNbrs_iff G v.1 w).mp (List.mem_toFinset.mp hw)).2
  · rw [SimpleGraph.mem_neighborFinset] at hw
    exact ⟨w.1, List.mem_toFinset.mpr ((mem_treeNbrs_iff G v.1 w.1).mpr ⟨w.2, hw⟩), rfl⟩

end PrimrecListHelpers

/-! ### 2. Ray Tracing and Boolean Fork / Ray Testers -/

section RayTracer

/-- Step along degree-2 vertices away from `prev`, up to `fuel` steps. -/
@[expose]
def followRayStep (G : Graph) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, cur => [cur]
  | fuel + 1, prev, cur =>
    let nbrs := treeNbrs G cur
    if nbrs.length = 2 then
      let nxt := (nbrs.filter fun z => !(decide (z = prev))).headD cur
      cur :: followRayStep G fuel cur nxt
    else [cur]

private def followRayIter (G : Graph) (st : Bool × ℕ × ℕ × List ℕ) :
    Bool × ℕ × ℕ × List ℕ :=
  if st.1 then st
  else
    let prev := st.2.1
    let cur := st.2.2.1
    let acc := st.2.2.2
    let nbrs := treeNbrs G cur
    if nbrs.length = 2 then
      let nxt := (nbrs.filter fun z => !(decide (z = prev))).headD cur
      (false, cur, nxt, nxt :: acc)
    else (true, prev, cur, acc)

private theorem primrec_followRayIter : Primrec₂ followRayIter := by
  let Q := Graph × (Bool × ℕ × ℕ × List ℕ)
  have hG : Primrec (fun q : Q => q.1) := Primrec.fst
  have hst : Primrec (fun q : Q => q.2) := Primrec.snd
  have hdone : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp hst
  have hprev : Primrec (fun q : Q => q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp hst)
  have hcur : Primrec (fun q : Q => q.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hst))
  have hacc : Primrec (fun q : Q => q.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hst))
  have hnbrs : Primrec (fun q : Q => treeNbrs q.1 q.2.2.2.1) :=
    primrec_treeNbrs.comp hG hcur
  have hpred : Primrec₂ (fun (q : Q) (z : ℕ) => !(decide (z = q.2.2.1))) :=
    (primrec_bool_not.comp
      (Primrec.ite (Primrec.eq.comp Primrec.snd (hprev.comp Primrec.fst))
        (Primrec.const true) (Primrec.const false))).to₂.of_eq fun q z => by
      by_cases h : z = q.2.2.1 <;> simp [h]
  have hfilt : Primrec (fun q : Q =>
      (treeNbrs q.1 q.2.2.2.1).filter fun z => !(decide (z = q.2.2.1))) :=
    primrec_list_filter hnbrs hpred
  have hnxt : Primrec (fun q : Q =>
      ((treeNbrs q.1 q.2.2.2.1).filter fun z => !(decide (z = q.2.2.1))).headD q.2.2.2.1) :=
    (Primrec.option_casesOn (Primrec.list_head?.comp hfilt) hcur Primrec.snd.to₂).of_eq
      fun q => by cases ((treeNbrs q.1 q.2.2.2.1).filter _) <;> rfl
  have hbranch2 := (Primrec.const false).pair
    (hcur.pair (hnxt.pair (Primrec.list_cons.comp hnxt hacc)))
  have hbranchE := (Primrec.const true).pair (hprev.pair (hcur.pair hacc))
  have hinner := Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp hnbrs) (Primrec.const 2))
    hbranch2 hbranchE
  exact (Primrec.ite (Primrec.eq.comp hdone (Primrec.const true)) hst hinner).to₂

private theorem primrec_followRayStep_aux :
    Primrec (fun p : (Graph × ℕ) × ℕ × ℕ => followRayStep p.1.1 p.1.2 p.2.1 p.2.2) := by
  let run (G : Graph) (fuel prev cur : ℕ) : List ℕ :=
    ((List.range fuel).foldl (fun st _ => followRayIter G st)
      (false, prev, cur, [cur])).2.2.2.reverse
  have hfold_shift : ∀ (G : Graph) (n : ℕ) (init : Bool × ℕ × ℕ × List ℕ),
      (List.range (n + 1)).foldl (fun st _ => followRayIter G st) init =
        (List.range n).foldl (fun st _ => followRayIter G st) (followRayIter G init) := by
    intro G n init
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  have hdone : ∀ (G : Graph) (n a b : ℕ) (l : List ℕ),
      (List.range n).foldl (fun st _ => followRayIter G st) (true, a, b, l) = (true, a, b, l) := by
    intro G n a b l
    induction n with
    | zero => rfl
    | succ m ih => rw [hfold_shift]; exact ih
  have hrun_eq : ∀ G fuel prev cur, run G fuel prev cur = followRayStep G fuel prev cur := by
    intro G fuel
    have hgen : ∀ (acc : List ℕ) (prev cur : ℕ),
        ((List.range fuel).foldl (fun st _ => followRayIter G st)
          (false, prev, cur, cur :: acc)).2.2.2.reverse =
          acc.reverse ++ followRayStep G fuel prev cur := by
      induction fuel with
      | zero => intro acc prev cur; simp [followRayStep]
      | succ n ih =>
        intro acc prev cur
        rw [hfold_shift]
        change ((List.range n).foldl (fun st _ => followRayIter G st)
          (if (treeNbrs G cur).length = 2 then
            let nxt := ((treeNbrs G cur).filter fun z => !decide (z = prev)).headD cur
            (false, cur, nxt, nxt :: cur :: acc)
          else (true, prev, cur, cur :: acc))).2.2.2.reverse = _
        simp only [followRayStep]
        split_ifs with hdeg
        · have hsub := ih (cur :: acc) cur
            (((treeNbrs G cur).filter fun z => !decide (z = prev)).headD cur)
          rw [hsub]
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        · rw [hdone]; simp
    intro prev cur
    simpa [run] using hgen [] prev cur
  let P := (Graph × ℕ) × ℕ × ℕ
  have hG : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hfuel : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hprev : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hcur : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have hinit := (Primrec.const false).pair
    (hprev.pair (hcur.pair (Primrec.list_cons.comp hcur (Primrec.const ([] : List ℕ)))))
  have hstep : Primrec₂ (fun (p : P) (q : (Bool × ℕ × ℕ × List ℕ) × ℕ) =>
      followRayIter p.1.1 q.1) :=
    (primrec_followRayIter.comp (hG.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).to₂
  have hfold := Primrec.list_foldl (Primrec.list_range.comp hfuel) hinit hstep
  have hrun_prim := Primrec.list_reverse.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hfold)))
  exact hrun_prim.of_eq fun p => hrun_eq p.1.1 p.1.2 p.2.1 p.2.2

/-- Trace the unique ray starting at source `s` through neighbour `w`, returning
`some [s, r^1, ..., r^a]` if `w` starts a ray from `s`, or `none` otherwise. -/
@[expose]
def rayEndLen (G : Graph) (s w : ℕ) : Option (List ℕ) :=
  let p := followRayStep G (graphVerts G).length s w
  let last := p.reverse.headD w
  if G.adjBool s w && decide (3 ≤ (treeNbrs G s).length) &&
      decide ((treeNbrs G last).length = 1) then
    some (s :: p)
  else none

private theorem ite_bool_eq_decide (P : Prop) [Decidable P] :
    (if P then true else false) = decide P := by
  by_cases h : P <;> simp [h]

theorem primrec_rayEndLen : Primrec (fun p : Graph × ℕ × ℕ => rayEndLen p.1 p.2.1 p.2.2) := by
  let Q := Graph × ℕ × ℕ
  have hG : Primrec (fun q : Q => q.1) := Primrec.fst
  have hs : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp Primrec.snd
  have hw : Primrec (fun q : Q => q.2.2) := Primrec.snd.comp Primrec.snd
  have hfuel : Primrec (fun q : Q => (graphVerts q.1).length) :=
    Primrec.list_length.comp (primrec_graphVerts.comp hG)
  have hp : Primrec (fun q : Q => followRayStep q.1 (graphVerts q.1).length q.2.1 q.2.2) :=
    primrec_followRayStep_aux.comp ((hG.pair hfuel).pair (hs.pair hw))
  have hlast : Primrec (fun q : Q =>
      (followRayStep q.1 (graphVerts q.1).length q.2.1 q.2.2).reverse.headD q.2.2) :=
    (Primrec.option_casesOn (Primrec.list_head?.comp (Primrec.list_reverse.comp hp)) hw
      Primrec.snd.to₂).of_eq fun q => by cases (followRayStep _ _ _ _).reverse <;> rfl
  have hadj := primrec_adjBool
  have hdegS := Primrec.ite (Primrec.nat_le.comp (Primrec.const 3)
      (Primrec.list_length.comp (primrec_treeNbrs.comp hG hs)))
    (Primrec.const true) (Primrec.const false)
  have hdegL := Primrec.ite (Primrec.eq.comp
      (Primrec.list_length.comp (primrec_treeNbrs.comp hG hlast)) (Primrec.const 1))
    (Primrec.const true) (Primrec.const false)
  have hcond := primrec_bool_and.comp (primrec_bool_and.comp hadj hdegS) hdegL
  exact (Primrec.ite (Primrec.eq.comp hcond (Primrec.const true))
    (Primrec.option_some.comp (Primrec.list_cons.comp hs hp))
    (Primrec.const (none : Option (List ℕ)))).of_eq fun q => by
      unfold rayEndLen
      simp only [ite_bool_eq_decide]

/-- Boolean ray-neighbour predicate. -/
@[expose]
def isRayNbrBool (G : Graph) (s w : ℕ) : Bool :=
  (rayEndLen G s w).isSome

/-- Boolean exact-length ray-neighbour predicate. -/
@[expose]
def isRayNbrLenBool (G : Graph) (s w a : ℕ) : Bool :=
  match rayEndLen G s w with
  | some p => decide (p.length = a + 1)
  | none => false

theorem isRayNbrLenBool_def (G : Graph) (s w a : ℕ) :
    isRayNbrLenBool G s w a = (
      match rayEndLen G s w with
      | some p => decide (p.length = a + 1)
      | none => false) := rfl

/-- Boolean fork predicate (`deg(s) ≥ 3` and exactly `1` non-ray neighbour). -/
@[expose]
def isForkBool (G : Graph) (s : ℕ) : Bool :=
  decide (3 ≤ (treeNbrs G s).length) &&
    decide (((treeNbrs G s).filter fun w => !(isRayNbrBool G s w)).length = 1)

/-- Boolean `(a, b)`-fork predicate. -/
@[expose]
def isABForkBool (G : Graph) (a b s : ℕ) : Bool :=
  decide (1 ≤ a) && decide (1 ≤ b) && isForkBool G s &&
    if a = b then
      decide (2 ≤ ((treeNbrs G s).filter fun w => isRayNbrLenBool G s w a).length)
    else
      decide (1 ≤ ((treeNbrs G s).filter fun w => isRayNbrLenBool G s w a).length) &&
      decide (1 ≤ ((treeNbrs G s).filter fun w => isRayNbrLenBool G s w b).length)

theorem primrec_isRayNbrBool :
    Primrec (fun p : Graph × ℕ × ℕ => isRayNbrBool p.1 p.2.1 p.2.2) :=
  Primrec.option_isSome.comp primrec_rayEndLen

theorem primrec_isRayNbrLenBool :
    Primrec (fun p : (Graph × ℕ × ℕ) × ℕ => isRayNbrLenBool p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have h := Primrec.option_casesOn (primrec_rayEndLen.comp Primrec.fst) (Primrec.const false)
    (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.const true) (Primrec.const false)).to₂
  exact h.of_eq fun p => by
    unfold isRayNbrLenBool
    cases rayEndLen p.1.1 p.1.2.1 p.1.2.2 with
    | none => rfl
    | some path => simp only [ite_bool_eq_decide]

theorem primrec_isForkBool : Primrec₂ isForkBool := by
  have hnbrs : Primrec (fun p : Graph × ℕ => treeNbrs p.1 p.2) := primrec_treeNbrs
  have hfilt : Primrec (fun p : Graph × ℕ =>
      (treeNbrs p.1 p.2).filter fun w => !(isRayNbrBool p.1 p.2 w)) :=
    primrec_list_filter hnbrs
      (primrec_bool_not.comp
        (primrec_isRayNbrBool.comp
          ((Primrec.fst.comp Primrec.fst).pair
            ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))).to₂
  have h1 := Primrec.ite (Primrec.nat_le.comp (Primrec.const 3) (Primrec.list_length.comp hnbrs))
    (Primrec.const true) (Primrec.const false)
  have h2 := Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp hfilt) (Primrec.const 1))
    (Primrec.const true) (Primrec.const false)
  exact (primrec_bool_and.comp h1 h2).to₂.of_eq fun G s => by
    unfold isForkBool; simp only [ite_bool_eq_decide]

theorem primrec_isABForkBool :
    Primrec (fun p : (Graph × ℕ × ℕ) × ℕ => isABForkBool p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let Q := (Graph × ℕ × ℕ) × ℕ
  have hG : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have ha : Primrec (fun q : Q => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hb : Primrec (fun q : Q => q.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hs : Primrec (fun q : Q => q.2) := Primrec.snd
  have hnbrs : Primrec (fun q : Q => treeNbrs q.1.1 q.2) := primrec_treeNbrs.comp hG hs
  have hcnt : ∀ (f : Q → ℕ), Primrec f →
      Primrec (fun q : Q => ((treeNbrs q.1.1 q.2).filter fun w =>
        isRayNbrLenBool q.1.1 q.2 w (f q)).length) := fun f hf =>
    Primrec.list_length.comp (primrec_list_filter hnbrs
      (primrec_isRayNbrLenBool.comp
        (((hG.comp Primrec.fst).pair ((hs.comp Primrec.fst).pair Primrec.snd)).pair
          (hf.comp Primrec.fst))).to₂)
  have hca := hcnt _ ha
  have hcb := hcnt _ hb
  have h1a := Primrec.ite (Primrec.nat_le.comp (Primrec.const 1) ha)
    (Primrec.const true) (Primrec.const false)
  have h1b := Primrec.ite (Primrec.nat_le.comp (Primrec.const 1) hb)
    (Primrec.const true) (Primrec.const false)
  have hfk := primrec_isForkBool.comp hG hs
  have hpre := primrec_bool_and.comp (primrec_bool_and.comp h1a h1b) hfk
  have heqBranch := Primrec.ite (Primrec.nat_le.comp (Primrec.const 2) hca)
    (Primrec.const true) (Primrec.const false)
  have hneBranch := primrec_bool_and.comp
    (Primrec.ite (Primrec.nat_le.comp (Primrec.const 1) hca)
      (Primrec.const true) (Primrec.const false))
    (Primrec.ite (Primrec.nat_le.comp (Primrec.const 1) hcb)
      (Primrec.const true) (Primrec.const false))
  have htail := Primrec.ite (Primrec.eq.comp ha hb) heqBranch hneBranch
  exact (primrec_bool_and.comp hpre htail).of_eq fun q => by
    unfold isABForkBool
    by_cases h : q.1.2.1 = q.1.2.2 <;> simp only [h, ↓reduceIte, ite_bool_eq_decide]

/-! #### Exact Semantics of `followRayStep` and `rayEndLen` on Finite Trees -/

private theorem followRayStep_of_ray {T : Graph} (_hT : T.induced.IsTree)
    {s ℓ : {v // v ∈ T.vertices}} {a : ℕ} {p : T.induced.Walk s ℓ}
    (hray : IsRay T.induced a p) :
    ∀ (i fuel : ℕ), i < a → a - i ≤ fuel →
      followRayStep T fuel (p.getVert i).1 (p.getVert (i + 1)).1 =
        (List.range (a - i)).map fun t => (p.getVert (i + 1 + t)).1 := by
  classical
  have hpa : p.length = a := hray.1.2.1
  have hpath := hray.1.1
  have hdeg2 : ∀ k, 0 < k → k < a → T.induced.degree (p.getVert k) = 2 := hray.1.2.2.2.2.2
  have hdegL : T.induced.degree ℓ = 1 := hray.2.2
  intro i fuel hi hfuel
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    have hdeg_cur : (treeNbrs T (p.getVert (i + 1)).1).length =
        T.induced.degree (p.getVert (i + 1)) := treeNbrs_length_eq_degree T _
    by_cases hlast : i + 1 = a
    · have hv_end : p.getVert (i + 1) = ℓ := by rw [hlast, ← hpa, SimpleGraph.Walk.getVert_length]
      have hdeg1 : (treeNbrs T (p.getVert (i + 1)).1).length = 1 := by
        rw [hdeg_cur, hv_end, hdegL]
      have harith : a - i = 1 := by omega
      simp only [followRayStep, hdeg1, OfNat.one_ne_ofNat, ↓reduceIte,
        harith, List.range_one, List.map_singleton, Nat.add_zero]
    · have hlt : i + 1 < a := by omega
      have hdeg2' : (treeNbrs T (p.getVert (i + 1)).1).length = 2 := by
        rw [hdeg_cur]; exact hdeg2 (i + 1) (by omega) hlt
      have hadj_prev : T.induced.Adj (p.getVert (i + 1)) (p.getVert i) :=
        (p.adj_getVert_succ (by omega : i < p.length)).symm
      have hadj_next : T.induced.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) :=
        p.adj_getVert_succ (by omega : i + 1 < p.length)
      have hne_pn : (p.getVert (i + 2)).1 ≠ (p.getVert i).1 := by
        intro heq
        have h1 := SimpleGraph.Walk.getVert_eq_support_getElem p (by omega : i ≤ p.length)
        have h2 := SimpleGraph.Walk.getVert_eq_support_getElem p (by omega : i + 2 ≤ p.length)
        have hsub : p.getVert (i + 2) = p.getVert i := Subtype.ext heq
        rw [h1, h2] at hsub
        have := hpath.support_nodup.getElem_inj_iff.mp hsub
        omega
      have hmem_prev : (p.getVert i).1 ∈ treeNbrs T (p.getVert (i + 1)).1 :=
        (mem_treeNbrs_iff T _ _).mpr ⟨(p.getVert i).2, hadj_prev⟩
      have hmem_next : (p.getVert (i + 2)).1 ∈ treeNbrs T (p.getVert (i + 1)).1 :=
        (mem_treeNbrs_iff T _ _).mpr ⟨(p.getVert (i + 2)).2, hadj_next⟩
      have hfilt_eq :
          (treeNbrs T (p.getVert (i + 1)).1).filter (fun z => !decide (z = (p.getVert i).1)) =
            [(p.getVert (i + 2)).1] := by
        have hnd := treeNbrs_nodup T (p.getVert (i + 1)).1
        rcases List.length_eq_two.mp hdeg2' with ⟨a1, a2, heql⟩
        rw [heql] at hnd hmem_prev hmem_next ⊢
        have ha12 : a1 ≠ a2 := by simpa using hnd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_prev hmem_next
        rcases hmem_prev with rfl | rfl <;> rcases hmem_next with h | h
        · exact absurd h hne_pn
        · subst h; simp [ha12.symm]
        · subst h; simp [ha12]
        · exact absurd h hne_pn
      simp only [followRayStep, hdeg2', ↓reduceIte, hfilt_eq, List.headD_cons]
      have hsub := ih (i + 1) hlt (by omega)
      have harith : a - i = (a - (i + 1)) + 1 := by omega
      rw [hsub, harith, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      dsimp only [Function.comp_def]
      congr 2; omega

private theorem followRayStep_props {T : Graph} :
    ∀ (fuel prev cur : ℕ), prev ∈ T.vertices → cur ∈ T.vertices →
      T.toSimpleGraph.Adj prev cur →
      let l := followRayStep T fuel prev cur
      l.head? = some cur ∧
      (∀ x ∈ l, x ∈ T.vertices) ∧
      (∀ i, (hi : i + 1 < l.length) → T.toSimpleGraph.Adj l[i] l[i + 1]) ∧
      (∀ h2 : 1 < l.length, l[1] ≠ prev) ∧
      (∀ i, (hi : i + 2 < l.length) → l[i + 2] ≠ l[i]) ∧
      (∀ i, (hi : i + 1 < l.length) → (treeNbrs T l[i]).length = 2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro prev cur _ hcur _
    refine ⟨rfl, fun x hx => ?_, fun i hi => by simp [followRayStep] at hi,
      fun h2 => by simp [followRayStep] at h2,
      fun i hi => by simp [followRayStep] at hi,
      fun i hi => by simp [followRayStep] at hi⟩
    simp only [followRayStep, List.mem_singleton] at hx
    exact hx ▸ hcur
  | succ f ih =>
    intro prev cur hprev hcur hadj
    by_cases hdeg2 : (treeNbrs T cur).length = 2
    · have hnd := treeNbrs_nodup T cur
      have hmem_prev : prev ∈ treeNbrs T cur := (mem_treeNbrs_iff T cur prev).mpr ⟨hprev, hadj.symm⟩
      rcases List.length_eq_two.mp hdeg2 with ⟨a1, a2, heql⟩
      rw [heql] at hnd hmem_prev
      have ha12 : a1 ≠ a2 := by simpa using hnd
      have hfilt_ne : ∃ nxt, (treeNbrs T cur).filter (fun z => !decide (z = prev)) = [nxt] ∧
          nxt ∈ treeNbrs T cur ∧ nxt ≠ prev := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_prev
        rcases hmem_prev with rfl | rfl
        · refine ⟨a2, ?_, ?_, ha12.symm⟩
          · rw [heql]; simp [ha12.symm]
          · rw [heql]; simp
        · refine ⟨a1, ?_, ?_, ha12⟩
          · rw [heql]; simp [ha12]
          · rw [heql]; simp
      rcases hfilt_ne with ⟨nxt, hfilt, hnxt_mem, hnxt_ne⟩
      have hnxt_spec := (mem_treeNbrs_iff T cur nxt).mp hnxt_mem
      set tail := followRayStep T f cur nxt
      have hl_eq : followRayStep T (f + 1) prev cur = cur :: tail := by
        simp only [followRayStep, hdeg2, ↓reduceIte, hfilt, List.headD_cons, tail]
      have hih := ih cur nxt hcur hnxt_spec.1 hnxt_spec.2
      change tail.head? = some nxt ∧
        (∀ x ∈ tail, x ∈ T.vertices) ∧
        (∀ i, (hi : i + 1 < tail.length) → T.toSimpleGraph.Adj tail[i] tail[i + 1]) ∧
        (∀ h2 : 1 < tail.length, tail[1] ≠ cur) ∧
        (∀ i, (hi : i + 2 < tail.length) → tail[i + 2] ≠ tail[i]) ∧
        (∀ i, (hi : i + 1 < tail.length) → (treeNbrs T tail[i]).length = 2) at hih
      have htail_head : tail.head? = some nxt := hih.1
      have htail_ne : tail ≠ [] := by intro h; rw [h] at htail_head; cases htail_head
      have htail_pos : 0 < tail.length := List.length_pos_of_ne_nil htail_ne
      have htail_0 : tail[0]'htail_pos = nxt := by
        rw [← Option.some.injEq, ← List.getElem?_eq_getElem htail_pos, ← List.head?_eq_getElem?,
          htail_head]
      simp only [hl_eq]
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hcur
        · exact hih.2.1 x hxt
      · intro i hi
        cases i with
        | zero =>
          change T.toSimpleGraph.Adj cur (tail[0]'htail_pos)
          rw [htail_0]; exact hnxt_spec.2
        | succ j => exact hih.2.2.1 j (by simp only [List.length_cons] at hi; omega)
      · intro _
        change tail[0]'htail_pos ≠ prev
        rw [htail_0]; exact hnxt_ne
      · intro i hi
        cases i with
        | zero => exact hih.2.2.2.1 (by simp only [List.length_cons] at hi; omega)
        | succ j => exact hih.2.2.2.2.1 j (by simp only [List.length_cons] at hi; omega)
      · intro i hi
        cases i with
        | zero => exact hdeg2
        | succ j => exact hih.2.2.2.2.2 j (by simp only [List.length_cons] at hi; omega)
    · have hl_eq : followRayStep T (f + 1) prev cur = [cur] := by
        simp only [followRayStep, hdeg2, ↓reduceIte]
      simp only [hl_eq]
      refine ⟨rfl, fun x hx => ?_, fun i hi => by simp at hi,
        fun h2 => by simp at h2, fun i hi => by simp at hi, fun i hi => by simp at hi⟩
      rw [List.mem_singleton] at hx
      exact hx ▸ hcur

private theorem walk_edges_getElem {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (k : ℕ) (hk : k < w.edges.length),
      w.edges[k] = s(w.getVert k, w.getVert (k + 1)) := by
  intro u v w
  induction w with
  | nil => intro k hk; simp at hk
  | cons hadj p ih =>
    intro k hk
    cases k with
    | zero => simp
    | succ j => exact ih j (by simpa using hk)

private theorem walk_isPath_copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    {p : G.Walk u v} (hp : p.IsPath) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).IsPath := by
  subst hu; subst hv; exact hp

/-- In a tree, any non-backtracking walk `l` is duplicate-free (`l.Nodup`). -/
theorem nodup_of_no_backtrack {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (l : List V) (hadj : ∀ i, (hi : i + 1 < l.length) → T.Adj l[i] l[i + 1])
    (hnb : ∀ i, (hi : i + 2 < l.length) → l[i + 2] ≠ l[i]) : l.Nodup := by
  classical
  by_contra hnot
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ i : ℕ, ∃ (hi : i + d < l.length), l[i] = l[i + d] := by
    rw [List.nodup_iff_injective_getElem] at hnot
    unfold Function.Injective at hnot
    push Not at hnot
    rcases hnot with ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩
    have hne' : i ≠ j := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact ⟨j - i, by omega, i, by omega, by simpa [show i + (j - i) = j by omega] using heq⟩
    · exact ⟨i - j, by omega, j, by omega,
        by simpa [show j + (i - j) = i by omega] using heq.symm⟩
  set d := Nat.find hex
  have hd_spec : 0 < d ∧ ∃ i : ℕ, ∃ (hi : i + d < l.length), l[i] = l[i + d] := Nat.find_spec hex
  have hd_pos : 0 < d := hd_spec.1
  rcases hd_spec.2 with ⟨i, hid, hli⟩
  have hd_ne1 : d ≠ 1 := by
    intro h1
    have h1' : T.Adj l[i] l[i + 1] := hadj i (by omega)
    have hli' : l[i]'(by omega) = l[i + 1]'(by omega) := by simpa [h1] using hli
    exact T.ne_of_adj h1' hli'
  have hd_ne2 : d ≠ 2 := by
    intro h2
    have h2' : l[i + 2] ≠ l[i] := hnb i (by omega)
    have hli' : l[i]'(by omega) = l[i + 2]'(by omega) := by simpa [h2] using hli
    exact h2' hli'.symm
  have hd_ge3 : 3 ≤ d := by omega
  let x : Fin (d + 1) → V := fun t => l[i + t.1]'(by omega)
  have hx_adj : ∀ t : Fin d, T.Adj (x t.castSucc) (x t.succ) := fun t =>
    hadj (i + t.1) (by omega)
  let w : T.Walk (x 0) (x ⟨d, by omega⟩) := walkOfPath x hx_adj
  have hw_end : x ⟨d, by omega⟩ = x 0 := by
    change l[i + d]'(by omega) = l[i + 0]'(by omega)
    simpa using hli.symm
  let c : T.Walk (x 0) (x 0) := w.copy rfl hw_end
  have hc_len : c.length = d := by
    rw [SimpleGraph.Walk.length_copy, walkOfPath_length]
  have htail_inj : Function.Injective (fun t : Fin d => x t.succ) := by
    intro a b hab
    by_contra hne
    have hne' : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hmin := Nat.find_min hex (show b.1 - a.1 < d by omega)
      refine hmin ⟨by omega, i + (a.1 + 1), by omega, ?_⟩
      simpa [x, show i + (a.1 + 1) + (b.1 - a.1) = i + (b.1 + 1) by omega] using hab
    · have hmin := Nat.find_min hex (show a.1 - b.1 < d by omega)
      refine hmin ⟨by omega, i + (b.1 + 1), by omega, ?_⟩
      simpa [x, show i + (b.1 + 1) + (a.1 - b.1) = i + (a.1 + 1) by omega] using hab.symm
  have hc_tail_nodup : c.support.tail.Nodup := by
    rw [SimpleGraph.Walk.support_copy, walkOfPath_support]
    have htail :
        ((List.finRange (d + 1)).map x).tail = (List.finRange d).map (fun t => x t.succ) := by
      rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, List.ofFn_succ, List.tail_cons]
    rw [htail, ← List.ofFn_eq_map, List.nodup_ofFn]
    exact htail_inj
  have hc_cyc : c.IsCycle := by
    refine ⟨⟨?_, fun hnil => by rw [hnil] at hc_len; simp at hc_len; omega⟩, hc_tail_nodup⟩
    rw [SimpleGraph.Walk.isTrail_def]
    have hed_len : c.edges.length = d := by rw [SimpleGraph.Walk.length_edges, hc_len]
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have ha_l : a < d := by omega
    have hb_l : b < d := by omega
    have hgv : ∀ k (hk : k ≤ d), c.getVert k = x ⟨k, Nat.lt_succ_of_le hk⟩ := fun k hk => by
      rw [SimpleGraph.Walk.getVert_copy, walkOfPath_getVert x hx_adj k hk]
    have hsym : s(x ⟨a, by omega⟩, x ⟨a + 1, by omega⟩) =
        s(x ⟨b, by omega⟩, x ⟨b + 1, by omega⟩) := by
      rw [← hgv a (by omega), ← hgv (a + 1) (by omega),
          ← hgv b (by omega), ← hgv (b + 1) (by omega)]
      rw [← walk_edges_getElem c a ha, ← walk_edges_getElem c b hb]; exact hab
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hfin : (⟨a, ha_l⟩ : Fin d) = ⟨b, hb_l⟩ := htail_inj h2
      exact Fin.ext (show a = b from congrArg Fin.val hfin)
    · have h0d : ∀ u v : Fin (d + 1), x u = x v →
          u = v ∨ (u.1 = 0 ∧ v.1 = d) ∨ (u.1 = d ∧ v.1 = 0) := by
        intro u v huv
        by_cases hu0 : u.1 = 0
        · by_cases hv0 : v.1 = 0
          · exact Or.inl (Fin.ext (by omega))
          · have hvp : v = (⟨v.1 - 1, by omega⟩ : Fin d).succ := Fin.ext (by dsimp; omega)
            have hdp : (⟨d, by omega⟩ : Fin (d + 1)) = (⟨d - 1, by omega⟩ : Fin d).succ :=
              Fin.ext (by dsimp; omega)
            have hx0 : x u = x ⟨d, by omega⟩ := by rw [show u = 0 from Fin.ext hu0, hw_end]
            rw [hx0, hdp, hvp] at huv
            have := congrArg Fin.val (htail_inj huv)
            dsimp at this
            exact Or.inr (Or.inl ⟨hu0, by omega⟩)
        · by_cases hv0 : v.1 = 0
          · have hup : u = (⟨u.1 - 1, by omega⟩ : Fin d).succ := Fin.ext (by dsimp; omega)
            have hdp : (⟨d, by omega⟩ : Fin (d + 1)) = (⟨d - 1, by omega⟩ : Fin d).succ :=
              Fin.ext (by dsimp; omega)
            have hx0 : x v = x ⟨d, by omega⟩ := by rw [show v = 0 from Fin.ext hv0, hw_end]
            rw [hx0, hdp, hup] at huv
            have := congrArg Fin.val (htail_inj huv)
            dsimp at this
            exact Or.inr (Or.inr ⟨by omega, hv0⟩)
          · have hup : u = (⟨u.1 - 1, by omega⟩ : Fin d).succ := Fin.ext (by dsimp; omega)
            have hvp : v = (⟨v.1 - 1, by omega⟩ : Fin d).succ := Fin.ext (by dsimp; omega)
            rw [hup, hvp] at huv
            have := congrArg Fin.val (htail_inj huv)
            dsimp at this
            exact Or.inl (Fin.ext (by omega))
      rcases h0d _ _ h1 with e1 | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        rcases h0d _ _ h2 with f1 | ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
        simp only [Fin.mk.injEq] at * <;> omega
  exact hT.isAcyclic c hc_cyc

/-- Forward semantics of `rayEndLen` on finite trees. -/
theorem rayEndLen_eq_some_props {T : Graph} (hT : T.induced.IsTree)
    {s w : ℕ} (hs : s ∈ T.vertices) (hw : w ∈ T.vertices) {path : List ℕ}
    (hsome : rayEndLen T s w = some path) :
    have : T.induced.LocallyFinite := by classical infer_instance
    IsRayNbrLen T.induced ⟨s, hs⟩ ⟨w, hw⟩ (path.length - 1) ∧
      path.length ≥ 2 ∧
      path.Nodup ∧
      (∀ x ∈ path, x ∈ T.vertices) ∧
      path[0]? = some s ∧
      path[1]? = some w ∧
      (∀ i, (hi : i + 1 < path.length) → T.toSimpleGraph.Adj path[i] path[i + 1]) ∧
      (∀ i, (hi : 0 < i) → (hi' : i + 1 < path.length) →
        (treeNbrs T path[i]).length = 2) ∧
      (treeNbrs T (path.reverse.headD w)).length = 1 := by
  classical
  unfold rayEndLen at hsome
  dsimp only at hsome
  split_ifs at hsome with hcond
  simp only [Option.some.injEq] at hsome
  simp only [Bool.and_eq_true, Graph.adjBool_eq_true_iff, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨hadj, hdegS⟩, hdegL⟩
  set l := followRayStep T (graphVerts T).length s w
  have hl := followRayStep_props (T := T) (graphVerts T).length s w hs hw hadj
  change l.head? = some w ∧
    (∀ x ∈ l, x ∈ T.vertices) ∧
    (∀ i, (hi : i + 1 < l.length) → T.toSimpleGraph.Adj l[i] l[i + 1]) ∧
    (∀ h2 : 1 < l.length, l[1] ≠ s) ∧
    (∀ i, (hi : i + 2 < l.length) → l[i + 2] ≠ l[i]) ∧
    (∀ i, (hi : i + 1 < l.length) → (treeNbrs T l[i]).length = 2) at hl
  have hhead : l.head? = some w := hl.1
  have hl_ne : l ≠ [] := by intro h; rw [h] at hhead; cases hhead
  have hl_pos : 0 < l.length := List.length_pos_of_ne_nil hl_ne
  have hl_0 : l[0]'hl_pos = w := by
    rw [← Option.some.injEq, ← List.getElem?_eq_getElem hl_pos, ← List.head?_eq_getElem?, hhead]
  subst hsome
  have hmem_all : ∀ x ∈ s :: l, x ∈ T.vertices := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hxl
    · exact hs
    · exact hl.2.1 x hxl
  have hadj_all : ∀ i, (hi : i + 1 < (s :: l).length) →
      T.toSimpleGraph.Adj (s :: l)[i] (s :: l)[i + 1] := fun i hi => by
    cases i with
    | zero =>
      change T.toSimpleGraph.Adj s (l[0]'hl_pos)
      rw [hl_0]; exact hadj
    | succ j => exact hl.2.2.1 j (by simp at hi; omega)
  have hnb_all : ∀ i, (hi : i + 2 < (s :: l).length) → (s :: l)[i + 2] ≠ (s :: l)[i] :=
    fun i hi => by
      cases i with
      | zero => exact hl.2.2.2.1 (by simp at hi; omega)
      | succ j => exact hl.2.2.2.2.1 j (by simp at hi; omega)
  let subL : List {v // v ∈ T.vertices} := (s :: l).attach.map fun ⟨x, hx⟩ => ⟨x, hmem_all x hx⟩
  have hsubL_len : subL.length = (s :: l).length := by simp [subL]
  have hsubL_get : ∀ i (hi : i < subL.length), (subL[i]'hi).1 = (s :: l)[i]'(by omega) :=
    fun i hi => by simp only [subL, List.getElem_map, List.getElem_attach]
  have hsubL_nd : subL.Nodup := by
    refine nodup_of_no_backtrack hT subL (fun i hi => ?_) (fun i hi => ?_)
    · change T.toSimpleGraph.Adj (subL[i]).1 (subL[i + 1]).1
      rw [hsubL_get i (by omega), hsubL_get (i + 1) (by omega)]
      exact hadj_all i (by omega)
    · intro heq
      have hval := congrArg Subtype.val heq
      rw [hsubL_get (i + 2) (by omega), hsubL_get i (by omega)] at hval
      exact hnb_all i (by omega) hval
  have hnd : (s :: l).Nodup := by
    have hmap : subL.map Subtype.val = s :: l := by
      simp [subL, List.map_map]
    rw [← hmap]
    exact hsubL_nd.map Subtype.val_injective
  have hlast_eq : (s :: l).reverse.headD w = l.reverse.headD w := by
    cases hlr : l.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hlr) hl_ne
    | cons b bs => simp [List.reverse_cons, hlr]
  have hdeg_last : (treeNbrs T ((s :: l).reverse.headD w)).length = 1 := by
    rw [hlast_eq]; exact hdegL
  have hdeg_int : ∀ i, (hi : 0 < i) → (hi' : i + 1 < (s :: l).length) →
      (treeNbrs T (s :: l)[i]).length = 2 := fun i hi hi' => by
    cases i with
    | zero => omega
    | succ j => exact hl.2.2.2.2.2 j (by simp at hi'; omega)
  set a := l.length
  have ha_pos : 1 ≤ a := hl_pos
  let x : Fin (a + 1) → {v // v ∈ T.vertices} := fun t =>
    ⟨(s :: l)[t.1]'(by rw [List.length_cons]; exact t.2), hmem_all _ (List.getElem_mem _)⟩
  have hx_inj : Function.Injective x := fun t₁ t₂ heq =>
    Fin.ext (hnd.getElem_inj_iff.mp (congrArg Subtype.val heq))
  have hx_adj : ∀ t : Fin a, T.induced.Adj (x t.castSucc) (x t.succ) := fun t =>
    hadj_all t.1 (by simp [a])
  let p := walkOfPath x hx_adj
  have hp_path : p.IsPath := walkOfPath_isPath x hx_inj hx_adj
  have hp_len : p.length = a := walkOfPath_length x hx_adj
  have hx0 : x 0 = ⟨s, hs⟩ := Subtype.ext rfl
  have hx1 : x ⟨1, by omega⟩ = ⟨w, hw⟩ := Subtype.ext (by change l[0]'hl_pos = w; exact hl_0)
  have hlast_val : (x ⟨a, by omega⟩).1 = l.reverse.headD w := by
    change (s :: l)[l.length] = l.reverse.headD w
    have hget : l[l.length - 1]'(by omega) = l.reverse.headD w := by
      cases hlr : l.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hlr) hl_ne
      | cons b bs =>
        have hrev : l = bs.reverse ++ [b] := by simpa using congrArg List.reverse hlr
        simp only [List.headD_cons]
        simp [hrev]
    have hcons : (s :: l)[l.length]'(by simp) = l[l.length - 1]'(by omega) := by
      have hidx : l.length = (l.length - 1) + 1 := by omega
      have h1 : ∀ (k : ℕ) (hk : k + 1 < (s :: l).length),
          (s :: l)[k + 1]'hk = l[k]'(by simp at hk; omega) := fun _ _ => rfl
      have h2 := h1 (l.length - 1) (by simp; omega)
      simpa only [← hidx] using h2
    rw [hcons, hget]
  have hdeg_s : 3 ≤ T.induced.degree ⟨s, hs⟩ := by
    rw [← treeNbrs_length_eq_degree T ⟨s, hs⟩]; exact hdegS
  have hdeg_ell : T.induced.degree (x ⟨a, by omega⟩) = 1 := by
    rw [← treeNbrs_length_eq_degree T (x ⟨a, by omega⟩), hlast_val]; exact hdegL
  have hray : IsRay T.induced a (p.copy hx0 rfl) := by
    refine ⟨⟨walk_isPath_copy hp_path hx0 rfl, by rw [SimpleGraph.Walk.length_copy, hp_len],
      ha_pos, by omega, by rw [hdeg_ell]; omega, fun i hi0 hia => ?_⟩, hdeg_s, hdeg_ell⟩
    rw [SimpleGraph.Walk.getVert_copy, walkOfPath_getVert x hx_adj i (by omega),
      ← treeNbrs_length_eq_degree]
    exact hdeg_int i hi0 (by simp; omega)
  have hrayNbr : IsRayNbrLen T.induced ⟨s, hs⟩ ⟨w, hw⟩ ((s :: l).length - 1) := by
    refine ⟨hadj, x ⟨a, by omega⟩, p.copy hx0 rfl, ?_, ?_⟩
    · simpa [a] using hray
    · rw [SimpleGraph.Walk.getVert_copy, walkOfPath_getVert x hx_adj 1 (by omega), hx1]
  refine ⟨hrayNbr, by simp; omega, hnd, hmem_all, rfl, ?_, hadj_all, hdeg_int, hdeg_last⟩
  change l[0]? = some w
  rw [← List.head?_eq_getElem?, hhead]

/-- Backward semantics of `rayEndLen` on finite trees. -/
theorem rayEndLen_of_isRayNbrLen {T : Graph} (hT : T.induced.IsTree)
    {s w : ℕ} (hs : s ∈ T.vertices) (hw : w ∈ T.vertices) {a : ℕ}
    (hrayNbr : have : T.induced.LocallyFinite := by classical infer_instance
      IsRayNbrLen T.induced ⟨s, hs⟩ ⟨w, hw⟩ a) :
    ∃ path, rayEndLen T s w = some path ∧ path.length = a + 1 := by
  classical
  rcases hrayNbr with ⟨hadj, ℓ, p, hray, hp_get1⟩
  have hpa : p.length = a := hray.1.2.1
  have ha_pos : 1 ≤ a := hray.1.2.2.1
  have ha_lt : a < (graphVerts T).length := by
    have hcard : p.support.length ≤ (graphVerts T).length := by
      have hsub : (p.support.map Subtype.val).toFinset.card ≤ (graphVerts T).toFinset.card := by
        refine Finset.card_le_card fun x hx => List.mem_toFinset.mpr ?_
        rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨v, _, rfl⟩
        exact (mem_graphVerts_iff T v.1).mpr v.2
      rw [List.toFinset_card_of_nodup (hray.1.1.support_nodup.map Subtype.val_injective),
        List.length_map, List.toFinset_card_of_nodup (graphVerts_nodup T)] at hsub
      exact hsub
    rw [SimpleGraph.Walk.length_support, hpa] at hcard
    omega
  have hfollow := followRayStep_of_ray hT hray 0 (graphVerts T).length (by omega) (by omega)
  have hgv0 : (p.getVert 0).1 = s := by simp
  have hgv1 : (p.getVert 1).1 = w := congrArg Subtype.val hp_get1
  rw [hgv0, hgv1, Nat.sub_zero] at hfollow
  simp only [Nat.zero_add] at hfollow
  refine ⟨s :: (List.range a).map (fun t => (p.getVert (1 + t)).1), ?_, by simp⟩
  unfold rayEndLen
  dsimp only
  rw [hfollow]
  have hlast_is_ell :
      ((List.range a).map fun t => (p.getVert (1 + t)).1).reverse.headD w = ℓ.1 := by
    have ha1 : a = (a - 1) + 1 := by omega
    conv_lhs => rw [ha1]
    rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.headD_cons]
    have : 1 + (a - 1) = p.length := by omega
    rw [this, SimpleGraph.Walk.getVert_length]
  rw [hlast_is_ell]
  have hdegS : 3 ≤ (treeNbrs T s).length := by
    rw [treeNbrs_length_eq_degree T ⟨s, hs⟩]; exact hray.2.1
  have hdegL : (treeNbrs T ℓ.1).length = 1 := by
    rw [treeNbrs_length_eq_degree T ℓ]; exact hray.2.2
  have hadjB : T.adjBool s w = true := (Graph.adjBool_eq_true_iff T s w).mpr hadj
  simp [hadjB, hdegS, hdegL]

theorem isRayNbrBool_eq_true_iff {T : Graph} (hT : T.induced.IsTree)
    {s w : ℕ} (hs : s ∈ T.vertices) (hw : w ∈ T.vertices) :
    have : T.induced.LocallyFinite := by classical infer_instance
    isRayNbrBool T s w = true ↔ IsRayNbr T.induced ⟨s, hs⟩ ⟨w, hw⟩ := by
  classical
  unfold isRayNbrBool
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨path, hpath⟩
    exact ⟨path.length - 1, (rayEndLen_eq_some_props hT hs hw hpath).1⟩
  · rintro ⟨a, ha⟩
    obtain ⟨path, hpath, _⟩ := rayEndLen_of_isRayNbrLen hT hs hw ha
    exact ⟨path, hpath⟩

theorem isRayNbrLenBool_eq_true_iff {T : Graph} (hT : T.induced.IsTree)
    {s w a : ℕ} (hs : s ∈ T.vertices) (hw : w ∈ T.vertices) :
    have : T.induced.LocallyFinite := by classical infer_instance
    isRayNbrLenBool T s w a = true ↔ IsRayNbrLen T.induced ⟨s, hs⟩ ⟨w, hw⟩ a := by
  classical
  unfold isRayNbrLenBool
  constructor
  · intro h
    cases hr : rayEndLen T s w with
    | none => rw [hr] at h; cases h
    | some path =>
      rw [hr] at h
      simp only [decide_eq_true_eq] at h
      have hsp := (rayEndLen_eq_some_props hT hs hw hr).1
      simpa [h] using hsp
  · intro ha
    obtain ⟨path, hpath, hlen⟩ := rayEndLen_of_isRayNbrLen hT hs hw ha
    rw [hpath]; simp [hlen]

private theorem card_filter_treeNbrs_eq {T : Graph} {s : ℕ} (hs : s ∈ T.vertices)
    (p : ℕ → Bool) (P : {v // v ∈ T.vertices} → Prop) [DecidablePred P]
    (hiff : ∀ (w : ℕ) (hw : w ∈ T.vertices), p w = true ↔ P ⟨w, hw⟩) :
    have : T.induced.LocallyFinite := by classical infer_instance
    ((treeNbrs T s).filter p).length =
      ((T.induced.neighborFinset ⟨s, hs⟩).filter P).card := by
  classical
  rw [← List.toFinset_card_of_nodup ((treeNbrs_nodup T s).filter _)]
  refine Finset.card_bij
    (fun w hw =>
      ⟨w, ((mem_treeNbrs_iff T s w).mp (List.mem_filter.mp (List.mem_toFinset.mp hw)).1).1⟩)
    (fun w hw => ?_) (fun _ _ _ _ h => congrArg Subtype.val h) (fun w hw => ?_)
  · have hmem := List.mem_filter.mp (List.mem_toFinset.mp hw)
    have hspec := (mem_treeNbrs_iff T s w).mp hmem.1
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨hspec.2, (hiff w hspec.1).mp hmem.2⟩
  · rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
    refine ⟨w.1, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨(mem_treeNbrs_iff T s w.1).mpr ⟨w.2, hw.1⟩, (hiff w.1 w.2).mpr hw.2⟩), rfl⟩

theorem isForkBool_eq_true_iff {T : Graph} (hT : T.induced.IsTree)
    {s : ℕ} (hs : s ∈ T.vertices) :
    have : T.induced.LocallyFinite := by classical infer_instance
    isForkBool T s = true ↔ IsFork T.induced ⟨s, hs⟩ := by
  classical
  unfold isForkBool; simp only [IsFork_def, IsSource_def]
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, treeNbrs_length_eq_degree T ⟨s, hs⟩,
    degnl_eq_card_filter T.induced ⟨s, hs⟩]
  have hcard := card_filter_treeNbrs_eq hs (fun w => !isRayNbrBool T s w)
    (fun w => ¬IsRayNbr T.induced ⟨s, hs⟩ w) (fun w hw => by
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        isRayNbrBool_eq_true_iff hT hs hw])
  rw [hcard]

theorem isABForkBool_eq_true_iff {T : Graph} (hT : T.induced.IsTree)
    {a b s : ℕ} (hs : s ∈ T.vertices) :
    have : T.induced.LocallyFinite := by classical infer_instance
    isABForkBool T a b s = true ↔ IsABFork T.induced a b ⟨s, hs⟩ := by
  classical
  unfold isABForkBool; simp only [IsABFork_def]
  have hdegla : ∀ c : ℕ, ((treeNbrs T s).filter fun w => isRayNbrLenBool T s w c).length =
      degla T.induced ⟨s, hs⟩ c := fun c => by
    simp only [degla_def, rayNbrsLen_def]
    exact card_filter_treeNbrs_eq hs (fun w => isRayNbrLenBool T s w c)
      (fun w => IsRayNbrLen T.induced ⟨s, hs⟩ w c)
      (fun w hw => isRayNbrLenBool_eq_true_iff hT hs hw)
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, hdegla,
      isForkBool_eq_true_iff hT hs, IsFork_def, ne_eq, not_true_eq_false, false_and, false_or,
        true_and]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, by omega⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, by omega⟩
  · simp only [hab, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, hdegla,
      isForkBool_eq_true_iff hT hs, IsFork_def, ne_eq, not_false_eq_true, true_and, false_and,
        or_false]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩; exact ⟨h1, h2, h3, h4, by omega, by omega⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, by omega, by omega⟩

end RayTracer

/-! ### 3. Primitive-Recursive Unique Tree Path (`treePath`) and BFS 2-Colouring (`bfsParity`) -/

section TreeBFS

/-- One BFS expansion round on `visited : List (ℕ × List ℕ)` storing
`(v, reversed path from root)`. -/
@[expose]
def bfsExpand (G : Graph) (visited : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  visited.foldl (fun acc entry =>
    (treeNbrs G entry.1).foldl (fun acc' z =>
      if decide (z ∈ acc'.map Prod.fst) then acc'
      else acc' ++ [(z, z :: entry.2)]) acc) visited

/-- Run `(graphVerts G).length` BFS rounds starting from `root`. -/
@[expose]
def bfsTable (G : Graph) (root : ℕ) : List (ℕ × List ℕ) :=
  (List.range (graphVerts G).length).foldl (fun vis _ => bfsExpand G vis) [(root, [root])]

/-- Unique simple path from `u` to `v` in a tree `G`, computed by BFS. -/
@[expose]
def treePath (G : Graph) (u v : ℕ) : Option (List ℕ) :=
  (bfsTable G u).findSome? fun e => if e.1 = v then some e.2.reverse else none

/-- Distance-parity 2-colouring of `G` rooted at `root`. -/
@[expose]
def bfsParity (G : Graph) (root v : ℕ) : Bool :=
  match treePath G root v with
  | some p => decide (p.length % 2 = 0)
  | none => false

theorem primrec_bfsExpand : Primrec₂ bfsExpand := by
  let S := List (ℕ × List ℕ)
  let inner (G : Graph) (entry : ℕ × List ℕ) (acc : S) : S :=
    (treeNbrs G entry.1).foldl (fun acc' z =>
      if decide (z ∈ acc'.map Prod.fst) then acc' else acc' ++ [(z, z :: entry.2)]) acc
  have hinner : Primrec₂ (fun (p : Graph × S) (q : S × (ℕ × List ℕ)) =>
      inner p.1 q.2 q.1) := by
    let Q := (Graph × S) × (S × (ℕ × List ℕ))
    have hG : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
    have hacc : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp Primrec.snd
    have hent : Primrec (fun q : Q => q.2.2) := Primrec.snd.comp Primrec.snd
    have hnbrs : Primrec (fun q : Q => treeNbrs q.1.1 q.2.2.1) :=
      primrec_treeNbrs.comp hG (Primrec.fst.comp hent)
    have hstep : Primrec₂ (fun (q : Q) (r : S × ℕ) =>
        if decide (r.2 ∈ r.1.map Prod.fst) then r.1 else r.1 ++ [(r.2, r.2 :: q.2.2.2)]) := by
      let R := Q × (S × ℕ)
      have hr1 : Primrec (fun x : R => x.2.1) := Primrec.fst.comp Primrec.snd
      have hr2 : Primrec (fun x : R => x.2.2) := Primrec.snd.comp Primrec.snd
      have hkeys : Primrec (fun x : R => x.2.1.map Prod.fst) :=
        Primrec.list_map hr1 (Primrec.fst.comp Primrec.snd).to₂
      have hmem := primrec_decide_mem hkeys hr2
      have hpath : Primrec (fun x : R => x.2.2 :: x.1.2.2.2) :=
        Primrec.list_cons.comp hr2 (Primrec.snd.comp (hent.comp Primrec.fst))
      have happ := Primrec.list_append.comp hr1
        (Primrec.list_cons.comp (hr2.pair hpath) (Primrec.const ([] : S)))
      exact (Primrec.ite (Primrec.eq.comp hmem (Primrec.const true)) hr1 happ).to₂
    exact (Primrec.list_foldl hnbrs hacc hstep).to₂
  exact (Primrec.list_foldl Primrec.snd Primrec.snd hinner).to₂

theorem primrec_bfsTable : Primrec₂ bfsTable := by
  have hstep : Primrec₂ (fun (p : Graph × ℕ) (q : List (ℕ × List ℕ) × ℕ) =>
      bfsExpand p.1 q.1) :=
    (primrec_bfsExpand.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).to₂
  have hinit : Primrec (fun p : Graph × ℕ => [(p.2, [p.2])]) :=
    Primrec.list_cons.comp
      (Primrec.snd.pair (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List ℕ))))
      (Primrec.const ([] : List (ℕ × List ℕ)))
  have hrange : Primrec (fun p : Graph × ℕ => List.range (graphVerts p.1).length) :=
    Primrec.list_range.comp (Primrec.list_length.comp (primrec_graphVerts.comp Primrec.fst))
  exact (Primrec.list_foldl hrange hinit hstep).to₂

theorem primrec_treePath : Primrec (fun p : Graph × ℕ × ℕ => treePath p.1 p.2.1 p.2.2) := by
  let Q := Graph × ℕ × ℕ
  have htbl : Primrec (fun q : Q => bfsTable q.1 q.2.1) :=
    primrec_bfsTable.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hchk : Primrec₂ (fun (q : Q) (e : ℕ × List ℕ) =>
      if e.1 = q.2.2 then some e.2.reverse else none) :=
    (Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.option_some.comp (Primrec.list_reverse.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.const (none : Option (List ℕ)))).to₂
  exact primrec_list_findSome? htbl hchk

theorem primrec_bfsParity : Primrec (fun p : Graph × ℕ × ℕ => bfsParity p.1 p.2.1 p.2.2) := by
  have h := Primrec.option_casesOn primrec_treePath (Primrec.const false)
    (Primrec.ite
      (Primrec.eq.comp
        (Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 2))
        (Primrec.const 0))
      (Primrec.const true) (Primrec.const false)).to₂
  exact h.of_eq fun p => by
    unfold bfsParity
    cases treePath p.1 p.2.1 p.2.2 with
    | none => rfl
    | some path => simp only [ite_bool_eq_decide]

private def BfsInv (G : Graph) (root : ℕ) (vis : List (ℕ × List ℕ)) : Prop :=
  (vis.map Prod.fst).Nodup ∧
  ∀ e ∈ vis,
    e.2.head? = some e.1 ∧
    e.2.reverse.head? = some root ∧
    e.2.Nodup ∧
    (∀ x ∈ e.2, x ∈ G.vertices) ∧
    (∀ x ∈ e.2, x ∈ vis.map Prod.fst) ∧
    (∀ i, (hi : i + 1 < e.2.length) → G.toSimpleGraph.Adj e.2[i] e.2[i + 1])

private theorem bfsInv_step_add {G : Graph} {root w z : ℕ} {p : List ℕ}
    {acc : List (ℕ × List ℕ)}
    (hinv : BfsInv G root acc) (he : (w, p) ∈ acc)
    (hzV : z ∈ G.vertices) (hzA : G.toSimpleGraph.Adj w z)
    (hnot : z ∉ acc.map Prod.fst) :
    BfsInv G root (acc ++ [(z, z :: p)]) := by
  have hpe := hinv.2 (w, p) he
  have hz_not_p : z ∉ p := fun hzp => hnot (hpe.2.2.2.2.1 z hzp)
  have hp_ne : p ≠ [] := by intro h; rw [h] at hpe; cases hpe.1
  have hp_0 : p[0]'(List.length_pos_of_ne_nil hp_ne) = w := by
    cases p with | nil => contradiction | cons a as => simpa using hpe.1
  refine ⟨?_, ?_⟩
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hinv.1, List.nodup_singleton z, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb; subst hb
    exact fun heq => hnot (heq ▸ ha)
  · intro e he'
    rw [List.mem_append, List.mem_singleton] at he'
    rcases he' with hacc | rfl
    · have ho := hinv.2 e hacc
      exact ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1,
        fun x hx => by rw [List.map_append]; exact List.mem_append_left _ (ho.2.2.2.2.1 x hx),
        ho.2.2.2.2.2⟩
    · refine ⟨rfl, ?_, List.nodup_cons.mpr ⟨hz_not_p, hpe.2.2.1⟩, ?_, ?_, ?_⟩
      · cases hr : p.reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hp_ne
        | cons a as =>
          have ha : some a = some root := by simpa [hr] using hpe.2.1
          simpa [List.reverse_cons, hr] using ha
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxp
        · exact hzV
        · exact hpe.2.2.2.1 x hxp
      · intro x hx
        rw [List.map_append, List.map_singleton]
        rcases List.mem_cons.mp hx with rfl | hxp
        · exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact List.mem_append_left _ (hpe.2.2.2.2.1 x hxp)
      · intro i hi
        cases i with
        | zero => simpa [hp_0] using hzA.symm
        | succ j => exact hpe.2.2.2.2.2 j (by simp at hi; omega)

private theorem bfsExpand_sub_and_inv {G : Graph} {root : ℕ} {vis : List (ℕ × List ℕ)}
    (hinv : BfsInv G root vis) :
    BfsInv G root (bfsExpand G vis) ∧
    (∀ e ∈ vis, e ∈ bfsExpand G vis) ∧
    (∀ w ∈ vis.map Prod.fst, ∀ z ∈ G.vertices, G.toSimpleGraph.Adj w z →
      z ∈ (bfsExpand G vis).map Prod.fst) := by
  have hinner : ∀ (nbrs : List ℕ) (entry : ℕ × List ℕ) (acc : List (ℕ × List ℕ)),
      BfsInv G root acc → entry ∈ acc →
      (∀ z ∈ nbrs, z ∈ G.vertices ∧ G.toSimpleGraph.Adj entry.1 z) →
      let res := nbrs.foldl (fun acc' z =>
        if decide (z ∈ acc'.map Prod.fst) then acc' else acc' ++ [(z, z :: entry.2)]) acc
      BfsInv G root res ∧ (∀ e ∈ acc, e ∈ res) ∧ (∀ z ∈ nbrs, z ∈ res.map Prod.fst) := by
    intro nbrs
    induction nbrs with
    | nil =>
      intro entry acc hacc _ _
      exact ⟨hacc, fun _ h => h, fun _ h => nomatch h⟩
    | cons z zs ih =>
      intro entry acc hacc hent hnbrs
      simp only [List.foldl_cons]
      have hz := hnbrs z (List.mem_cons_self ..)
      have hzs : ∀ z' ∈ zs, z' ∈ G.vertices ∧ G.toSimpleGraph.Adj entry.1 z' :=
        fun z' hz' => hnbrs z' (List.mem_cons_of_mem _ hz')
      by_cases hmem : z ∈ acc.map Prod.fst
      · simp only [hmem, decide_true, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := ih entry acc hacc hent hzs
        refine ⟨h1, h2, fun z' hz' => ?_⟩
        rcases List.mem_cons.mp hz' with hzeq | h'
        · subst hzeq
          rcases List.mem_map.mp hmem with ⟨e, he, rfl⟩
          exact List.mem_map_of_mem (h2 e he)
        · exact h3 z' h'
      · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hacc' := bfsInv_step_add hacc hent hz.1 hz.2 hmem
        have hent' : entry ∈ acc ++ [(z, z :: entry.2)] := List.mem_append_left _ hent
        obtain ⟨h1, h2, h3⟩ := ih entry _ hacc' hent' hzs
        refine ⟨h1, fun e he => h2 e (List.mem_append_left _ he), fun z' hz' => ?_⟩
        rcases List.mem_cons.mp hz' with hzeq | h'
        · subst hzeq
          exact List.mem_map_of_mem (h2 (z', z' :: entry.2)
            (List.mem_append_right _ (List.mem_singleton_self _)))
        · exact h3 z' h'
  have houter : ∀ (l : List (ℕ × List ℕ)) (acc : List (ℕ × List ℕ)),
      BfsInv G root acc → (∀ e ∈ l, e ∈ acc) →
      let res := l.foldl (fun acc entry =>
        (treeNbrs G entry.1).foldl (fun acc' z =>
          if decide (z ∈ acc'.map Prod.fst) then acc'
          else acc' ++ [(z, z :: entry.2)]) acc) acc
      BfsInv G root res ∧ (∀ e ∈ acc, e ∈ res) ∧
      (∀ w ∈ l.map Prod.fst, ∀ z ∈ G.vertices, G.toSimpleGraph.Adj w z →
        z ∈ res.map Prod.fst) := by
    intro l
    induction l with
    | nil =>
      intro acc hacc _
      exact ⟨hacc, fun _ h => h, fun _ h => nomatch h⟩
    | cons entry es ih =>
      intro acc hacc hsub
      simp only [List.foldl_cons]
      have hent : entry ∈ acc := hsub entry (List.mem_cons_self ..)
      have hnb : ∀ z ∈ treeNbrs G entry.1, z ∈ G.vertices ∧ G.toSimpleGraph.Adj entry.1 z :=
        fun z hz => (mem_treeNbrs_iff G entry.1 z).mp hz
      obtain ⟨h1, h2, h3⟩ := hinner (treeNbrs G entry.1) entry acc hacc hent hnb
      obtain ⟨h4, h5, h6⟩ := ih _ h1 (fun e he => h2 e (hsub e (List.mem_cons_of_mem _ he)))
      refine ⟨h4, fun e he => h5 e (h2 e he), fun w hw z hzV hzA => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hws
      · have hz_in := h3 z ((mem_treeNbrs_iff G entry.1 z).mpr ⟨hzV, hzA⟩)
        rcases List.mem_map.mp hz_in with ⟨e, he, rfl⟩
        exact List.mem_map_of_mem (h5 e he)
      · exact h6 w hws z hzV hzA
  exact houter vis vis hinv (fun _ h => h)

/-- On any finite tree `T`, `treePath T u v` succeeds for all `u, v ∈ T.vertices` and returns the
unique simple path from `u` to `v` in `T`. -/
theorem treePath_spec {T : Graph} (hT : T.induced.IsTree)
    {u v : ℕ} (hu : u ∈ T.vertices) (hv : v ∈ T.vertices) :
    ∃ p : List ℕ, treePath T u v = some p ∧
      p.head? = some u ∧ p.reverse.head? = some v ∧ p.Nodup ∧
      (∀ x ∈ p, x ∈ T.vertices) ∧
      (∀ i, (hi : i + 1 < p.length) → T.toSimpleGraph.Adj p[i] p[i + 1]) := by
  let iter (n : ℕ) := (List.range n).foldl (fun vis _ => bfsExpand T vis) [(u, [u])]
  have hiter_succ : ∀ n, iter (n + 1) = bfsExpand T (iter n) := fun n => by
    simp only [iter, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hinv_iter : ∀ n, BfsInv T u (iter n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨List.nodup_singleton u, fun e he => ?_⟩
      change e ∈ [(u, [u])] at he
      rw [List.mem_singleton] at he; subst he
      exact ⟨rfl, rfl, List.nodup_singleton u,
        fun x hx => by rw [List.mem_singleton] at hx; exact hx ▸ hu,
        fun x hx => by
          rw [List.mem_singleton] at hx; subst hx
          exact List.mem_map_of_mem (f := Prod.fst) (List.mem_singleton_self _),
        fun i hi => by simp at hi⟩
    | succ m ih =>
      rw [hiter_succ]
      exact (bfsExpand_sub_and_inv ih).1
  have hreach : ∀ (n : ℕ) (w : {x // x ∈ T.vertices}) (walk : T.induced.Walk w ⟨u, hu⟩),
      walk.length ≤ n → w.1 ∈ (iter n).map Prod.fst := by
    intro n
    induction n with
    | zero =>
      intro w walk hlen
      cases walk with
      | nil => simp [iter]
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro w walk hlen
      rw [hiter_succ]
      cases walk with
      | nil =>
        have h0 : (u, [u]) ∈ iter 0 := List.mem_singleton_self _
        have hmono : ∀ k, (u, [u]) ∈ iter k := fun k => by
          induction k with
          | zero => exact h0
          | succ j ihj =>
            rw [hiter_succ]
            exact (bfsExpand_sub_and_inv (hinv_iter j)).2.1 _ ihj
        exact List.mem_map_of_mem (f := Prod.fst)
          ((bfsExpand_sub_and_inv (hinv_iter m)).2.1 _ (hmono m))
      | @cons _ b _ hab p =>
        have hbm : b.1 ∈ (iter m).map Prod.fst := ih b p (by simp at hlen; omega)
        exact (bfsExpand_sub_and_inv (hinv_iter m)).2.2 b.1 hbm w.1 w.2 hab.symm
  obtain ⟨w0⟩ := hT.1.preconnected ⟨v, hv⟩ ⟨u, hu⟩
  let wp := w0.toPath
  have hlen_le : wp.1.length ≤ (graphVerts T).length := by
    have hsub : (wp.1.support.map Subtype.val).toFinset.card ≤ (graphVerts T).toFinset.card := by
      refine Finset.card_le_card fun x hx => List.mem_toFinset.mpr ?_
      rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨z, _, rfl⟩
      exact (mem_graphVerts_iff T z.1).mpr z.2
    rw [List.toFinset_card_of_nodup (wp.2.support_nodup.map Subtype.val_injective),
      List.length_map, SimpleGraph.Walk.length_support,
      List.toFinset_card_of_nodup (graphVerts_nodup T)] at hsub
    omega
  have hv_mem : v ∈ (bfsTable T u).map Prod.fst :=
    hreach (graphVerts T).length ⟨v, hv⟩ wp.1 hlen_le
  rcases List.mem_map.mp hv_mem with ⟨⟨w, revP⟩, hmem_tbl, hweq⟩
  dsimp only at hweq; subst w
  have hinv := hinv_iter (graphVerts T).length
  have hent := hinv.2 (v, revP) hmem_tbl
  have hfind : treePath T u v = some revP.reverse := by
    unfold treePath
    have huniq : ∀ e ∈ bfsTable T u, e.1 = v → e = (v, revP) := by
      intro e he he1
      have hnd := hinv.1
      rcases List.getElem_of_mem he with ⟨i, hi, rfl⟩
      rcases List.getElem_of_mem hmem_tbl with ⟨j, hj, heq_j⟩
      have hij : i = j := by
        have hmi : ((bfsTable T u).map Prod.fst)[i]'(by simpa using hi) =
            ((bfsTable T u).map Prod.fst)[j]'(by simpa using hj) := by
          simp only [List.getElem_map, he1, heq_j]
        exact hnd.getElem_inj_iff.mp hmi
      subst hij; exact heq_j
    have hgen : ∀ (l : List (ℕ × List ℕ)),
        (v, revP) ∈ l → (∀ e ∈ l, e.1 = v → e = (v, revP)) →
        l.findSome? (fun e => if e.1 = v then some e.2.reverse else none) =
          some revP.reverse := by
      intro l
      induction l with
      | nil => intro h _; cases h
      | cons a as ih =>
        intro hmem hu'
        simp only [List.findSome?_cons]
        by_cases ha : a.1 = v
        · have heqa := hu' a (List.mem_cons_self ..) ha
          subst heqa; simp
        · simp only [ha, ↓reduceIte]
          rcases List.mem_cons.mp hmem with rfl | htail
          · exact absurd rfl ha
          · exact ih htail (fun e he => hu' e (List.mem_cons_of_mem _ he))
    exact hgen (bfsTable T u) hmem_tbl huniq
  refine ⟨revP.reverse, hfind, hent.2.1, ?_, List.nodup_reverse.mpr hent.2.2.1,
    fun x hx => hent.2.2.2.1 x (List.mem_reverse.mp hx), ?_⟩
  · simpa using hent.1
  · intro i hi
    have hlen : revP.reverse.length = revP.length := List.length_reverse
    have hi' : i + 1 < revP.length := by omega
    rw [List.getElem_reverse, List.getElem_reverse]
    have hj : (revP.length - 1 - (i + 1)) + 1 < revP.length := by omega
    have h1 := hent.2.2.2.2.2 (revP.length - 1 - (i + 1)) hj
    have hidx : revP.length - 1 - (i + 1) + 1 = revP.length - 1 - i := by omega
    simpa only [hidx] using h1.symm

private theorem list_getElem_last_of_rev_head? {α : Type*} {p : List α} {v : α}
    (hp_ne : p ≠ []) (hlast : p.reverse.head? = some v) :
    p[p.length - 1]'(by have := List.length_pos_of_ne_nil hp_ne; omega) = v := by
  cases hpr : p.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hpr) hp_ne
  | cons b bs =>
    have hrev : p = bs.reverse ++ [b] := by simpa using congrArg List.reverse hpr
    have hb : b = v := by rw [hpr] at hlast; simpa using hlast
    rw [← hb]; simp [hrev]

/-- Uniqueness of simple paths in a tree implies that `treePath T (x 0) (x L)` returns the exact
vertex list `List.ofFn (fun i => (x i).1)` for any simple path `x` in `T`. -/
theorem treePath_eq_of_path {T : Graph} (hT : T.induced.IsTree)
    {L : ℕ} (x : Fin (L + 1) → {v // v ∈ T.vertices})
    (hx_inj : Function.Injective x)
    (hx_adj : ∀ i : Fin L, T.induced.Adj (x i.castSucc) (x i.succ)) :
    treePath T (x 0).1 (x ⟨L, Nat.lt_succ_self L⟩).1 = some (List.ofFn fun i => (x i).1) := by
  obtain ⟨p, htp, hp_head, hp_last, hp_nd, hp_mem, hp_adj⟩ :=
    treePath_spec hT (x 0).2 (x ⟨L, Nat.lt_succ_self L⟩).2
  rw [htp, Option.some.injEq]
  have hp_ne : p ≠ [] := by intro h; rw [h] at hp_head; cases hp_head
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp_ne
  set m := p.length - 1
  let y : Fin (m + 1) → {v // v ∈ T.vertices} := fun t =>
    ⟨p[t.1]'(by omega), hp_mem _ (List.getElem_mem _)⟩
  have hy_inj : Function.Injective y := fun a b hab =>
    Fin.ext (hp_nd.getElem_inj_iff.mp (congrArg Subtype.val hab))
  have hy_adj : ∀ i : Fin m, T.induced.Adj (y i.castSucc) (y i.succ) := fun i =>
    hp_adj i.1 (by omega)
  have hy0 : y 0 = x 0 := Subtype.ext (by
    change p[0]'(by omega) = (x 0).1
    cases p with | nil => contradiction | cons a as => simpa using hp_head)
  have hyL : y ⟨m, Nat.lt_succ_self m⟩ = x ⟨L, Nat.lt_succ_self L⟩ :=
    Subtype.ext (list_getElem_last_of_rev_head? hp_ne hp_last)
  let wx : T.induced.Path (x 0) (x ⟨L, Nat.lt_succ_self L⟩) :=
    ⟨walkOfPath x hx_adj, walkOfPath_isPath x hx_inj hx_adj⟩
  let wy : T.induced.Path (x 0) (x ⟨L, Nat.lt_succ_self L⟩) :=
    ⟨(walkOfPath y hy_adj).copy hy0 hyL,
      walk_isPath_copy (walkOfPath_isPath y hy_inj hy_adj) hy0 hyL⟩
  have huniq : wy.1 = wx.1 :=
    (hT.existsUnique_path (x 0) (x ⟨L, Nat.lt_succ_self L⟩)).unique wy.2 wx.2
  have hsupp : wy.1.support = wx.1.support := congrArg SimpleGraph.Walk.support huniq
  rw [SimpleGraph.Walk.support_copy, walkOfPath_support, walkOfPath_support] at hsupp
  have hmap := congrArg (List.map Subtype.val) hsupp
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, List.map_ofFn, List.map_ofFn] at hmap
  have hp_ofFn : p = List.ofFn fun i : Fin (m + 1) => (y i).1 := by
    apply List.ext_getElem (by rw [List.length_ofFn]; omega)
    intro i hi1 hi2; simp only [List.getElem_ofFn, y]
  rw [hp_ofFn]; exact hmap

/-- On any finite tree `T`, `bfsParity T r` is a proper 2-colouring of `T.induced`. -/
theorem bfsParity_ne_of_adj {T : Graph} (hT : T.induced.IsTree)
    {r u v : ℕ} (hr : r ∈ T.vertices) (hu : u ∈ T.vertices) (hv : v ∈ T.vertices)
    (hadj : T.toSimpleGraph.Adj u v) :
    bfsParity T r u ≠ bfsParity T r v := by
  obtain ⟨pu, hpu, hpu0, hpuL, hpu_nd, hpu_mem, hpu_adj⟩ := treePath_spec hT hr hu
  obtain ⟨pv, hpv, hpv0, hpvL, hpv_nd, hpv_mem, hpv_adj⟩ := treePath_spec hT hr hv
  unfold bfsParity; rw [hpu, hpv]
  have hpu_ne : pu ≠ [] := by intro h; rw [h] at hpu0; cases hpu0
  have hpv_ne : pv ≠ [] := by intro h; rw [h] at hpv0; cases hpv0
  have hpu_pos : 0 < pu.length := List.length_pos_of_ne_nil hpu_ne
  have hpv_pos : 0 < pv.length := List.length_pos_of_ne_nil hpv_ne
  have hlen_diff : pu.length = pv.length + 1 ∨ pv.length = pu.length + 1 := by
    set mu := pu.length - 1
    let xu : Fin (mu + 1) → {w // w ∈ T.vertices} := fun t =>
      ⟨pu[t.1]'(by omega), hpu_mem _ (List.getElem_mem _)⟩
    have hxu_inj : Function.Injective xu := fun a b hab =>
      Fin.ext (hpu_nd.getElem_inj_iff.mp (congrArg Subtype.val hab))
    have hxu_adj : ∀ i : Fin mu, T.induced.Adj (xu i.castSucc) (xu i.succ) := fun i =>
      hpu_adj i.1 (by omega)
    have hxu0 : xu 0 = ⟨r, hr⟩ := Subtype.ext (by
      cases pu with | nil => contradiction | cons a as => simpa [xu] using hpu0)
    have hxuL : xu ⟨mu, Nat.lt_succ_self mu⟩ = ⟨u, hu⟩ :=
      Subtype.ext (list_getElem_last_of_rev_head? hpu_ne hpuL)
    let wu : T.induced.Path ⟨r, hr⟩ ⟨u, hu⟩ :=
      ⟨(walkOfPath xu hxu_adj).copy hxu0 hxuL,
       walk_isPath_copy (walkOfPath_isPath xu hxu_inj hxu_adj) hxu0 hxuL⟩
    set mv := pv.length - 1
    let xv : Fin (mv + 1) → {w // w ∈ T.vertices} := fun t =>
      ⟨pv[t.1]'(by omega), hpv_mem _ (List.getElem_mem _)⟩
    have hxv_inj : Function.Injective xv := fun a b hab =>
      Fin.ext (hpv_nd.getElem_inj_iff.mp (congrArg Subtype.val hab))
    have hxv_adj : ∀ i : Fin mv, T.induced.Adj (xv i.castSucc) (xv i.succ) := fun i =>
      hpv_adj i.1 (by omega)
    have hxv0 : xv 0 = ⟨r, hr⟩ := Subtype.ext (by
      cases pv with | nil => contradiction | cons a as => simpa [xv] using hpv0)
    have hxvL : xv ⟨mv, Nat.lt_succ_self mv⟩ = ⟨v, hv⟩ :=
      Subtype.ext (list_getElem_last_of_rev_head? hpv_ne hpvL)
    let wv : T.induced.Path ⟨r, hr⟩ ⟨v, hv⟩ :=
      ⟨(walkOfPath xv hxv_adj).copy hxv0 hxvL,
       walk_isPath_copy (walkOfPath_isPath xv hxv_inj hxv_adj) hxv0 hxvL⟩
    have hlen_u : wu.1.length = mu := by rw [SimpleGraph.Walk.length_copy, walkOfPath_length]
    have hlen_v : wv.1.length = mv := by rw [SimpleGraph.Walk.length_copy, walkOfPath_length]
    have hadj' : T.induced.Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    by_cases hv_in : (⟨v, hv⟩ : {w // w ∈ T.vertices}) ∈ wu.1.support
    · have hu_not_wv : (⟨u, hu⟩ : {w // w ∈ T.vertices}) ∉ wv.1.support := by
        intro hu_in
        have h1 := (hT.existsUnique_path ⟨r, hr⟩ ⟨v, hv⟩).unique (wu.2.takeUntil hv_in) wv.2
        have h2 := (hT.existsUnique_path ⟨r, hr⟩ ⟨u, hu⟩).unique (wv.2.takeUntil hu_in) wu.2
        have hl1 : wv.1.length ≤ wu.1.length := by
          rw [← congrArg SimpleGraph.Walk.length h1]
          exact SimpleGraph.Walk.length_takeUntil_le_length _ _
        have hl2 : wu.1.length ≤ wv.1.length := by
          rw [← congrArg SimpleGraph.Walk.length h2]
          exact SimpleGraph.Walk.length_takeUntil_le_length _ _
        have heq_len : (wu.1.takeUntil ⟨v, hv⟩ hv_in).length = wu.1.length := by
          rw [congrArg SimpleGraph.Walk.length h1]; omega
        have hdrop_len : (wu.1.dropUntil ⟨v, hv⟩ hv_in).length = 0 := by
          have hsp := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec wu.1 hv_in)
          rw [SimpleGraph.Walk.length_append] at hsp
          omega
        have hnil := SimpleGraph.Walk.length_eq_zero_iff.mp hdrop_len
        have hvu : (⟨v, hv⟩ : {w // w ∈ T.vertices}) = ⟨u, hu⟩ :=
          SimpleGraph.Walk.Nil.eq hnil
        exact T.toSimpleGraph.ne_of_adj hadj (congrArg Subtype.val hvu).symm
      let wext : T.induced.Walk ⟨r, hr⟩ ⟨u, hu⟩ :=
        wv.1.append (SimpleGraph.Walk.cons hadj'.symm SimpleGraph.Walk.nil)
      have hwext_path : wext.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        have hsupp : wext.support = wv.1.support ++ [⟨u, hu⟩] := by
          simp [wext, SimpleGraph.Walk.support_append]
        rw [hsupp, List.nodup_append]
        exact ⟨wv.2.support_nodup, List.nodup_singleton _, fun a ha b hb => by
          rw [List.mem_singleton] at hb; subst hb; exact fun heq => hu_not_wv (heq ▸ ha)⟩
      have heq := (hT.existsUnique_path ⟨r, hr⟩ ⟨u, hu⟩).unique hwext_path wu.2
      have hlen_eq : wext.length = wu.1.length := congrArg SimpleGraph.Walk.length heq
      simp only [wext, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil, hlen_u, hlen_v] at hlen_eq
      left; omega
    · let wext : T.induced.Walk ⟨r, hr⟩ ⟨v, hv⟩ :=
        wu.1.append (SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil)
      have hwext_path : wext.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        have hsupp : wext.support = wu.1.support ++ [⟨v, hv⟩] := by
          simp [wext, SimpleGraph.Walk.support_append]
        rw [hsupp, List.nodup_append]
        exact ⟨wu.2.support_nodup, List.nodup_singleton _, fun a ha b hb => by
          rw [List.mem_singleton] at hb; subst hb; exact fun heq => hv_in (heq ▸ ha)⟩
      have heq := (hT.existsUnique_path ⟨r, hr⟩ ⟨v, hv⟩).unique hwext_path wv.2
      have hlen_eq : wext.length = wv.1.length := congrArg SimpleGraph.Walk.length heq
      simp only [wext, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil, hlen_u, hlen_v] at hlen_eq
      right; omega
  rcases hlen_diff with h | h <;> intro heq <;> simp only [decide_eq_decide] at heq <;> omega

end TreeBFS

end Papers.arxiv_2301_01696
