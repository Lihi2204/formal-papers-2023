module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Wetzels, Markus Anders, Christoph
   Garth, "Taming Horizontal Instability in Merge Trees: On the Computation of a Comprehensive
   Deformation-based Edit Distance", arXiv:2308.08484, https://arxiv.org/abs/2308.08484.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08484.MergeTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deformation-based Edit Operations on Abstract Merge Trees

Formalizes edge relabeling and edge contraction (with automatic pruning of degree-1 inner nodes
and summation of merged edge lengths) on `EdgeMergeTree V` from Section 1 of Wetzels, Anders,
and Garth (`arXiv:2308.08484`, `main.tex:449-459`), together with their persistence, ancestor,
and leaf preservation invariants.

## Main definitions

* `EdgeMergeTree.relabel`: edge relabel operation (`main.tex:451`).
* `EdgeMergeTree.CanContract`: validity predicate for edge contraction.
* `EdgeMergeTree.IsPrunedByContract`: condition under which contracting `(c, p)` prunes `p`.
* `EdgeMergeTree.contract`: deformation-based edge contraction (`main.tex:452-458`).

## Main results

* `EdgeMergeTree.relabel_totalPersistence`: total persistence shift under relabeling.
* `EdgeMergeTree.contract_totalPersistence`: edge contraction decreases total persistence by the
  contracted edge weight.
* `EdgeMergeTree.contract_isAncestor_iff` and `EdgeMergeTree.contract_isLeaf_iff`:
  contractions preserve the ancestor partial order and the leaf predicate on surviving vertices.
-/

public section

namespace Papers.arxiv_2308_08484

namespace EdgeMergeTree

variable {V : Type*} [DecidableEq V]

/-- **Edge relabel** (`main.tex:451`): change the weight of the parent edge of `c` to `w > 0`,
leaving the tree topology and all other edge weights unchanged. -/
def relabel (T : EdgeMergeTree V) (c : V) (w : ℝ) (hw : 0 < w) : EdgeMergeTree V where
  toRootedTree := T.toRootedTree
  root_deg := T.root_deg
  inner_deg := T.inner_deg
  weight := fun v ↦ if v = c then w else T.weight v
  weight_pos := fun v hv hne ↦ by
    by_cases hvc : v = c
    · simp [hvc, hw]
    · simp [hvc, T.weight_pos v hv hne]

/-- Relabeling preserves `toRootedTree`. -/
@[simp]
theorem relabel_toRootedTree (T : EdgeMergeTree V) (c : V) (w : ℝ) (hw : 0 < w) :
    (T.relabel c w hw).toRootedTree = T.toRootedTree := by rfl

/-- Relabeling preserves `verts`. -/
theorem relabel_verts (T : EdgeMergeTree V) (c : V) (w : ℝ) (hw : 0 < w) :
    (T.relabel c w hw).verts = T.verts := by rfl

/-- Relabeling preserves `root`. -/
theorem relabel_root (T : EdgeMergeTree V) (c : V) (w : ℝ) (hw : 0 < w) :
    (T.relabel c w hw).root = T.root := by rfl

/-- Weight after relabeling. -/
@[simp]
theorem relabel_weight (T : EdgeMergeTree V) (c : V) (w : ℝ) (hw : 0 < w) (v : V) :
    (T.relabel c w hw).weight v = if v = c then w else T.weight v := by rfl

/-- Relabeling `c` back to its original weight recovers `T`. -/
theorem relabel_relabel_self (T : EdgeMergeTree V) (c : V) (w : ℝ) (hw : 0 < w)
    (hpos : 0 < T.weight c) :
    (T.relabel c w hw).relabel c (T.weight c) hpos = T := by
  cases T with
  | mk toR rdeg ideg wt wpos =>
    simp only [EdgeMergeTree.relabel]
    congr 1
    funext v
    by_cases hvc : v = c <;> simp [hvc]

/-- Total persistence change under edge relabeling. -/
theorem relabel_totalPersistence (T : EdgeMergeTree V) {c : V} (hc : c ∈ T.verts)
    (hne : c ≠ T.root) (w : ℝ) (hw : 0 < w) :
    (T.relabel c w hw).totalPersistence + T.weight c = T.totalPersistence + w := by
  rw [totalPersistence_eq_sum, totalPersistence_eq_sum]
  have hmem : c ∈ T.verts.erase T.root := Finset.mem_erase.mpr ⟨hne, hc⟩
  have hverts : (T.relabel c w hw).verts = T.verts := rfl
  have hroot : (T.relabel c w hw).root = T.root := rfl
  rw [hverts, hroot, ← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hsum : ∑ x ∈ (T.verts.erase T.root).erase c, (T.relabel c w hw).weight x =
      ∑ x ∈ (T.verts.erase T.root).erase c, T.weight x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp [(Finset.mem_erase.mp hx).1]
  rw [hsum, relabel_weight]
  simp only [↓reduceIte]
  ring

/-- Validity condition for contracting edge `(c, parent c)` in `T`: `c` is a non-root vertex,
and if `parent c = root` then `c` must be a leaf (otherwise merging `c` into `root` would
give `root` degree `≥ 2`). -/
@[expose] def CanContract (T : EdgeMergeTree V) (c : V) : Prop :=
  c ∈ T.verts ∧ c ≠ T.root ∧ (T.parent c = T.root → T.IsLeaf c)

/-- Predicate indicating whether contracting `(c, parent c)` triggers pruning of `parent c`
(i.e. `c` is a leaf, `parent c ≠ root`, and `deg(parent c) = 2`; `main.tex:454-458`). -/
@[expose] def IsPrunedByContract (T : EdgeMergeTree V) (c : V) : Prop :=
  T.IsLeaf c ∧ T.parent c ≠ T.root ∧ T.deg (T.parent c) = 2

instance instDecidableIsPrunedByContract (T : EdgeMergeTree V) (c : V) :
    Decidable (T.IsPrunedByContract c) := by
  unfold IsPrunedByContract; infer_instance

/-- Explicit vertex set after contracting `c`. -/
private def contractVerts (T : EdgeMergeTree V) (c : V) : Finset V :=
  if T.IsPrunedByContract c then (T.verts.erase c).erase (T.parent c) else T.verts.erase c

/-- Explicit parent map after contracting `c`. -/
private def contractParent (T : EdgeMergeTree V) (c : V) (v : V) : V :=
  if T.IsPrunedByContract c then
    if T.parent v = T.parent c then T.parent (T.parent c) else T.parent v
  else
    if T.parent v = c then T.parent c else T.parent v

private theorem contractVerts_subset (T : EdgeMergeTree V) (c : V) :
    T.contractVerts c ⊆ T.verts := by
  unfold contractVerts
  split_ifs
  · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  · exact Finset.erase_subset _ _

/-- Helper: contracting `(c, parent c)` yields a valid `RootedTree`. -/
private def contractRooted (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c) :
    RootedTree V := by
  have hp_mem : T.parent c ∈ T.verts := T.parent_mem c hc.1
  have hroot_mem' : T.root ∈ T.contractVerts c := by
    unfold contractVerts
    by_cases hpr : T.IsPrunedByContract c
    · simp only [hpr, ↓reduceIte, Finset.mem_erase]
      exact ⟨hpr.2.1.symm, hc.2.1.symm, T.root_mem⟩
    · simp only [hpr, ↓reduceIte, Finset.mem_erase]
      exact ⟨hc.2.1.symm, T.root_mem⟩
  have hparent_root' : T.contractParent c T.root = T.root := by
    unfold contractParent
    by_cases hpr : T.IsPrunedByContract c
    · simp only [hpr, ↓reduceIte, T.parent_root, hpr.2.1.symm]
    · simp only [hpr, ↓reduceIte, T.parent_root, hc.2.1.symm]
  have hparent_mem' : ∀ v ∈ T.contractVerts c, T.contractParent c v ∈ T.contractVerts c := by
    intro v hv
    unfold contractVerts at hv ⊢
    unfold contractParent
    by_cases hpr : T.IsPrunedByContract c
    · simp only [hpr, ↓reduceIte, Finset.mem_erase] at hv ⊢
      have hpp_ne_p : T.parent (T.parent c) ≠ T.parent c := T.parent_ne_self hp_mem hpr.2.1
      have hpp_ne_c : T.parent (T.parent c) ≠ c := by
        intro heq
        have h1 := T.depth_eq_succ_parent hc.1 hc.2.1
        have h2 := T.depth_eq_succ_parent hp_mem hpr.2.1
        rw [heq] at h2
        omega
      by_cases hvp : T.parent v = T.parent c
      · simp only [hvp, ↓reduceIte]
        exact ⟨hpp_ne_p, hpp_ne_c, T.parent_mem _ hp_mem⟩
      · simp only [hvp, ↓reduceIte]
        have hvc : T.parent v ≠ c := by
          intro heq
          have hmem : v ∈ T.children c := by
            rw [RootedTree.mem_children]
            refine ⟨hv.2.2, ?_, heq⟩
            rintro rfl; rw [T.parent_root] at heq; exact hc.2.1 heq.symm
          have h0 : (T.children c).card = 0 := by
            rw [← RootedTree.deg_eq_card_children]; exact hpr.1.2.2
          rw [Finset.card_eq_zero] at h0
          rw [h0] at hmem
          exact Finset.notMem_empty v hmem
        exact ⟨hvp, hvc, T.parent_mem v hv.2.2⟩
    · simp only [hpr, ↓reduceIte, Finset.mem_erase] at hv ⊢
      by_cases hvc : T.parent v = c
      · simp only [hvc, ↓reduceIte]
        exact ⟨T.parent_ne_self hc.1 hc.2.1, hp_mem⟩
      · simp only [hvc, ↓reduceIte]
        exact ⟨hvc, T.parent_mem v hv.2⟩
  have hreaches' : ∀ v ∈ T.contractVerts c, ∃ k : ℕ, (T.contractParent c)^[k] v = T.root := by
    have hstep : ∀ v ∈ T.contractVerts c, v ≠ T.root →
        T.depth (T.contractParent c v) < T.depth v := by
      intro v hv hvr
      have hvT : v ∈ T.verts := T.contractVerts_subset c hv
      have hdp := T.depth_eq_succ_parent hvT hvr
      unfold contractParent
      by_cases hpr : T.IsPrunedByContract c
      · simp only [hpr, ↓reduceIte]
        by_cases hvp : T.parent v = T.parent c
        · simp only [hvp, ↓reduceIte]
          have hdp2 := T.depth_eq_succ_parent hp_mem hpr.2.1
          rw [hvp] at hdp; omega
        · simp only [hvp, ↓reduceIte]; omega
      · simp only [hpr, ↓reduceIte]
        by_cases hvc : T.parent v = c
        · simp only [hvc, ↓reduceIte]
          have hdc := T.depth_eq_succ_parent hc.1 hc.2.1
          rw [hvc] at hdp; omega
        · simp only [hvc, ↓reduceIte]; omega
    suffices ∀ n : ℕ, ∀ v ∈ T.contractVerts c, T.depth v ≤ n →
        ∃ k : ℕ, (T.contractParent c)^[k] v = T.root from
      fun v hv ↦ this (T.depth v) v hv le_rfl
    intro n
    induction n with
    | zero =>
      intro v hv hle
      have hvT : v ∈ T.verts := T.contractVerts_subset c hv
      exact ⟨0, (T.depth_eq_zero_iff hvT).mp (Nat.eq_zero_of_le_zero hle)⟩
    | succ n ih =>
      intro v hv hle
      by_cases hvr : v = T.root
      · exact ⟨0, hvr⟩
      · have hlt := hstep v hv hvr
        obtain ⟨k, hk⟩ := ih (T.contractParent c v) (hparent_mem' v hv) (by omega)
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  exact ⟨T.contractVerts c, T.root, hroot_mem', T.contractParent c, hparent_root',
    hparent_mem', hreaches'⟩

private theorem contractRooted_children_pruned (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c)
    (hpr : T.IsPrunedByContract c) :
    ∃ c' ∈ T.children (T.parent c), c' ≠ c ∧
      (∀ x ∈ T.children (T.parent c), x = c ∨ x = c') ∧
      (T.contractRooted c hc).children (T.parent (T.parent c)) =
        insert c' ((T.children (T.parent (T.parent c))).erase (T.parent c)) ∧
      (∀ v ∈ (T.contractRooted c hc).verts, v ≠ T.parent (T.parent c) →
        (T.contractRooted c hc).children v = T.children v) := by
  have hp_mem : T.parent c ∈ T.verts := T.parent_mem c hc.1
  have hc_mem_ch : c ∈ T.children (T.parent c) := RootedTree.mem_children.mpr ⟨hc.1, hc.2.1, rfl⟩
  have hcard2 : (T.children (T.parent c)).card = 2 := by
    rw [← RootedTree.deg_eq_card_children]; exact hpr.2.2
  have herase_card : ((T.children (T.parent c)).erase c).card = 1 := by
    rw [Finset.card_erase_of_mem hc_mem_ch, hcard2]
  obtain ⟨c', hc'_eq⟩ := Finset.card_eq_one.mp herase_card
  have hc'_mem_erase : c' ∈ (T.children (T.parent c)).erase c := by
    rw [hc'_eq]; exact Finset.mem_singleton_self c'
  have hc'_ne : c' ≠ c := (Finset.mem_erase.mp hc'_mem_erase).1
  have hc'_mem : c' ∈ T.children (T.parent c) := (Finset.mem_erase.mp hc'_mem_erase).2
  have hall : ∀ x ∈ T.children (T.parent c), x = c ∨ x = c' := by
    intro x hx
    by_cases hxc : x = c
    · exact Or.inl hxc
    · right
      have : x ∈ (T.children (T.parent c)).erase c := Finset.mem_erase.mpr ⟨hxc, hx⟩
      rw [hc'_eq, Finset.mem_singleton] at this
      exact this
  have hc'_ne_p : c' ≠ T.parent c := by
    have hmem := RootedTree.mem_children.mp hc'_mem
    intro heq; rw [heq] at hmem; exact T.parent_ne_self hp_mem hpr.2.1 hmem.2.2
  refine ⟨c', hc'_mem, hc'_ne, hall, ?_, ?_⟩
  · ext x
    simp only [RootedTree.mem_children, contractRooted, contractVerts, contractParent, hpr,
      ↓reduceIte, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hxp, hxc, hxT⟩, hxr, hpar⟩
      by_cases htx : T.parent x = T.parent c
      · left
        have hxch : x ∈ T.children (T.parent c) := RootedTree.mem_children.mpr ⟨hxT, hxr, htx⟩
        exact (hall x hxch).resolve_left hxc
      · right
        simp only [htx, ↓reduceIte] at hpar
        exact ⟨hxp, hxT, hxr, hpar⟩
    · rintro (rfl | ⟨hxp, hxT, hxr, hpar⟩)
      · have hc' := RootedTree.mem_children.mp hc'_mem
        exact ⟨⟨hc'_ne_p, hc'_ne, hc'.1⟩, hc'.2.1, by simp [hc'.2.2]⟩
      · have hxc : x ≠ c := by
          rintro rfl
          exact T.parent_ne_self hp_mem hpr.2.1 hpar.symm
        have htx : T.parent x ≠ T.parent c := by
          intro htx
          rw [htx] at hpar
          exact T.parent_ne_self hp_mem hpr.2.1 hpar.symm
        exact ⟨⟨hxp, hxc, hxT⟩, hxr, by simp only [htx, ↓reduceIte]; exact hpar⟩
  · intro v hv hne_pp
    have hv' : v ≠ T.parent c ∧ v ≠ c ∧ v ∈ T.verts := by
      simpa [contractRooted, contractVerts, hpr] using hv
    ext x
    simp only [RootedTree.mem_children, contractRooted, contractVerts, contractParent, hpr,
      ↓reduceIte, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, _, hxT⟩, hxr, hpar⟩
      by_cases htx : T.parent x = T.parent c
      · simp only [htx, ↓reduceIte] at hpar
        exact absurd hpar.symm hne_pp
      · simp only [htx, ↓reduceIte] at hpar
        exact ⟨hxT, hxr, hpar⟩
    · rintro ⟨hxT, hxr, hpar⟩
      have hxp : x ≠ T.parent c := by rintro rfl; exact hne_pp hpar.symm
      have hxc : x ≠ c := by rintro rfl; exact hv'.1 hpar.symm
      exact ⟨⟨hxp, hxc, hxT⟩, hxr, by simp [hpar, hv'.1]⟩

private theorem contractRooted_children_not_pruned (T : EdgeMergeTree V) (c : V)
    (hc : T.CanContract c) (hnpr : ¬ T.IsPrunedByContract c) :
    (T.contractRooted c hc).children (T.parent c) =
      ((T.children (T.parent c)).erase c) ∪ T.children c ∧
    (∀ v ∈ (T.contractRooted c hc).verts, v ≠ T.parent c →
      (T.contractRooted c hc).children v = T.children v) := by
  constructor
  · ext x
    simp only [RootedTree.mem_children, contractRooted, contractVerts, contractParent, hnpr,
      ↓reduceIte, Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨⟨hxc, hxT⟩, hxr, hpar⟩
      by_cases htc : T.parent x = c
      · exact Or.inr ⟨hxT, hxr, htc⟩
      · simp only [htc, ↓reduceIte] at hpar
        exact Or.inl ⟨hxc, hxT, hxr, hpar⟩
    · rintro (⟨hxc, hxT, hxr, hpar⟩ | ⟨hxT, hxr, htc⟩)
      · exact ⟨⟨hxc, hxT⟩, hxr, by simp [hpar, T.parent_ne_self hc.1 hc.2.1]⟩
      · have hxc : x ≠ c := by rintro rfl; exact T.parent_ne_self hc.1 hc.2.1 htc
        exact ⟨⟨hxc, hxT⟩, hxr, by simp [htc]⟩
  · intro v hv hne_p
    have hv' : v ≠ c ∧ v ∈ T.verts := by
      simpa [contractRooted, contractVerts, hnpr] using hv
    ext x
    simp only [RootedTree.mem_children, contractRooted, contractVerts, contractParent, hnpr,
      ↓reduceIte, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hxT⟩, hxr, hpar⟩
      by_cases htc : T.parent x = c
      · simp only [htc, ↓reduceIte] at hpar
        exact absurd hpar.symm hne_p
      · simp only [htc, ↓reduceIte] at hpar
        exact ⟨hxT, hxr, hpar⟩
    · rintro ⟨hxT, hxr, hpar⟩
      have hxc : x ≠ c := by rintro rfl; exact hne_p hpar.symm
      exact ⟨⟨hxc, hxT⟩, hxr, by simp [hpar, hv'.1]⟩

/-- **Edge contraction** (`main.tex:452-458`): contract `(c, parent c)` in `T`, automatically
pruning `parent c` and summing its two remaining incident edge weights when `c` is a leaf whose
non-root parent has degree `2`. -/
def contract (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c) : EdgeMergeTree V where
  toRootedTree := T.contractRooted c hc
  root_deg := by
    have hT_ne1 : T.verts.card ≠ 1 := by
      intro h1
      have hsub : ({T.root, c} : Finset V) ⊆ T.verts := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact T.root_mem
        · exact hc.1
      have h2 : 2 ≤ T.verts.card := by
        calc 2 = ({T.root, c} : Finset V).card := (Finset.card_pair hc.2.1.symm).symm
          _ ≤ T.verts.card := Finset.card_le_card hsub
      omega
    have hT_rdeg : (T.children T.root).card = 1 := by
      rw [← RootedTree.deg_eq_card_children]; exact T.root_deg.resolve_left hT_ne1
    have hcr : (T.contractRooted c hc).root = T.root := rfl
    by_cases hpr : T.IsPrunedByContract c
    · right
      obtain ⟨c', hc'_mem, _, _, hch_pp, hch_other⟩ := T.contractRooted_children_pruned c hc hpr
      rw [RootedTree.deg_eq_card_children, hcr]
      by_cases hpp : T.parent (T.parent c) = T.root
      · rw [← hpp, hch_pp]
        have hp_in : T.parent c ∈ T.children (T.parent (T.parent c)) :=
          RootedTree.mem_children.mpr ⟨T.parent_mem c hc.1, hpr.2.1, rfl⟩
        have hc'_not : c' ∉ (T.children (T.parent (T.parent c))).erase (T.parent c) := by
          intro hmem
          have hc'1 := (RootedTree.mem_children.mp (Finset.mem_erase.mp hmem).2).2.2
          have hc'2 := (RootedTree.mem_children.mp hc'_mem).2.2
          rw [hc'2] at hc'1
          exact T.parent_ne_self (T.parent_mem c hc.1) hpr.2.1 hc'1.symm
        rw [Finset.card_insert_of_notMem hc'_not, Finset.card_erase_of_mem hp_in, hpp]
        omega
      · rw [hch_other T.root (T.contractRooted c hc).root_mem (Ne.symm hpp)]
        exact hT_rdeg
    · obtain ⟨_, hch_other⟩ := T.contractRooted_children_not_pruned c hc hpr
      by_cases hproot : T.parent c = T.root
      · left
        have hleaf : T.IsLeaf c := hc.2.2 hproot
        have hverts : (T.contractRooted c hc).verts = {T.root} := by
          ext x
          simp only [contractRooted, contractVerts, hpr, ↓reduceIte, Finset.mem_erase,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hxc, hxT⟩
            by_contra hxr
            have hdepth_pos : 0 < T.depth x := by
              by_contra h0
              exact hxr ((T.depth_eq_zero_iff hxT).mp (by omega))
            let y := T.parent^[T.depth x - 1] x
            have hyT : y ∈ T.verts := T.iterate_parent_mem hxT (T.depth x - 1)
            have hy_ne : y ≠ T.root := T.iterate_parent_ne_root_of_lt_depth hxT (by omega)
            have hy_par : T.parent y = T.root := by
              change T.parent (T.parent^[T.depth x - 1] x) = T.root
              rw [← Function.iterate_succ_apply' T.parent]
              have hs : (T.depth x - 1).succ = T.depth x := by omega
              rw [hs]
              exact T.iterate_parent_depth hxT
            have hy_ch : y ∈ T.children T.root :=
              RootedTree.mem_children.mpr ⟨hyT, hy_ne, hy_par⟩
            have hc_ch : c ∈ T.children T.root :=
              RootedTree.mem_children.mpr ⟨hc.1, hc.2.1, hproot⟩
            have hyc : y = c := by
              obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hT_rdeg
              rw [hz, Finset.mem_singleton] at hy_ch hc_ch
              rw [hy_ch, hc_ch]
            by_cases hdx1 : T.depth x = 1
            · simp only [y, hdx1, Nat.sub_self, Function.iterate_zero, id_eq] at hyc
              exact hxc hyc
            · let z := T.parent^[T.depth x - 2] x
              have hzT : z ∈ T.verts := T.iterate_parent_mem hxT (T.depth x - 2)
              have hz_ne : z ≠ T.root := T.iterate_parent_ne_root_of_lt_depth hxT (by omega)
              have hz_par : T.parent z = c := by
                rw [← hyc]
                change T.parent (T.parent^[T.depth x - 2] x) = T.parent^[T.depth x - 1] x
                rw [← Function.iterate_succ_apply' T.parent]
                congr 1; omega
              have hz_ch : z ∈ T.children c := RootedTree.mem_children.mpr ⟨hzT, hz_ne, hz_par⟩
              have h0 : (T.children c).card = 0 := by
                rw [← RootedTree.deg_eq_card_children]; exact hleaf.2.2
              rw [Finset.card_eq_zero] at h0
              rw [h0] at hz_ch
              exact Finset.notMem_empty z hz_ch
          · rintro rfl; exact ⟨hc.2.1.symm, T.root_mem⟩
        rw [hverts, Finset.card_singleton]
      · right
        rw [RootedTree.deg_eq_card_children, hcr]
        rw [hch_other T.root (T.contractRooted c hc).root_mem (Ne.symm hproot)]
        exact hT_rdeg
  inner_deg := by
    intro v hv hvr
    have hp_mem : T.parent c ∈ T.verts := T.parent_mem c hc.1
    have hvT : v ∈ T.verts := T.contractVerts_subset c hv
    by_cases hpr : T.IsPrunedByContract c
    · obtain ⟨c', hc'_mem, _, _, hch_pp, hch_other⟩ := T.contractRooted_children_pruned c hc hpr
      rw [RootedTree.deg_eq_card_children]
      by_cases hvpp : v = T.parent (T.parent c)
      · rw [hvpp, hch_pp]
        have hp_in : T.parent c ∈ T.children (T.parent (T.parent c)) :=
          RootedTree.mem_children.mpr ⟨hp_mem, hpr.2.1, rfl⟩
        have hc'_not : c' ∉ (T.children (T.parent (T.parent c))).erase (T.parent c) := by
          intro hmem
          have hc'1 := (RootedTree.mem_children.mp (Finset.mem_erase.mp hmem).2).2.2
          have hc'2 := (RootedTree.mem_children.mp hc'_mem).2.2
          rw [hc'2] at hc'1
          exact T.parent_ne_self hp_mem hpr.2.1 hc'1.symm
        rw [Finset.card_insert_of_notMem hc'_not, Finset.card_erase_of_mem hp_in]
        have hne1 := T.inner_deg (T.parent (T.parent c)) (T.parent_mem _ hp_mem) (hvpp ▸ hvr)
        have hpos : 0 < (T.children (T.parent (T.parent c))).card := Finset.card_pos.mpr ⟨_, hp_in⟩
        rw [RootedTree.deg_eq_card_children] at hne1
        omega
      · rw [hch_other v hv hvpp, ← RootedTree.deg_eq_card_children]
        exact T.inner_deg v hvT hvr
    · obtain ⟨hch_p, hch_other⟩ := T.contractRooted_children_not_pruned c hc hpr
      rw [RootedTree.deg_eq_card_children]
      by_cases hvp : v = T.parent c
      · rw [hvp, hch_p]
        have hc_in : c ∈ T.children (T.parent c) := RootedTree.mem_children.mpr ⟨hc.1, hc.2.1, rfl⟩
        have hdisj : Disjoint ((T.children (T.parent c)).erase c) (T.children c) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have h1 := (RootedTree.mem_children.mp (Finset.mem_erase.mp hx1).2).2.2
          have h2 := (RootedTree.mem_children.mp hx2).2.2
          rw [h1] at h2
          exact T.parent_ne_self hc.1 hc.2.1 h2
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hc_in]
        have hp_ne_root : T.parent c ≠ T.root := hvp ▸ hvr
        have hp_ne1 := T.inner_deg (T.parent c) hp_mem hp_ne_root
        have hp_pos : 1 ≤ (T.children (T.parent c)).card := Finset.card_pos.mpr ⟨c, hc_in⟩
        have hc_ne1 := T.inner_deg c hc.1 hc.2.1
        rw [RootedTree.deg_eq_card_children] at hp_ne1 hc_ne1
        by_cases hc0 : (T.children c).card = 0
        · have hp_ne2 : (T.children (T.parent c)).card ≠ 2 := fun h2 ↦
            hpr ⟨⟨hc.1, hc.2.1, by rw [RootedTree.deg_eq_card_children]; exact hc0⟩, hp_ne_root,
              by rw [RootedTree.deg_eq_card_children]; exact h2⟩
          omega
        · omega
      · rw [hch_other v hv hvp, ← RootedTree.deg_eq_card_children]
        exact T.inner_deg v hvT hvr
  weight :=
    if T.IsPrunedByContract c then
      fun v ↦ if T.parent v = T.parent c then T.weight (T.parent c) + T.weight v else T.weight v
    else
      T.weight
  weight_pos := by
    intro v hv hvr
    have hvT : v ∈ T.verts := T.contractVerts_subset c hv
    by_cases hpr : T.IsPrunedByContract c
    · simp only [hpr, ↓reduceIte]
      by_cases hvp : T.parent v = T.parent c
      · simp only [hvp, ↓reduceIte]
        have h1 := T.weight_pos (T.parent c) (T.parent_mem c hc.1) hpr.2.1
        have h2 := T.weight_pos v hvT hvr
        linarith
      · simp only [hvp, ↓reduceIte]
        exact T.weight_pos v hvT hvr
    · simp only [hpr, ↓reduceIte]
      exact T.weight_pos v hvT hvr

/-- The root is preserved by `contract`. -/
@[simp]
theorem contract_root (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c) :
    (T.contract c hc).root = T.root := by rfl

/-- The vertex set of `T.contract c hc`. -/
theorem contract_verts (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c) :
    (T.contract c hc).verts =
      if T.IsPrunedByContract c then (T.verts.erase c).erase (T.parent c)
      else T.verts.erase c := by rfl

/-- Surviving vertices of `T.contract c hc` are a subset of `T.verts`. -/
theorem contract_verts_subset (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c) :
    (T.contract c hc).verts ⊆ T.verts :=
  T.contractVerts_subset c

/-- `c` is removed by `T.contract c hc`. -/
theorem notMem_contract_verts (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c) :
    c ∉ (T.contract c hc).verts := by
  rw [contract_verts]
  split_ifs
  · intro h; exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  · exact Finset.notMem_erase c T.verts

/-- Contraction strictly decreases vertex count. -/
theorem contract_verts_card_lt (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c) :
    (T.contract c hc).verts.card < T.verts.card := by
  refine Finset.card_lt_card ⟨T.contract_verts_subset c hc, ?_⟩
  intro hsub
  exact T.notMem_contract_verts c hc (hsub hc.1)

/-- The parent map of `T.contract c hc`. -/
theorem contract_parent (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c) (v : V) :
    (T.contract c hc).parent v =
      if T.IsPrunedByContract c then
        if T.parent v = T.parent c then T.parent (T.parent c) else T.parent v
      else
        if T.parent v = c then T.parent c else T.parent v := by rfl

/-- The edge weight function of `T.contract c hc`. -/
theorem contract_weight (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c) (v : V) :
    (T.contract c hc).weight v =
      if T.IsPrunedByContract c then
        if T.parent v = T.parent c then T.weight (T.parent c) + T.weight v else T.weight v
      else
        T.weight v := by
  by_cases hpr : T.IsPrunedByContract c <;> simp [contract, hpr]

/-- Contracting edge `(c, parent c)` decreases total persistence by exactly `T.weight c`
(`main.tex:452-458`). -/
theorem contract_totalPersistence (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c) :
    (T.contract c hc).totalPersistence + T.weight c = T.totalPersistence := by
  rw [totalPersistence_eq_sum, totalPersistence_eq_sum]
  by_cases hpr : T.IsPrunedByContract c
  · obtain ⟨c', hc'_mem, hc'_ne, hall, _, _⟩ := T.contractRooted_children_pruned c hc hpr
    have hc'_T : c' ∈ T.verts := (RootedTree.mem_children.mp hc'_mem).1
    have hc'_nr : c' ≠ T.root := (RootedTree.mem_children.mp hc'_mem).2.1
    have hc'_par : T.parent c' = T.parent c := (RootedTree.mem_children.mp hc'_mem).2.2
    have hp_mem : T.parent c ∈ T.verts := T.parent_mem c hc.1
    have hc'_ne_p : c' ≠ T.parent c := by
      intro heq; rw [heq] at hc'_par; exact T.parent_ne_self hp_mem hpr.2.1 hc'_par
    have hverts_eq : (T.contract c hc).verts.erase T.root =
        ((T.verts.erase T.root).erase c).erase (T.parent c) := by
      ext x
      simp only [contract_verts, hpr, ↓reduceIte, Finset.mem_erase]
      tauto
    rw [contract_root, hverts_eq]
    have hc'_in : c' ∈ ((T.verts.erase T.root).erase c).erase (T.parent c) := by
      simp [hc'_ne_p, hc'_ne, hc'_nr, hc'_T]
    rw [← Finset.add_sum_erase _ _ hc'_in]
    have hrest : ∑ x ∈ (((T.verts.erase T.root).erase c).erase (T.parent c)).erase c',
        (T.contract c hc).weight x =
        ∑ x ∈ (((T.verts.erase T.root).erase c).erase (T.parent c)).erase c', T.weight x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp only [Finset.mem_erase] at hx
      rw [contract_weight]
      simp only [hpr, ↓reduceIte]
      have hxp : T.parent x ≠ T.parent c := by
        intro heq
        have hxch : x ∈ T.children (T.parent c) :=
          RootedTree.mem_children.mpr ⟨hx.2.2.2.2, hx.2.2.2.1, heq⟩
        rcases hall x hxch with rfl | rfl
        · exact hx.2.2.1 rfl
        · exact hx.1 rfl
      simp [hxp]
    rw [hrest, contract_weight]
    simp only [hpr, hc'_par, ↓reduceIte]
    have hc_in : c ∈ T.verts.erase T.root := Finset.mem_erase.mpr ⟨hc.2.1, hc.1⟩
    have hp_in : T.parent c ∈ (T.verts.erase T.root).erase c :=
      Finset.mem_erase.mpr ⟨T.parent_ne_self hc.1 hc.2.1, Finset.mem_erase.mpr ⟨hpr.2.1, hp_mem⟩⟩
    conv_rhs =>
      rw [← Finset.add_sum_erase _ _ hc_in, ← Finset.add_sum_erase _ _ hp_in,
        ← Finset.add_sum_erase _ _ hc'_in]
    ring
  · have hverts_eq : (T.contract c hc).verts.erase T.root = (T.verts.erase T.root).erase c := by
      ext x
      simp only [contract_verts, hpr, ↓reduceIte, Finset.mem_erase]
      tauto
    rw [contract_root, hverts_eq]
    have hsum : ∑ x ∈ (T.verts.erase T.root).erase c, (T.contract c hc).weight x =
        ∑ x ∈ (T.verts.erase T.root).erase c, T.weight x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [contract_weight]
      simp only [hpr, ↓reduceIte]
    rw [hsum]
    have hc_in : c ∈ T.verts.erase T.root := Finset.mem_erase.mpr ⟨hc.2.1, hc.1⟩
    rw [add_comm, Finset.add_sum_erase _ _ hc_in]

/-- Contraction preserves the ancestor relation in both directions on surviving vertices. -/
theorem contract_isAncestor_iff (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c)
    {u v : V} (hu : u ∈ (T.contract c hc).verts) (hv : v ∈ (T.contract c hc).verts) :
    (T.contract c hc).IsAncestor u v ↔ T.IsAncestor u v := by
  constructor
  · intro hanc
    rcases RootedTree.isAncestor_iff.mp hanc with ⟨_, _, k, hk⟩
    suffices ∀ m : ℕ, ∀ x ∈ (T.contract c hc).verts,
        T.IsAncestor ((T.contract c hc).parent^[m] x) x by
      rw [← hk]
      exact this k v hv
    intro m
    induction m with
    | zero => intro x hx; exact T.isAncestor_refl (T.contract_verts_subset c hc hx)
    | succ m ih =>
      intro x hx
      rw [Function.iterate_succ_apply]
      have hpar_mem := (T.contract c hc).parent_mem x hx
      have h1 := ih ((T.contract c hc).parent x) hpar_mem
      have h2 : T.IsAncestor ((T.contract c hc).parent x) x := by
        have hxT := T.contract_verts_subset c hc hx
        rw [contract_parent]
        by_cases hpr : T.IsPrunedByContract c
        · simp only [hpr, ↓reduceIte]
          by_cases hxp : T.parent x = T.parent c
          · simp only [hxp, ↓reduceIte]
            exact (T.parent_isAncestor (T.parent_mem c hc.1)).trans
              (by rw [← hxp]; exact T.parent_isAncestor hxT)
          · simp only [hxp, ↓reduceIte]
            exact T.parent_isAncestor hxT
        · simp only [hpr, ↓reduceIte]
          by_cases hxc : T.parent x = c
          · simp only [hxc, ↓reduceIte]
            exact (T.parent_isAncestor hc.1).trans
              (by rw [← hxc]; exact T.parent_isAncestor hxT)
          · simp only [hxc, ↓reduceIte]
            exact T.parent_isAncestor hxT
      exact h1.trans h2
  · intro hanc
    suffices ∀ k : ℕ, ∀ x ∈ (T.contract c hc).verts,
        T.parent^[k] x = u → (T.contract c hc).IsAncestor u x by
      rcases RootedTree.isAncestor_iff.mp hanc with ⟨_, _, k, hk⟩
      exact this k v hv hk
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hx hk
      cases k with
      | zero =>
        change x = u at hk
        subst hk
        exact (T.contract c hc).isAncestor_refl hx
      | succ k' =>
        have hxT := T.contract_verts_subset c hc hx
        rw [Function.iterate_succ_apply] at hk
        by_cases hpx_in : T.parent x ∈ (T.contract c hc).verts
        · have hstep : (T.contract c hc).parent x = T.parent x := by
            rw [contract_parent]
            by_cases hpr : T.IsPrunedByContract c
            · simp only [hpr, ↓reduceIte]
              have hne : T.parent x ≠ T.parent c := by
                intro heq
                rw [heq, contract_verts] at hpx_in
                simp only [hpr, ↓reduceIte] at hpx_in
                exact Finset.notMem_erase _ _ hpx_in
              simp [hne]
            · simp only [hpr, ↓reduceIte]
              have hne : T.parent x ≠ c := by
                intro heq
                rw [heq, contract_verts] at hpx_in
                simp only [hpr, ↓reduceIte] at hpx_in
                exact Finset.notMem_erase _ _ hpx_in
              simp [hne]
          have h1 := ih k' (Nat.lt_succ_self k') (T.parent x) hpx_in hk
          exact h1.trans (by rw [← hstep]; exact (T.contract c hc).parent_isAncestor hx)
        · cases k' with
          | zero =>
            change T.parent x = u at hk
            rw [hk] at hpx_in
            exact absurd hu hpx_in
          | succ k'' =>
            rw [Function.iterate_succ_apply] at hk
            have hstep : (T.contract c hc).parent x = T.parent (T.parent x) := by
              rw [contract_parent]
              by_cases hpr : T.IsPrunedByContract c
              · simp only [hpr, ↓reduceIte]
                have hpx_eq : T.parent x = T.parent c := by
                  rw [contract_verts] at hpx_in
                  simp only [hpr, ↓reduceIte, Finset.mem_erase] at hpx_in
                  by_contra hne
                  have hpx_ne_c : T.parent x ≠ c := by
                    intro heq
                    have hx_ne_r : x ≠ T.root := by
                      rintro rfl; rw [T.parent_root] at heq; exact hc.2.1 heq.symm
                    have hx_ch : x ∈ T.children c :=
                      RootedTree.mem_children.mpr ⟨hxT, hx_ne_r, heq⟩
                    have h0 : (T.children c).card = 0 := by
                      rw [← RootedTree.deg_eq_card_children]; exact hpr.1.2.2
                    rw [Finset.card_eq_zero] at h0
                    rw [h0] at hx_ch
                    exact Finset.notMem_empty x hx_ch
                  exact hpx_in ⟨hne, hpx_ne_c, T.parent_mem x hxT⟩
                simp [hpx_eq]
              · simp only [hpr, ↓reduceIte]
                have hpx_eq : T.parent x = c := by
                  rw [contract_verts] at hpx_in
                  simp only [hpr, ↓reduceIte, Finset.mem_erase] at hpx_in
                  by_contra hne
                  exact hpx_in ⟨hne, T.parent_mem x hxT⟩
                simp [hpx_eq]
            have hpp_in : T.parent (T.parent x) ∈ (T.contract c hc).verts := by
              rw [← hstep]; exact (T.contract c hc).parent_mem x hx
            have h1 := ih k'' (by omega) (T.parent (T.parent x)) hpp_in hk
            exact h1.trans (by rw [← hstep]; exact (T.contract c hc).parent_isAncestor hx)

/-- Contraction preserves the leaf predicate in both directions on surviving vertices. -/
theorem contract_isLeaf_iff (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c)
    {v : V} (hv : v ∈ (T.contract c hc).verts) :
    (T.contract c hc).IsLeaf v ↔ T.IsLeaf v := by
  have hvT := T.contract_verts_subset c hc hv
  by_cases hvr : v = T.root
  · simp [RootedTree.isLeaf_iff, hvr]
  · simp only [RootedTree.isLeaf_iff, hv, hvT, contract_root, true_and]
    refine and_congr_right fun _ ↦ ?_
    rw [RootedTree.deg_eq_card_children, RootedTree.deg_eq_card_children]
    by_cases hpr : T.IsPrunedByContract c
    · obtain ⟨c', _, _, _, hch_pp, hch_other⟩ := T.contractRooted_children_pruned c hc hpr
      by_cases hvpp : v = T.parent (T.parent c)
      · rw [hvpp]
        change ((T.contractRooted c hc).children (T.parent (T.parent c))).card = 0 ↔
          (T.children (T.parent (T.parent c))).card = 0
        rw [hch_pp]
        have hp_in : T.parent c ∈ T.children (T.parent (T.parent c)) :=
          RootedTree.mem_children.mpr ⟨T.parent_mem c hc.1, hpr.2.1, rfl⟩
        have h1 : (insert c' ((T.children (T.parent (T.parent c))).erase (T.parent c))).card ≠ 0 :=
          Finset.card_ne_zero.mpr ⟨c', Finset.mem_insert_self _ _⟩
        have h2 : (T.children (T.parent (T.parent c))).card ≠ 0 :=
          Finset.card_ne_zero.mpr ⟨T.parent c, hp_in⟩
        exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
      · change ((T.contractRooted c hc).children v).card = 0 ↔ (T.children v).card = 0
        rw [hch_other v hv hvpp]
    · obtain ⟨hch_p, hch_other⟩ := T.contractRooted_children_not_pruned c hc hpr
      by_cases hvp : v = T.parent c
      · rw [hvp]
        change ((T.contractRooted c hc).children (T.parent c)).card = 0 ↔
          (T.children (T.parent c)).card = 0
        rw [hch_p]
        have hc_in : c ∈ T.children (T.parent c) :=
          RootedTree.mem_children.mpr ⟨hc.1, hc.2.1, rfl⟩
        have hp_ne_r : T.parent c ≠ T.root := hvp ▸ hvr
        have hp_ne1 := T.inner_deg (T.parent c) (T.parent_mem c hc.1) hp_ne_r
        have hp_pos : 1 ≤ (T.children (T.parent c)).card := Finset.card_pos.mpr ⟨c, hc_in⟩
        have h2 : (T.children (T.parent c)).card ≠ 0 := by omega
        have h1 : (((T.children (T.parent c)).erase c) ∪ T.children c).card ≠ 0 := by
          intro h0
          rw [Finset.card_eq_zero, Finset.union_eq_empty] at h0
          have hp_eq1 : ((T.children (T.parent c)).erase c).card = 0 := by rw [h0.1]; rfl
          rw [Finset.card_erase_of_mem hc_in] at hp_eq1
          rw [RootedTree.deg_eq_card_children] at hp_ne1
          omega
        exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
      · change ((T.contractRooted c hc).children v).card = 0 ↔ (T.children v).card = 0
        rw [hch_other v hv hvp]

end EdgeMergeTree

end Papers.arxiv_2308_08484
