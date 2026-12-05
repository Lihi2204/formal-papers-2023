module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Geir Agnarsson, Elie Alhajjar, and
Aleyah Dawkins, "On locally finite ordered rooted trees and their rooted subtrees",
arXiv:2312.11379 (v1), https://arxiv.org/abs/2312.11379v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2312_11379.KaryTrees
public import Papers.arxiv_2312_11379.LFORTreeStructure
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/-!
# Finite-Width Leaf Stabilization and the Ray-with-Leaf Counterexample

General truncation leaf characterization, asymptotic leaf count identity $\lambda(\mathbf{T}) =
w(\mathbf{T})$ on finite-width LFOR-trees, finiteness of `f`-vertices and maximal `f`-vertices,
and the minimal finite-width counterexample `rayWithLeafORTree` refuting the unadjusted degree
claim $\lambda(\mathbf{T})$ in `\label{prp:s-poly-LFOR}` and `\label{thm:LFOR-thin-poly}` for
Sections 3.2 and 4 of Agnarsson, Alhajjar, and Dawkins (`arXiv:2312.11379v1`), proved under
standard Lean axioms.

## Main declarations

- In `Papers.arxiv_2312_11379.ORTree`: `trunc_leaves_eq`,
  `IsLFORTree.monotone_trunc_leafCount`, `IsLFORTree.finite_maximalFVertices_of_width_ne_top`,
  `IsLFORTree.finite_isFVertex_of_width_ne_top`,
  `IsLFORTree.eventually_trunc_leafCount_eq_width`, `IsLFORTree.asympLeafCount_eq_width`,
  `IsLFORTree.thin_and_finite_maximalFVertices_of_width_ne_top`
- In `Papers.arxiv_2312_11379`: `rayWithLeafDepth`, `rayWithLeafParent`,
  `rayWithLeafORTree`, `isLFORTree_rayWithLeafORTree`, `leaves_rayWithLeafORTree`,
  `iSubtree_width_rayWithLeafORTree`, `width_rayWithLeafORTree`,
  `asympLeafCount_rayWithLeafORTree`, `trunc_rayWithLeafORTree_subtreeCount`,
  `not_exists_polynomial_deg_asympLeafCount_rayWithLeafORTree`

## Source correspondence

Corresponds to `arxiv_ver1.tex` (`arXiv:2312.11379v1`):
- Lines 1835–1844 and `\label{prp:s-poly-LFOR}` (lines 1868–1874): `trunc_leaves_eq`,
  `ORTree.IsLFORTree.finite_isFVertex_of_width_ne_top`,
  `ORTree.IsLFORTree.asympLeafCount_eq_width`, `rayWithLeafORTree`,
  `not_exists_polynomial_deg_asympLeafCount_rayWithLeafORTree`.
- `\label{thm:LFOR-thin-poly}` (lines 2115–2133):
  `ORTree.IsLFORTree.finite_maximalFVertices_of_width_ne_top`,
  `ORTree.IsLFORTree.thin_and_finite_maximalFVertices_of_width_ne_top`.

## Formalization Notes

`arxiv_ver1.tex`, lines 1842–1844, `\label{prp:s-poly-LFOR}` (lines 1868–1874), and
`\label{thm:LFOR-thin-poly}` (lines 2120, 2128): under `\label{cvn:w-lambda}` and
`\label{eqn:lambda}`, $\lambda(\mathbf{T}) = \lim_{h \to \infty} \lambda(\mathbf{T}_h) =
w(\mathbf{T}^i) + l(\mathbf{T}) = w(\mathbf{T})$ (`asympLeafCount_eq_width`), so whenever a
finite-width LFOR-tree has at least one leaf, $\lambda(\mathbf{T}) > w(\mathbf{T}^i)$ and
the eventual polynomial $s(\mathbf{T}_h)$ has degree $w(\mathbf{T}^i)$ rather than
$\lambda(\mathbf{T})$; see `rayWithLeafORTree` and
`not_exists_polynomial_deg_asympLeafCount_rayWithLeafORTree`.
-/

public section

namespace Papers.arxiv_2312_11379

open Filter Polynomial SimpleGraph
open scoped Function

namespace ORTree
variable {V : Type*}

/-! ### General Truncation Leaves and Finite-Width Finiteness -/

/-- Leaves of any finite height truncation `T.trunc h` are the leaves of `T` of level `≤ h`
together with all vertices of `T` at level `h`. -/
theorem trunc_leaves_eq (T : ORTree V) (h : ℕ) :
    (T.trunc h).leaves = {x : {v : V // T.level v ≤ h} | x.1 ∈ T.leaves ∨ T.level x.1 = h} := by
  ext x; simp only [mem_leaves_iff, Set.eq_empty_iff_forall_notMem, mem_children_iff,
    trunc_isChild_iff, Set.mem_ofPred_eq]
  refine ⟨fun hno ↦ ?_, fun hlor y hy ↦ hlor.elim (fun hl ↦ hl y.1 hy)
    fun hh ↦ by have := hy.level_eq; have := y.2; omega⟩
  rw [or_iff_not_imp_right]; intro hne; by_contra hnot; push Not at hnot
  obtain ⟨c, hc⟩ := hnot
  exact hno ⟨c, by have := hc.level_eq; have := x.2; omega⟩ hc

private theorem mem_trunc_leaves_iff (T : ORTree V) (h : ℕ) (x : {v : V // T.level v ≤ h}) :
    x ∈ (T.trunc h).leaves ↔ x.1 ∈ T.leaves ∨ T.level x.1 = h := by
  rw [T.trunc_leaves_eq h]; rfl

/-- On every LFOR-tree `T`, `h ↦ (T.trunc h).leafCount` is monotone. -/
theorem IsLFORTree.monotone_trunc_leafCount {T : ORTree V} (hT : T.IsLFORTree) :
    Monotone (fun h : ℕ ↦ (T.trunc h).leafCount) :=
  monotone_nat_of_le_succ fun h ↦ by
    classical
    have := hT.finite_level_le h; have := hT.finite_level_le (h + 1)
    let _ : Fintype (T.trunc h).leaves := Fintype.ofFinite _
    let _ : Fintype (T.trunc (h + 1)).leaves := Fintype.ofFinite _
    have hchild : ∀ u : {v : V // T.level v ≤ h}, u ∈ (T.trunc h).leaves →
        u.1 ∉ T.leaves → ∃ c : V, T.IsChild u.1 c := fun u _ hnl ↦ by
      rw [mem_leaves_iff] at hnl; exact Set.nonempty_iff_ne_empty.mpr hnl
    let step (u : (T.trunc h).leaves) : (T.trunc (h + 1)).leaves :=
      if hu : u.1.1 ∈ T.leaves then
        ⟨⟨u.1.1, u.1.2.trans (Nat.le_succ h)⟩,
          (T.mem_trunc_leaves_iff (h + 1) _).mpr (Or.inl hu)⟩
      else
        let c := (hchild u.1 u.2 hu).choose
        have hc : T.IsChild u.1.1 c := (hchild u.1 u.2 hu).choose_spec
        have hlev : T.level u.1.1 = h := ((T.mem_trunc_leaves_iff h u.1).mp u.2).resolve_left hu
        ⟨⟨c, by rw [hc.level_eq, hlev]⟩,
          (T.mem_trunc_leaves_iff (h + 1) _).mpr (Or.inr (by rw [hc.level_eq, hlev]))⟩
    refine Nat.card_le_card_of_injective step fun u₁ u₂ heq ↦ ?_
    have heq_val : (step u₁).1.1 = (step u₂).1.1 := congrArg (fun z ↦ z.1.1) heq
    by_cases h1 : u₁.1.1 ∈ T.leaves <;> by_cases h2 : u₂.1.1 ∈ T.leaves
    · simp only [step, dite_eq_left h1, dite_eq_left h2] at heq_val
      exact Subtype.ext (Subtype.ext heq_val)
    · exfalso
      have hlev2 : T.level u₂.1.1 = h := ((T.mem_trunc_leaves_iff h u₂.1).mp u₂.2).resolve_left h2
      have hc2 := (hchild u₂.1 u₂.2 h2).choose_spec
      simp only [step, dite_eq_left h1, dite_eq_right h2] at heq_val
      have hl := hc2.level_eq; have := u₁.1.2; rw [← heq_val, hlev2] at hl; omega
    · exfalso
      have hlev1 : T.level u₁.1.1 = h := ((T.mem_trunc_leaves_iff h u₁.1).mp u₁.2).resolve_left h1
      have hc1 := (hchild u₁.1 u₁.2 h1).choose_spec
      simp only [step, dite_eq_right h1, dite_eq_left h2] at heq_val
      have hl := hc1.level_eq; have := u₂.1.2; rw [heq_val, hlev1] at hl; omega
    · simp only [step, dite_eq_right h1, dite_eq_right h2] at heq_val
      have hc1 := (hchild u₁.1 u₁.2 h1).choose_spec
      have hc2 := (hchild u₂.1 u₂.2 h2).choose_spec
      exact Subtype.ext (Subtype.ext (hc1.parent_eq.symm.trans (heq_val ▸ hc2.parent_eq)))

/-- Every finite-width LFOR-tree has finitely many maximal `f`-vertices (`T.maximalFVertices`). -/
theorem IsLFORTree.finite_maximalFVertices_of_width_ne_top {T : ORTree V} (hT : T.IsLFORTree)
    (hw : T.width ≠ ⊤) : T.maximalFVertices.Finite := by
  have hw_eq := hT.width_eq_iSubtree_width_add_leaves_encard
  have hleaves_ne : T.leaves.encard ≠ ⊤ := fun h ↦ hw (by rw [hw_eq, h, add_top])
  have hpos : ∀ u : T.maximalFVertices, 1 ≤ (T.sectorTree u.1).leafCount := fun u ↦ by
    have : Finite (T.closedDescendants u.1) :=
      (T.finite_closedDescendants_of_mem_maximalFVertices u.2).to_subtype
    obtain ⟨l, hl, _⟩ := (T.sectorTree u.1).exists_leaf_descendant (T.sectorTree u.1).root
    rw [leafCount_def]; exact Nat.card_pos_iff.mpr ⟨⟨l, hl⟩, Set.toFinite _⟩
  let ι (u : T.maximalFVertices) : Σ x : T.maximalFVertices, Fin (T.sectorTree x.1).leafCount :=
    ⟨u, ⟨0, hpos u⟩⟩
  have hι : Function.Injective ι := fun _ _ h ↦ congrArg Sigma.fst h
  have henc : (Set.univ : Set T.maximalFVertices).encard ≠ ⊤ := by
    refine ne_top_of_le_ne_top hleaves_ne ?_
    calc (Set.univ : Set T.maximalFVertices).encard
        = (ι '' Set.univ).encard := (hι.encard_image Set.univ).symm
      _ ≤ (Set.univ : Set (Σ x : T.maximalFVertices, Fin (T.sectorTree x.1).leafCount)).encard :=
          Set.encard_le_encard (Set.subset_univ _)
      _ = T.leaves.encard := hT.encard_sigma_maximalFVertices_leafCount
  have hfin_univ : Finite (Set.univ : Set T.maximalFVertices) :=
    (Set.encard_ne_top_iff.mp henc).to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (Equiv.Set.univ T.maximalFVertices))

/-- Every finite-width LFOR-tree has only finitely many `f`-vertices. -/
theorem IsLFORTree.finite_isFVertex_of_width_ne_top {T : ORTree V} (hT : T.IsLFORTree)
    (hw : T.width ≠ ⊤) : {v : V | T.IsFVertex v}.Finite := by
  have heq : {v : V | T.IsFVertex v} = ⋃ u ∈ T.maximalFVertices, T.closedDescendants u := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact (hT.isFVertex_iff_existsUnique_maximalFVertices v).trans
      ⟨fun ⟨u, hu, _⟩ ↦ ⟨u, hu.1, hu.2⟩, fun ⟨u, hu, huv⟩ ↦
        ⟨u, ⟨hu, huv⟩, fun u' ⟨hu', hu'v⟩ ↦ by_contra fun hne ↦ Set.disjoint_left.mp
          (T.pairwise_disjoint_closedDescendants_maximalFVertices
            (fun h ↦ hne (congrArg Subtype.val h) :
              (⟨u', hu'⟩ : T.maximalFVertices) ≠ ⟨u, hu⟩)) hu'v huv⟩⟩
  exact heq ▸ (hT.finite_maximalFVertices_of_width_ne_top hw).biUnion fun _ hu ↦
    T.finite_closedDescendants_of_mem_maximalFVertices hu

/-- On any finite-width LFOR-tree, `(T.trunc h).leafCount` eventually equals `T.width`. -/
theorem IsLFORTree.eventually_trunc_leafCount_eq_width {T : ORTree V} (hT : T.IsLFORTree)
    (hw : T.width ≠ ⊤) : ∃ N : ℕ, ∀ h ≥ N, ((T.trunc h).leafCount : ℕ∞) = T.width := by
  classical
  have hw_eq := hT.width_eq_iSubtree_width_add_leaves_encard
  have hwI : hT.iSubtree.width ≠ ⊤ := fun h ↦ hw (by rw [hw_eq, h, top_add])
  have hleaves_fin : T.leaves.Finite :=
    Set.encard_ne_top_iff.mp (fun h ↦ hw (by rw [hw_eq, h, add_top]))
  have hf_fin := hT.finite_isFVertex_of_width_ne_top hw
  let hTi := hT.isLFORITree_iSubtree; let w := hT.iSubtree.width.toNat
  obtain ⟨N_i, hN_i⟩ := (hTi.asympLeafCount_eq_coe_iff w).mp
    (hTi.width_eq_asympLeafCount.symm.trans (ENat.natCast_toNat hwI).symm)
  let N_f := (hf_fin.toFinset.sup T.level) + 1
  refine ⟨max N_f N_i, fun h hh ↦ ?_⟩
  have hlt_f : ∀ v : V, T.IsFVertex v → T.level v < N_f := fun v hv ↦
    Nat.lt_succ_of_le (Finset.le_sup (hf_fin.mem_toFinset.mpr hv))
  have hl_lt : ∀ v ∈ T.leaves, T.level v < N_f := fun v hv ↦ hlt_f v <| by
    rw [isFVertex_def, T.closedDescendants_eq_insert_biUnion_children, T.mem_leaves_iff.mp hv]
    simp
  have hlev_I : ∀ v ∈ T.levelSet h, T.IsIVertex v := fun v hv ↦ by_contra fun hnot ↦ by
    have := hlt_f v (T.isFVertex_iff_not_isIVertex.mpr hnot)
    have hvh := T.mem_levelSet_iff.mp hv; have := le_max_left N_f N_i; omega
  have h_fin_trunc := hT.finite_level_le h
  let _ : Fintype {v : V // T.level v ≤ h} := Fintype.ofFinite _
  let eL : T.leaves ⊕ hT.iSubtree.levelSet h ≃ (T.trunc h).leaves :=
    { toFun := Sum.elim
        (fun l ↦ ⟨⟨l.1, (hl_lt l.1 l.2).le.trans (le_max_left N_f N_i |>.trans hh)⟩,
          (T.mem_trunc_leaves_iff h _).mpr (Or.inl l.2)⟩)
        (fun x ↦ ⟨⟨x.1.1, by
            have hx_lev : T.level x.1.1 = h :=
              (hT.iSubtree_level x.1).symm.trans (hT.iSubtree.mem_levelSet_iff.mp x.2)
            exact hx_lev.le⟩,
          (T.mem_trunc_leaves_iff h _).mpr (Or.inr
            ((hT.iSubtree_level x.1).symm.trans (hT.iSubtree.mem_levelSet_iff.mp x.2)))⟩)
      invFun := fun y ↦
        if hy : y.1.1 ∈ T.leaves then Sum.inl ⟨y.1.1, hy⟩
        else
          have hlev : T.level y.1.1 = h := ((T.mem_trunc_leaves_iff h y.1).mp y.2).resolve_left hy
          Sum.inr ⟨⟨y.1.1, hlev_I y.1.1 hlev⟩, by simp [hlev]⟩
      left_inv := by
        rintro (l | x)
        · simp [l.2]
        · have hx_lev : T.level x.1.1 = h :=
            (hT.iSubtree_level x.1).symm.trans (hT.iSubtree.mem_levelSet_iff.mp x.2)
          have hnotL : x.1.1 ∉ T.leaves := fun hl ↦ by
            have := hl_lt x.1.1 hl; have := le_max_left N_f N_i; omega
          simp [hnotL]
      right_inv := fun y ↦ by
        by_cases hy : y.1.1 ∈ T.leaves <;> simp [hy] }
  let _ : Fintype T.leaves := hleaves_fin.fintype
  let _ : Fintype (hT.iSubtree.levelSet h) := (hTi.1.finite_levelSet h).fintype
  have hc : (T.trunc h).leafCount = T.leafCount + w := by
    rw [leafCount_def, Nat.card_congr eL.symm, Nat.card_sum, ← leafCount_def,
      ← hTi.trunc_leafCount_eq h, hN_i h ((le_max_right N_f N_i).trans hh)]
  rw [hc, Nat.cast_add, ENat.natCast_toNat hwI, hw_eq, add_comm]
  congr 1; rw [leafCount_def, Nat.card_eq_fintype_card, Set.coe_fintypeCard]

/-- On any finite-width LFOR-tree `T`, `T.asympLeafCount = T.width`. -/
theorem IsLFORTree.asympLeafCount_eq_width {T : ORTree V} (hT : T.IsLFORTree)
    (hw : T.width ≠ ⊤) : T.asympLeafCount = T.width := by
  obtain ⟨N, hN⟩ := hT.eventually_trunc_leafCount_eq_width hw
  refine le_antisymm (iSup_le fun h ↦ ?_) ((hN N le_rfl).symm.trans_le
    (T.trunc_leafCount_le_asympLeafCount N))
  exact (Nat.cast_le.mpr (hT.monotone_trunc_leafCount (le_max_left h N))).trans_eq
    (hN (max h N) (le_max_right h N))

/-- Every finite-width LFOR-tree is thin and has finitely many maximal `f`-vertices. -/
theorem IsLFORTree.thin_and_finite_maximalFVertices_of_width_ne_top {T : ORTree V}
    (hT : T.IsLFORTree) (hw : T.width ≠ ⊤) : T.IsThin ∧ T.maximalFVertices.Finite :=
  ⟨T.isThin_iff.mpr
      ⟨hT, fun h ↦ hw (by rw [hT.width_eq_iSubtree_width_add_leaves_encard, h, top_add])⟩,
    hT.finite_maximalFVertices_of_width_ne_top hw⟩

end ORTree

/-! ### Ray-with-Leaf Counterexample for `\label{prp:s-poly-LFOR}` -/

/-- Nominal depth on `ℕ ⊕ Unit`: `n` at spine vertex `Sum.inl n` and `1` at the root leaf
`Sum.inr ()`. -/
def rayWithLeafDepth : ℕ ⊕ Unit → ℕ | .inl n => n | .inr () => 1

@[simp] theorem rayWithLeafDepth_inl (n : ℕ) : rayWithLeafDepth (.inl n) = n := by rfl
@[simp] theorem rayWithLeafDepth_inr : rayWithLeafDepth (.inr ()) = 1 := by rfl

/-- Parent map on `ℕ ⊕ Unit`: `inl (n + 1) ↦ inl n`, `inl 0 ↦ inl 0`, `inr () ↦ inl 0`. -/
def rayWithLeafParent : ℕ ⊕ Unit → ℕ ⊕ Unit
  | .inl 0 => .inl 0 | .inl (n + 1) => .inl n | .inr () => .inl 0

@[simp] theorem rayWithLeafParent_inl_zero : rayWithLeafParent (.inl 0) = .inl 0 := by rfl
@[simp] theorem rayWithLeafParent_inl_succ (n : ℕ) :
    rayWithLeafParent (.inl (n + 1)) = .inl n := by rfl
@[simp] theorem rayWithLeafParent_inr : rayWithLeafParent (.inr ()) = .inl 0 := by rfl

private theorem rayWithLeafParent_depth :
    ∀ v : ℕ ⊕ Unit, v ≠ .inl 0 → rayWithLeafDepth (rayWithLeafParent v) + 1 = rayWithLeafDepth v
  | .inl 0, hv => (hv rfl).elim
  | .inl (_ + 1), _ => rfl
  | .inr (), _ => rfl

/-- Minimal finite-width LFOR-tree with a leaf: infinite spine `Sum.inl n` plus one leaf
`Sum.inr ()` attached at the root `Sum.inl 0` (`width = 2`, `iSubtree.width = 1`). -/
noncomputable def rayWithLeafORTree : ORTree (ℕ ⊕ Unit) :=
  ⟨gradedParentGraph (.inl 0) rayWithLeafDepth rayWithLeafParent rayWithLeafParent_depth, .inl 0,
    gradedParent_isTree (depth := rayWithLeafDepth) (par := rayWithLeafParent) rfl rfl
      rayWithLeafParent_depth, fun _ ↦ LinearOrder.lift' (fun x : {_u : ℕ ⊕ Unit // _} ↦
        (toLex x.1 : ℕ ⊕ₗ Unit)) fun _ _ h ↦ Subtype.ext (congrArg ofLex h)⟩

private noncomputable abbrev rwT : ORTree (ℕ ⊕ Unit) := rayWithLeafORTree

@[simp] theorem rayWithLeafORTree_root : rayWithLeafORTree.root = .inl 0 := by rfl

@[simp] theorem level_rayWithLeafORTree (v : ℕ ⊕ Unit) :
    rayWithLeafORTree.level v = rayWithLeafDepth v :=
  (ORTree.level_eq_dist _ v).trans (gradedParent_dist_eq (depth := rayWithLeafDepth)
    (par := rayWithLeafParent) rfl rfl rayWithLeafParent_depth v)

@[simp] theorem isChild_rayWithLeafORTree_iff {u v : ℕ ⊕ Unit} :
    rayWithLeafORTree.IsChild u v ↔ v ≠ .inl 0 ∧ u = rayWithLeafParent v := by
  rw [ORTree.isChild_iff_adj_and_level_eq, level_rayWithLeafORTree, level_rayWithLeafORTree]
  change ((v ≠ .inl 0 ∧ u = rayWithLeafParent v) ∨ (u ≠ .inl 0 ∧ v = rayWithLeafParent u)) ∧
    _ ↔ _
  refine ⟨?_, fun ⟨hv, h⟩ ↦ ⟨Or.inl ⟨hv, h⟩, by rw [h, rayWithLeafParent_depth v hv]⟩⟩
  rintro ⟨h | ⟨hu, rfl⟩, _⟩; · exact h
  · have := rayWithLeafParent_depth u hu; omega

private theorem isAncestor_rwT_inl {u : ℕ ⊕ Unit} :
    ∀ n : ℕ, rwT.IsAncestor u (.inl n) ↔ ∃ m ≤ n, u = .inl m
  | 0 => by
    change rwT.IsAncestor u rwT.root ↔ _; rw [ORTree.isAncestor_root_iff]
    exact ⟨fun h ↦ ⟨0, le_rfl, h⟩,
      fun ⟨m, hm, hu⟩ ↦ by subst hu; change _ = Sum.inl 0; congr; omega⟩
  | n + 1 => by
    have hpar : rwT.parent (.inl (n + 1)) = .inl n :=
      ((isChild_rayWithLeafORTree_iff (v := .inl (n + 1))).mpr ⟨by simp, rfl⟩).parent_eq
    rw [rwT.isAncestor_iff_eq_or_isAncestor_parent (by intro h; nomatch h), hpar,
      isAncestor_rwT_inl n]
    refine ⟨fun h ↦ h.elim (fun hu ↦ ⟨n + 1, le_rfl, hu⟩) fun ⟨m, hm, hu⟩ ↦
      ⟨m, hm.trans n.le_succ, hu⟩, fun ⟨m, hm, hu⟩ ↦ ?_⟩
    subst hu; exact (eq_or_lt_of_le hm).imp (by rintro rfl; rfl) fun h ↦ ⟨m, by omega, rfl⟩

private theorem isAncestor_rwT_inr {u : ℕ ⊕ Unit} :
    rwT.IsAncestor u (.inr ()) ↔ u = .inr () ∨ u = .inl 0 := by
  have hpar : rwT.parent (.inr ()) = .inl 0 :=
    ((isChild_rayWithLeafORTree_iff (v := .inr ())).mpr ⟨by simp, rfl⟩).parent_eq
  rw [rwT.isAncestor_iff_eq_or_isAncestor_parent (by intro h; nomatch h), hpar,
    isAncestor_rwT_inl]
  exact ⟨fun h ↦ h.imp id fun ⟨m, hm, hu⟩ ↦ by subst hu; congr; omega,
    fun h ↦ h.imp id fun hu ↦ ⟨0, le_rfl, hu⟩⟩

/-- `rayWithLeafORTree` is an LFOR-tree. -/
theorem isLFORTree_rayWithLeafORTree : rayWithLeafORTree.IsLFORTree := ⟨inferInstance, fun h ↦
  (((Set.finite_le_nat h).image Sum.inl).insert (.inr ())).subset fun v hv ↦ match v with
    | .inl n => Or.inr ⟨n, by simpa using hv, rfl⟩
    | .inr () => Or.inl rfl⟩

/-- `rayWithLeafORTree` has the unique leaf `Sum.inr ()`. -/
theorem leaves_rayWithLeafORTree : rayWithLeafORTree.leaves = {.inr ()} := by
  ext v; simp only [ORTree.mem_leaves_iff, Set.eq_empty_iff_forall_notMem,
    ORTree.mem_children_iff, isChild_rayWithLeafORTree_iff, Set.mem_singleton_iff]
  rcases v with n | u
  · exact ⟨fun h ↦ (h (.inl (n + 1)) ⟨by simp, rfl⟩).elim, fun h ↦ by nomatch h⟩
  · cases u
    refine ⟨fun _ ↦ rfl, fun _ w ⟨hw, hpar⟩ ↦ ?_⟩
    rcases w with (_ | m) | u'
    · simp at hpar
    · simp at hpar
    · cases u'; simp at hpar

/-- `rayWithLeafORTree` has `leafCount = 1`. -/
theorem leafCount_rayWithLeafORTree : rayWithLeafORTree.leafCount = 1 := by
  rw [ORTree.leafCount_def, leaves_rayWithLeafORTree, Nat.card_unique]

private theorem isIVertex_rwT_iff (u : ℕ ⊕ Unit) : rwT.IsIVertex u ↔ ∃ n : ℕ, u = .inl n := by
  refine ⟨fun huI ↦ ?_, fun ⟨n, h⟩ ↦ h ▸ ?_⟩
  · rcases u with n | ⟨⟩
    · exact ⟨n, rfl⟩
    · exfalso; apply huI; refine (Set.finite_singleton (.inr ())).subset fun v hv ↦ ?_
      rw [ORTree.mem_closedDescendants_iff] at hv
      rcases v with m | ⟨⟩
      · obtain ⟨_, _, heq⟩ := (isAncestor_rwT_inl m).mp hv; nomatch heq
      · rfl
  · exact Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ (.inl (n + m) : ℕ ⊕ Unit))
      (fun _ _ h ↦ by simpa using h) fun m ↦ (isAncestor_rwT_inl (n + m)).mpr ⟨n, by omega, rfl⟩

/-- `rayWithLeafORTree` has induced `i`-subtree width `1` (`iSubtree.width = 1`). -/
theorem iSubtree_width_rayWithLeafORTree :
    isLFORTree_rayWithLeafORTree.iSubtree.width = 1 := by
  let hT := isLFORTree_rayWithLeafORTree; have hTi := hT.isLFORITree_iSubtree
  rw [hTi.width_eq_asympLeafCount]; change hT.iSubtree.asympLeafCount = ((1 : ℕ) : ℕ∞)
  rw [hTi.asympLeafCount_eq_coe_iff 1]; refine ⟨0, fun h _ ↦ ?_⟩; rw [hTi.trunc_leafCount_eq h]
  let _ : Unique (hT.iSubtree.levelSet h) :=
    ⟨⟨⟨.inl h, (isIVertex_rwT_iff (.inl h)).mpr ⟨h, rfl⟩⟩, by simp⟩,
      fun ⟨⟨u, huI⟩, hu_lev⟩ ↦ Subtype.ext <| Subtype.ext <| by
        obtain ⟨n, rfl⟩ := (isIVertex_rwT_iff u).mp huI
        have hn : n = h := by simpa using hu_lev
        subst hn; rfl⟩
  exact Nat.card_unique

/-- `rayWithLeafORTree` has finite poset width `2`. -/
theorem width_rayWithLeafORTree : rayWithLeafORTree.width = 2 := by
  rw [isLFORTree_rayWithLeafORTree.width_eq_iSubtree_width_add_leaves_encard,
    iSubtree_width_rayWithLeafORTree, leaves_rayWithLeafORTree, Set.encard_singleton]; rfl

/-- `rayWithLeafORTree` has asymptotic leaf count `asympLeafCount = 2` (unlike
`iSubtree.width = 1`). -/
theorem asympLeafCount_rayWithLeafORTree : rayWithLeafORTree.asympLeafCount = 2 :=
  (isLFORTree_rayWithLeafORTree.asympLeafCount_eq_width
    (by rw [width_rayWithLeafORTree]; decide)).trans width_rayWithLeafORTree

/-- For every `h ≥ 1`, `(rayWithLeafORTree.trunc h).subtreeCount = 2 * h + 2`. -/
theorem trunc_rayWithLeafORTree_subtreeCount {h : ℕ} (hh : 1 ≤ h) :
    (rayWithLeafORTree.trunc h).subtreeCount = 2 * h + 2 := by
  classical
  have := isLFORTree_rayWithLeafORTree.finite_level_le h
  let _ : Fintype (Fin (h + 1) × Bool) := inferInstance
  let mkSet (p : Fin (h + 1) × Bool) : Set {v : ℕ ⊕ Unit // rwT.level v ≤ h} :=
    {x | match x.1 with | .inl n => n ≤ p.1.1 | .inr () => p.2 = true}
  let spineVerts (U : (rwT.trunc h).rootedSubtrees) : Finset (Fin (h + 1)) :=
    Finset.univ.filter fun m : Fin (h + 1) ↦
      (⟨.inl m.1, by simp; omega⟩ : {v : ℕ ⊕ Unit // rwT.level v ≤ h}) ∈ U.1.verts
  have hspineVerts (U : (rwT.trunc h).rootedSubtrees) : (spineVerts U).Nonempty :=
    ⟨⟨0, Nat.succ_pos h⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ((rwT.trunc h).rootedSubtreesEquiv U).2.1⟩⟩
  let e : Fin (h + 1) × Bool ≃ (rwT.trunc h).rootedSubtrees :=
    { toFun := fun p ↦ (rwT.trunc h).rootedSubtreesEquiv.symm
        ⟨mkSet p, Nat.zero_le p.1.1, fun x hx y hyx ↦ by
          have hyx' := (rwT.trunc_isAncestor_iff h).mp hyx
          rcases x with ⟨n | ⟨⟩, _⟩
          · obtain ⟨j, hj, hyj⟩ := (isAncestor_rwT_inl n).mp hyx'
            change (match y.1 with | .inl _ => _ | .inr () => _)
            rw [hyj]; exact hj.trans hx
          · rcases isAncestor_rwT_inr.mp hyx' with hyr | hy0
            · change (match y.1 with | .inl _ => _ | .inr () => _); rw [hyr]; exact hx
            · change (match y.1 with | .inl _ => _ | .inr () => _)
              rw [hy0]; exact Nat.zero_le p.1.1⟩
      invFun := fun U ↦ ⟨(spineVerts U).max' (hspineVerts U),
        decide ((⟨.inr (), by simp; omega⟩ :
          {v : ℕ ⊕ Unit // rwT.level v ≤ h}) ∈ U.1.verts)⟩
      left_inv := fun ⟨m, b⟩ ↦ by
        refine Prod.ext (le_antisymm ?_ ?_) ?_
        · refine Finset.max'_le _ (hspineVerts _) _ fun j hj ↦ ?_
          simpa [spineVerts, mkSet] using (Finset.mem_filter.mp hj).2
        · apply Finset.le_max'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [mkSet]⟩
        · cases b <;> simp [mkSet]
      right_inv := fun U ↦ (rwT.trunc h).rootedSubtreesEquiv.injective <| Subtype.ext <|
        Set.ext fun x ↦ by
          rw [ORTree.rootedSubtreesEquiv_apply]
          dsimp only [Equiv.apply_symm_apply, ORTree.rootedSubtreesEquiv_symm_apply,
            Subgraph.induce_verts, Set.mem_ofPred_eq, mkSet]
          rcases x with ⟨n | ⟨⟩, hxh⟩
          · have hn : n ≤ h := by simpa using hxh
            constructor
            · intro hle
              have hm := (Finset.mem_filter.mp
                (Finset.max'_mem (spineVerts U) (hspineVerts U))).2
              exact ((rwT.trunc h).rootedSubtreesEquiv U).2.2 hm
                ((rwT.trunc_isAncestor_iff h).mpr ((isAncestor_rwT_inl _).mpr ⟨n, hle, rfl⟩))
            · intro hxU
              exact Finset.le_max' (spineVerts U) ⟨n, Nat.lt_succ_of_le hn⟩
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxU⟩)
          · simp }
  rw [ORTree.subtreeCount_def, Nat.card_congr e.symm, Nat.card_prod, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  ring

/-- Counterexample to `\label{prp:s-poly-LFOR}` and line 2128 of `\label{thm:LFOR-thin-poly}`:
`rayWithLeafORTree` has finite poset width `2` and `asympLeafCount = 2`, yet
`(rayWithLeafORTree.trunc h).subtreeCount = 2 * h + 2` has polynomial degree `1` rather than
`2 = rayWithLeafORTree.asympLeafCount`. -/
theorem not_exists_polynomial_deg_asympLeafCount_rayWithLeafORTree :
    ¬ ∃ (N : ℕ) (P : Polynomial ℝ),
      (P.natDegree : ℕ∞) = rayWithLeafORTree.asympLeafCount ∧
        ∀ h ≥ N, ((rayWithLeafORTree.trunc h).subtreeCount : ℝ) = P.eval (h : ℝ) := by
  rintro ⟨N, P, hdeg, heval⟩
  rw [asympLeafCount_rayWithLeafORTree, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl,
    Nat.cast_inj] at hdeg
  let Q : Polynomial ℝ := P - (C 2 * X + C 2)
  have hQ_zero : Q = 0 := by
    by_contra hne
    let S : Finset ℝ :=
      (Finset.range (P.natDegree + 2)).image fun k : ℕ ↦ ((max N 1 + k : ℕ) : ℝ)
    have hS_card : S.card = P.natDegree + 2 := by
      rw [Finset.card_image_of_injective _ fun a b hab ↦ by
        exact_mod_cast (by have := Nat.cast_injective (R := ℝ) hab; omega : a = b),
        Finset.card_range]
    have hS_sub : S ⊆ Q.roots.toFinset := fun x hx ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      refine Multiset.mem_toFinset.mpr ((mem_roots hne).mpr ?_)
      have hh1 : 1 ≤ max N 1 + k := (le_max_right N 1).trans (Nat.le_add_right _ k)
      have hhN : N ≤ max N 1 + k := (le_max_left N 1).trans (Nat.le_add_right _ k)
      simp only [Q, IsRoot, eval_sub, eval_add, eval_mul, eval_C, eval_X,
        ← heval (max N 1 + k) hhN, trunc_rayWithLeafORTree_subtreeCount hh1]
      push_cast; ring
    have hcard_le : Q.roots.toFinset.card ≤ Q.natDegree :=
      (Multiset.toFinset_card_le _).trans (card_roots' Q)
    have hQ_deg : Q.natDegree ≤ P.natDegree + 1 := by
      have hlin : (C (2 : ℝ) * X + C (2 : ℝ)).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))
      exact (natDegree_sub_le _ _).trans (max_le (Nat.le_succ _) (hlin.trans (by omega)))
    have := (hS_card ▸ Finset.card_le_card hS_sub).trans hcard_le
    omega
  have hP_eq : P = C 2 * X + C 2 := sub_eq_zero.mp hQ_zero
  have hP_deg : P.natDegree ≤ 1 := hP_eq ▸ (natDegree_add_le _ _).trans
    (max_le (natDegree_mul_le.trans (by simp)) (by simp))
  omega

end Papers.arxiv_2312_11379
