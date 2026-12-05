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
public import Papers.arxiv_2312_11379.FiniteWidthLeafDecomp
public import Papers.arxiv_2312_11379.SubtreePolynomial
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Polynomial Subtree Growth for Finite-Width General LFOR-Trees

Eventual polynomial formula for `s(T_h)` in height, sharp repaired
degree characterization `w(T^i)`, and rational polynomial formula in
truncation vertex count for Sections 3.2 and 4 of Agnarsson, Alhajjar,
and Dawkins (`arXiv:2312.11379v1`), proved under standard Lean axioms.

## Main declarations

- In `Papers.arxiv_2312_11379.ORTree.IsLFORTree`:
  `exists_polynomial_subtreeCount_of_width_ne_top`,
  `exists_polynomial_subtreeCount_deg_iSubtree_width`,
  `exists_polynomial_subtreeCount_card_of_width_ne_top`

## Source correspondence

Corresponds to `arxiv_ver1.tex` (`arXiv:2312.11379v1`):
- `\label{prp:s-poly-LFOR}` (lines 1868–1874):
  `ORTree.IsLFORTree.exists_polynomial_subtreeCount_deg_iSubtree_width`.
- `\label{thm:LFOR-thin-poly}` (lines 2115–2201):
  `ORTree.IsLFORTree.exists_polynomial_subtreeCount_of_width_ne_top`.
- `\label{cor:poly-vert}` (lines 2202–2220):
  `ORTree.IsLFORTree.exists_polynomial_subtreeCount_card_of_width_ne_top`.

## Formalization Notes

`arxiv_ver1.tex`, `\label{prp:s-poly-LFOR}` (lines 1868–1874) and `\label{thm:LFOR-thin-poly}`
(lines 2120, 2128): under `\label{cvn:w-lambda}` and `\label{eqn:lambda}`, the eventual
polynomial degree of `s(T_h)` is `hT.iSubtree.width.toNat`, which differs from
`T.asympLeafCount = T.width` whenever `T.leaves.Nonempty`; see
`exists_polynomial_subtreeCount_deg_iSubtree_width` and `FiniteWidthLeafDecomp.lean`.
-/

public section

namespace Papers.arxiv_2312_11379

open Filter Polynomial SimpleGraph
open scoped Function

namespace ORTree
variable {V : Type*}

/-! ### Polynomial Subtree Formula for Finite-Width General LFOR-Trees -/

private theorem exists_isIVertex_descendant_levelSet {T : ORTree V} (hT : T.IsLFORTree) :
    ∀ (d : ℕ) {x : V}, T.IsIVertex x →
      ∃ u ∈ T.levelSet (T.level x + d), T.IsAncestor x u
  | 0, x, _ => ⟨x, by simp, T.isAncestor_refl x⟩
  | d + 1, x, hx => by
    obtain ⟨c, hc, hcI⟩ := hT.exists_child_isIVertex hx
    have hc' : T.IsChild x c := T.mem_children_iff.mp hc
    obtain ⟨u, hu, hcu⟩ := exists_isIVertex_descendant_levelSet hT d hcI
    refine ⟨u, ?_, T.isAncestor_trans hc'.isAncestor hcu⟩
    rw [mem_levelSet_iff, T.mem_levelSet_iff.mp hu, hc'.level_eq]; omega

private theorem ancestor_level_eq_or_lt_isAncestor {T : ORTree V} {u y z : V}
    (hu : T.IsAncestor u y) (hz : T.IsAncestor z y) (hle : T.level z ≤ T.level u) :
    T.IsAncestor z u := by
  rcases T.isAncestor_or_isAncestor_of_isAncestor hz hu with h | h; · exact h
  · by_contra hnot
    have hlt := T.level_lt_of_isAncestor_ne h (fun heq ↦ hnot (heq ▸ T.isAncestor_refl u))
    omega

private theorem ancestor_gt_level_isAncestor {T : ORTree V} {u y z : V}
    (hu : T.IsAncestor u y) (hz : T.IsAncestor z y) (hlt : T.level u < T.level z) :
    T.IsAncestor u z := by
  rcases T.isAncestor_or_isAncestor_of_isAncestor hz hu with h | h
  · have := T.level_le_of_isAncestor h; omega
  · exact h

private theorem existsUnique_levelSet_ancestor {T : ORTree V} {y : V} {N : ℕ}
    (hN : N ≤ T.level y) : ∃! u : V, u ∈ T.levelSet N ∧ T.IsAncestor u y := by
  have hex : ∀ d : ℕ, ∀ z : V, T.level z - N = d → N ≤ T.level z →
      ∃ u ∈ T.levelSet N, T.IsAncestor u z := fun d ↦ by
    induction d with
    | zero => intro z hd hz; exact ⟨z, by rw [mem_levelSet_iff]; omega, T.isAncestor_refl z⟩
    | succ d ih =>
      intro z hd hz
      have hzr : z ≠ T.root := fun hr ↦ by rw [hr, T.level_root] at hd; omega
      have := T.level_parent_add_one hzr
      obtain ⟨u, hu, huz⟩ := ih (T.parent z) (by omega) (by omega)
      exact ⟨u, hu, T.isAncestor_trans huz (T.isChild_parent hzr).isAncestor⟩
  obtain ⟨u, hu, huy⟩ := hex (T.level y - N) y rfl hN
  refine ⟨u, ⟨hu, huy⟩, fun u' ⟨hu', hu'y⟩ ↦ ?_⟩
  rcases T.isAncestor_or_isAncestor_of_isAncestor huy hu'y with h | h
  · by_contra hne; have := T.level_lt_of_isAncestor_ne h (Ne.symm hne)
    rw [T.mem_levelSet_iff.mp hu, T.mem_levelSet_iff.mp hu'] at this; exact lt_irrefl N this
  · by_contra hne; have := T.level_lt_of_isAncestor_ne h hne
    rw [T.mem_levelSet_iff.mp hu', T.mem_levelSet_iff.mp hu] at this; exact lt_irrefl N this

private theorem sectorTree_trunc_subtreeCount_eq_add_one {T : ORTree V} (hT : T.IsLFORTree)
    {w N : ℕ} (hN_f : ∀ v : V, T.IsFVertex v → T.level v < N)
    (hN_i : ∀ k ≥ N, (hT.iSubtree.trunc k).leafCount = w)
    {u : V} (hu : u ∈ T.levelSet N) (d : ℕ) :
    ((T.sectorTree u).trunc d).subtreeCount = d + 1 := by
  classical
  have hTi := hT.isLFORITree_iSubtree
  have hlev_I : ∀ v : V, N ≤ T.level v → T.IsIVertex v := fun v hv ↦ by_contra fun hnot ↦ by
    have := hN_f v (T.isFVertex_iff_not_isIVertex.mpr hnot); omega
  have huI : T.IsIVertex u := hlev_I u (T.mem_levelSet_iff.mp hu).ge
  have hu_all : ∀ v ∈ T.closedDescendants u, T.IsIVertex v := fun v hv ↦
    hlev_I v ((T.mem_levelSet_iff.mp hu).symm.le.trans (T.level_le_of_isAncestor hv))
  have hTu : (T.sectorTree u).IsLFORITree := hT.isLFORITree_sectorTree_of_forall hu_all
  let u' : {x : V // T.IsIVertex x} := ⟨u, huI⟩
  have he_lev : (T.sectorTree u).levelSet d ≃ (hT.iSubtree.sectorTree u').levelSet d :=
    ⟨fun x ↦ ⟨⟨⟨x.1.1, hu_all x.1.1 x.1.2⟩, hT.iSubtree_isAncestor_iff.mpr x.1.2⟩, by
        rw [mem_levelSet_iff, sectorTree_level, hT.iSubtree_level, hT.iSubtree_level]
        exact (T.sectorTree_level u x.1).symm.trans ((T.sectorTree u).mem_levelSet_iff.mp x.2)⟩,
      fun y ↦ ⟨⟨y.1.1.1, hT.iSubtree_isAncestor_iff.mp y.1.2⟩, by
        have hy := (hT.iSubtree.sectorTree u').mem_levelSet_iff.mp y.2
        rw [mem_levelSet_iff, sectorTree_level]
        rw [sectorTree_level, hT.iSubtree_level, hT.iSubtree_level] at hy
        exact hy⟩,
      fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext rfl))⟩
  have hsum := hTi.trunc_leafCount_eq_sum_levelSet (h := N) (k := N + d) (Nat.le_add_right N d)
  rw [hN_i (N + d) (Nat.le_add_right N d), ← hN_i N le_rfl, hTi.trunc_leafCount_eq N,
    Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (hTi.1.finite_levelSet N)] at hsum
  have hall : ∀ x ∈ (hTi.1.finite_levelSet N).toFinset,
      ((hT.iSubtree.sectorTree x).trunc (N + d - N)).leafCount = 1 := fun x hx ↦
    ((Finset.sum_eq_sum_iff_of_le (f := fun _ ↦ 1) fun y _ ↦
      (hTi.sectorTree y).one_le_trunc_leafCount (N + d - N)).mp
      ((by simp [Finset.sum_const] : ∑ _ ∈ (hTi.1.finite_levelSet N).toFinset, 1 = _).trans
        hsum) x hx).symm
  have hu'_mem : u' ∈ (hTi.1.finite_levelSet N).toFinset :=
    (Set.Finite.mem_toFinset _).mpr ((hT.iSubtree_level u').trans (T.mem_levelSet_iff.mp hu))
  have hl1 : ((hT.iSubtree.sectorTree u').trunc d).leafCount = 1 := by
    rw [← Nat.add_sub_cancel_left N d]; exact hall u' hu'_mem
  have hTu_l : ((T.sectorTree u).trunc d).leafCount = 1 := by
    rw [hTu.trunc_leafCount_eq d, Nat.card_congr he_lev,
      ← (hTi.sectorTree u').trunc_leafCount_eq d]
    exact hl1
  exact hTu.trunc_subtreeCount_eq_of_leafCount_eq_one hTu_l

private noncomputable def truncRestrict {T : ORTree V} {N h : ℕ} (hNh : N ≤ h)
    (U : (T.trunc h).rootedSubtrees) : (T.trunc N).rootedSubtrees :=
  (T.trunc N).rootedSubtreesEquiv.symm ⟨{x | ⟨x.1, x.2.trans hNh⟩ ∈ U.1.verts},
    (T.trunc h).rootedSubtreesEquiv U |>.2.1, fun _ hx _ hyx ↦
      (T.trunc h).rootedSubtreesEquiv U |>.2.2 hx
        ((T.trunc_isAncestor_iff h).mpr ((T.trunc_isAncestor_iff N).mp hyx))⟩

private theorem mem_truncRestrict_iff {T : ORTree V} {N h : ℕ} (hNh : N ≤ h)
    (U : (T.trunc h).rootedSubtrees) (x : {v : V // T.level v ≤ N}) :
    x ∈ (truncRestrict hNh U).1.verts ↔
      (⟨x.1, x.2.trans hNh⟩ : {v : V // T.level v ≤ h}) ∈ U.1.verts := by
  change x ∈ ((T.trunc N).rootedSubtreesEquiv (truncRestrict hNh U)).1 ↔ _
  dsimp only [truncRestrict]; rw [Equiv.apply_symm_apply]; rfl

private def memTruncSector {T : ORTree V} {N h : ℕ}
    {U₀ : (T.trunc N).rootedSubtrees}
    (g : ∀ u : {v : V // v ∈ T.levelSet N ∧ ∃ hv : T.level v ≤ N, ⟨v, hv⟩ ∈ U₀.1.verts},
      ((T.sectorTree u.1).trunc (h - N)).rootedSubtrees)
    (u : {v : V // v ∈ T.levelSet N ∧ ∃ hv : T.level v ≤ N, ⟨v, hv⟩ ∈ U₀.1.verts})
    (x : {v : T.closedDescendants u.1 // (T.sectorTree u.1).level v ≤ h - N}) : Prop :=
  x ∈ (g u).1.verts

private noncomputable def truncExtend {T : ORTree V} {N h : ℕ}
    (U₀ : (T.trunc N).rootedSubtrees)
    (g : ∀ u : {v : V // v ∈ T.levelSet N ∧ ∃ hv : T.level v ≤ N, ⟨v, hv⟩ ∈ U₀.1.verts},
      ((T.sectorTree u.1).trunc (h - N)).rootedSubtrees) : (T.trunc h).rootedSubtrees :=
  (T.trunc h).rootedSubtreesEquiv.symm
    ⟨{y | if T.level y.1 ≤ N then ∃ hy : T.level y.1 ≤ N, ⟨y.1, hy⟩ ∈ U₀.1.verts
      else ∃ (u : {v : V // v ∈ T.levelSet N ∧ ∃ hv : T.level v ≤ N, ⟨v, hv⟩ ∈ U₀.1.verts})
          (huy : T.IsAncestor u.1 y.1),
        memTruncSector g u ⟨⟨y.1, T.mem_closedDescendants_iff.mpr huy⟩, by
          rw [sectorTree_level, T.mem_levelSet_iff.mp u.2.1]
          exact Nat.sub_le_sub_right y.2 N⟩},
      by
        rw [Set.mem_ofPred_eq, ite_eq_left (by simp)]
        have hrt : (⟨(T.trunc h).root.1, by simp⟩ : {v : V // T.level v ≤ N}) =
            (T.trunc N).root := Subtype.ext rfl
        exact ⟨by simp, by rw [hrt]; exact ((T.trunc N).rootedSubtreesEquiv U₀).2.1⟩,
      fun y hy z hzy ↦ by
        have hzy' : T.IsAncestor z.1 y.1 := (T.trunc_isAncestor_iff h).mp hzy
        have hz_le : T.level z.1 ≤ T.level y.1 := T.level_le_of_isAncestor hzy'
        by_cases hyN : T.level y.1 ≤ N
        · have hzN : T.level z.1 ≤ N := hz_le.trans hyN
          rw [Set.mem_ofPred_eq, ite_eq_left hyN] at hy
          rw [Set.mem_ofPred_eq, ite_eq_left hzN]
          obtain ⟨_, hy_mem⟩ := hy
          exact ⟨hzN, ((T.trunc N).rootedSubtreesEquiv U₀).2.2 hy_mem
            ((T.trunc_isAncestor_iff N).mpr hzy')⟩
        · rw [Set.mem_ofPred_eq, ite_eq_right hyN] at hy
          obtain ⟨u, huy, hmem⟩ := hy
          have hu_lev : T.level u.1 = N := T.mem_levelSet_iff.mp u.2.1
          by_cases hzN : T.level z.1 ≤ N
          · rw [Set.mem_ofPred_eq, ite_eq_left hzN]
            have hzu : T.IsAncestor z.1 u.1 :=
              ancestor_level_eq_or_lt_isAncestor huy hzy' (hzN.trans_eq hu_lev.symm)
            obtain ⟨_, hu_mem⟩ := u.2.2
            exact ⟨hzN, ((T.trunc N).rootedSubtreesEquiv U₀).2.2 hu_mem
              ((T.trunc_isAncestor_iff N).mpr hzu)⟩
          · rw [Set.mem_ofPred_eq, ite_eq_right hzN]
            have hlt_u : T.level u.1 < T.level z.1 := by rw [hu_lev]; exact Nat.lt_of_not_ge hzN
            have huz : T.IsAncestor u.1 z.1 := ancestor_gt_level_isAncestor huy hzy' hlt_u
            exact ⟨u, huz, ((T.sectorTree u.1).trunc (h - N)).rootedSubtreesEquiv (g u) |>.2.2
              hmem (((T.sectorTree u.1).trunc_isAncestor_iff (h - N)).mpr
                ((T.sectorTree_isAncestor_iff u.1).mpr hzy'))⟩⟩

private theorem mem_truncExtend_iff {T : ORTree V} {N h : ℕ}
    (U₀ : (T.trunc N).rootedSubtrees)
    (g : ∀ u : {v : V // v ∈ T.levelSet N ∧ ∃ hv : T.level v ≤ N, ⟨v, hv⟩ ∈ U₀.1.verts},
      ((T.sectorTree u.1).trunc (h - N)).rootedSubtrees)
    (y : {v : V // T.level v ≤ h}) :
    y ∈ (truncExtend U₀ g).1.verts ↔
      if T.level y.1 ≤ N then ∃ hy : T.level y.1 ≤ N, ⟨y.1, hy⟩ ∈ U₀.1.verts
      else ∃ (u : {v : V // v ∈ T.levelSet N ∧ ∃ hv : T.level v ≤ N, ⟨v, hv⟩ ∈ U₀.1.verts})
          (huy : T.IsAncestor u.1 y.1),
        memTruncSector g u ⟨⟨y.1, T.mem_closedDescendants_iff.mpr huy⟩, by
          rw [sectorTree_level, T.mem_levelSet_iff.mp u.2.1]
          exact Nat.sub_le_sub_right y.2 N⟩ := by
  change y ∈ ((T.trunc h).rootedSubtreesEquiv (truncExtend U₀ g)).1 ↔ _
  dsimp only [truncExtend]; rw [Equiv.apply_symm_apply]; rfl

private noncomputable def truncSectorSlice {T : ORTree V} {N h : ℕ} (hNh : N ≤ h)
    (U : (T.trunc h).rootedSubtrees)
    (u : {v : V // v ∈ T.levelSet N ∧
      ∃ hv : T.level v ≤ N, ⟨v, hv⟩ ∈ (truncRestrict hNh U).1.verts}) :
    ((T.sectorTree u.1).trunc (h - N)).rootedSubtrees :=
  ((T.sectorTree u.1).trunc (h - N)).rootedSubtreesEquiv.symm
    ⟨{w | (⟨w.1.1, by
        have := T.sectorTree_level_add u.1 w.1; have := w.2
        have := T.mem_levelSet_iff.mp u.2.1; omega⟩ : {v : V // T.level v ≤ h}) ∈ U.1.verts},
      by
        obtain ⟨_, _, hm⟩ := u.2
        have hrt : (⟨((T.sectorTree u.1).trunc (h - N)).root.1.1, by
            have := T.sectorTree_level_add u.1 ((T.sectorTree u.1).trunc (h - N)).root.1
            have := ((T.sectorTree u.1).trunc (h - N)).root.2
            have := T.mem_levelSet_iff.mp u.2.1; omega⟩ : {v : V // T.level v ≤ h}) =
          ⟨u.1, (T.mem_levelSet_iff.mp u.2.1).le.trans hNh⟩ := Subtype.ext rfl
        rw [Set.mem_ofPred_eq, hrt]
        exact (mem_truncRestrict_iff hNh U ⟨u.1, (T.mem_levelSet_iff.mp u.2.1).le⟩).mp hm,
      fun _ hw _ hzw ↦ (T.trunc h).rootedSubtreesEquiv U |>.2.2 hw
        ((T.trunc_isAncestor_iff h).mpr ((T.sectorTree_isAncestor_iff u.1).mp
          (((T.sectorTree u.1).trunc_isAncestor_iff (h - N)).mp hzw)))⟩

private theorem mem_truncSectorSlice_iff {T : ORTree V} {N h : ℕ} (hNh : N ≤ h)
    (U : (T.trunc h).rootedSubtrees)
    (u : {v : V // v ∈ T.levelSet N ∧
      ∃ hv : T.level v ≤ N, ⟨v, hv⟩ ∈ (truncRestrict hNh U).1.verts})
    (w : {v : T.closedDescendants u.1 // (T.sectorTree u.1).level v ≤ h - N}) :
    w ∈ ((truncSectorSlice hNh U u).1.verts :
      Set {v : T.closedDescendants u.1 // (T.sectorTree u.1).level v ≤ h - N}) ↔
      (⟨w.1.1, by
        have := T.sectorTree_level_add u.1 w.1; have := w.2
        have := T.mem_levelSet_iff.mp u.2.1; omega⟩ : {v : V // T.level v ≤ h}) ∈ U.1.verts := by
  change w ∈ (((T.sectorTree u.1).trunc (h - N)).rootedSubtreesEquiv
    (truncSectorSlice hNh U u)).1 ↔ _
  dsimp only [truncSectorSlice]; rw [Equiv.apply_symm_apply]; rfl

private noncomputable def truncRootedSubtreesEquiv {T : ORTree V} (_hT : T.IsLFORTree)
    {N h : ℕ} (hNh : N ≤ h) :
    (T.trunc h).rootedSubtrees ≃
      Σ U₀ : (T.trunc N).rootedSubtrees,
        ∀ u : {v : V // v ∈ T.levelSet N ∧ ∃ hv : T.level v ≤ N, ⟨v, hv⟩ ∈ U₀.1.verts},
          ((T.sectorTree u.1).trunc (h - N)).rootedSubtrees := by
  classical
  have hact_lev {U₀ : (T.trunc N).rootedSubtrees}
      {u : {v : V // v ∈ T.levelSet N ∧ ∃ hv : T.level v ≤ N, ⟨v, hv⟩ ∈ U₀.1.verts}} :
      T.level u.1 = N := T.mem_levelSet_iff.mp u.2.1
  have hact_mem {U₀ : (T.trunc N).rootedSubtrees}
      (u : {v : V // v ∈ T.levelSet N ∧ ∃ hv : T.level v ≤ N, ⟨v, hv⟩ ∈ U₀.1.verts}) :
      (⟨u.1, (hact_lev (u := u)).le⟩ : {v : V // T.level v ≤ N}) ∈ U₀.1.verts := by
    obtain ⟨_, _, hmem⟩ := u.2; exact hmem
  have hsigma_eq : ∀ {U₁ U₂ : (T.trunc N).rootedSubtrees} (hU : U₁ = U₂)
      {f₁ : ∀ u : {v : V // v ∈ T.levelSet N ∧ ∃ hv : T.level v ≤ N, ⟨v, hv⟩ ∈ U₁.1.verts},
        ((T.sectorTree u.1).trunc (h - N)).rootedSubtrees}
      {f₂ : ∀ u : {v : V // v ∈ T.levelSet N ∧ ∃ hv : T.level v ≤ N, ⟨v, hv⟩ ∈ U₂.1.verts},
        ((T.sectorTree u.1).trunc (h - N)).rootedSubtrees},
      (∀ (u : {v : V // v ∈ T.levelSet N ∧ ∃ hv : T.level v ≤ N, ⟨v, hv⟩ ∈ U₁.1.verts})
          (hu₂ : u.1 ∈ T.levelSet N ∧ ∃ hv : T.level u.1 ≤ N, ⟨u.1, hv⟩ ∈ U₂.1.verts),
        f₁ u = f₂ ⟨u.1, hu₂⟩) →
      (⟨U₁, f₁⟩ : Σ U₀ : (T.trunc N).rootedSubtrees,
        ∀ u : {v : V // v ∈ T.levelSet N ∧ ∃ hv : T.level v ≤ N, ⟨v, hv⟩ ∈ U₀.1.verts},
          ((T.sectorTree u.1).trunc (h - N)).rootedSubtrees) = ⟨U₂, f₂⟩ := by
    rintro U₁ _ rfl f₁ f₂ hf; congr 1; funext u; exact hf u u.2
  refine
    { toFun := fun U ↦ ⟨truncRestrict hNh U, truncSectorSlice hNh U⟩
      invFun := fun p ↦ truncExtend p.1 p.2
      left_inv := fun U ↦ (T.trunc h).rootedSubtreesEquiv.injective <| Subtype.ext <| Set.ext
        fun y ↦ by
          rw [rootedSubtreesEquiv_apply, rootedSubtreesEquiv_apply, mem_truncExtend_iff]
          by_cases hyN : T.level y.1 ≤ N
          · rw [ite_eq_left hyN]
            exact ⟨fun ⟨_, hy⟩ ↦ (mem_truncRestrict_iff hNh U _).mp hy,
              fun hy ↦ ⟨hyN, (mem_truncRestrict_iff hNh U ⟨y.1, hyN⟩).mpr hy⟩⟩
          · rw [ite_eq_right hyN]; constructor
            · rintro ⟨u, _, hmem⟩; dsimp only [memTruncSector] at hmem
              exact (mem_truncSectorSlice_iff hNh U u _).mp hmem
            · intro hyU
              obtain ⟨u, ⟨hu_lev, huy⟩, -⟩ :=
                existsUnique_levelSet_ancestor (Nat.lt_of_not_ge hyN).le
              have hu_act : u ∈ T.levelSet N ∧
                  ∃ hv : T.level u ≤ N, ⟨u, hv⟩ ∈ (truncRestrict hNh U).1.verts :=
                ⟨hu_lev, (T.mem_levelSet_iff.mp hu_lev).le,
                  (mem_truncRestrict_iff hNh U ⟨u, (T.mem_levelSet_iff.mp hu_lev).le⟩).mpr
                    (((T.trunc h).rootedSubtreesEquiv U).2.2 hyU
                      ((T.trunc_isAncestor_iff h).mpr huy))⟩
              exact ⟨⟨u, hu_act⟩, huy, (mem_truncSectorSlice_iff hNh U ⟨u, hu_act⟩ _).mpr hyU⟩
      right_inv := fun ⟨U₀, g⟩ ↦ by
        have hU₀ : truncRestrict hNh (truncExtend U₀ g) = U₀ :=
          (T.trunc N).rootedSubtreesEquiv.injective <| Subtype.ext <| Set.ext fun x ↦ by
            rw [rootedSubtreesEquiv_apply, rootedSubtreesEquiv_apply, mem_truncRestrict_iff,
              mem_truncExtend_iff, ite_eq_left x.2]
            exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨x.2, hx⟩⟩
        refine hsigma_eq hU₀ fun u hu₂ ↦
          ((T.sectorTree u.1).trunc (h - N)).rootedSubtreesEquiv.injective ?_
        apply Subtype.ext; ext w
        rw [rootedSubtreesEquiv_apply, rootedSubtreesEquiv_apply, mem_truncSectorSlice_iff,
          mem_truncExtend_iff]
        by_cases hwN : T.level w.1.1 ≤ N
        · rw [ite_eq_left hwN]
          have hw_eq : w.1.1 = u.1 := by_contra fun hne ↦ by
            have hlt := T.level_lt_of_isAncestor_ne w.1.2 (fun h ↦ hne h.symm)
            have hlev_u := T.mem_levelSet_iff.mp u.2.1
            rw [hlev_u] at hlt; omega
          have hw_root : w = ((T.sectorTree u.1).trunc (h - N)).root :=
            Subtype.ext (Subtype.ext hw_eq)
          have hw_lev : T.level ((T.sectorTree u.1).trunc (h - N)).root.1.1 ≤ N :=
            (T.mem_levelSet_iff.mp u.2.1).le
          rw [hw_root]
          exact ⟨fun _ ↦ ((T.sectorTree u.1).trunc (h - N)).rootedSubtreesEquiv
              (g ⟨u.1, hu₂⟩) |>.2.1,
            fun _ ↦ ⟨hw_lev, hact_mem ⟨u.1, hu₂⟩⟩⟩
        · rw [ite_eq_right hwN]
          refine ⟨?_, fun hw ↦ ⟨⟨u.1, hu₂⟩, w.1.2, ?_⟩⟩
          · rintro ⟨u', hu'w, hmem⟩
            have hu_eq : u' = ⟨u.1, hu₂⟩ := Subtype.ext <| by
              have huniq := existsUnique_levelSet_ancestor (T := T) (N := N)
                (Nat.lt_of_not_ge hwN).le
              exact (huniq.choose_spec.2 u'.1 ⟨u'.2.1, hu'w⟩).trans
                (huniq.choose_spec.2 u.1 ⟨u.2.1, w.1.2⟩).symm
            subst hu_eq; dsimp only [memTruncSector] at hmem
            exact (show w = _ from Subtype.ext (Subtype.ext rfl)) ▸ hmem
          · dsimp only [memTruncSector]
            exact (show (⟨⟨w.1.1, _⟩, _⟩ :
              {v : T.closedDescendants u.1 // (T.sectorTree u.1).level v ≤ h - N}) = w from
                Subtype.ext (Subtype.ext rfl)) ▸ hw }

private noncomputable def fullLevelRootedSubtreesEquiv {T : ORTree V} (hT : T.IsLFORTree)
    (hw : T.width ≠ ⊤) {N : ℕ} (hN_f : ∀ v : V, T.IsFVertex v → T.level v < N) :
    {U₀ : (T.trunc N).rootedSubtrees //
        ∀ u ∈ (hT.finite_levelSet N).toFinset,
          ∃ hu : T.level u ≤ N, ⟨u, hu⟩ ∈ U₀.1.verts} ≃
      (∀ u : (hT.finite_maximalFVertices_of_width_ne_top hw).toFinset,
        Option (T.sectorTree u.1).rootedSubtrees) := by
  classical
  let LN := (hT.finite_levelSet N).toFinset
  let Ffin := (hT.finite_maximalFVertices_of_width_ne_top hw).toFinset
  have hF_mem {u : V} : u ∈ Ffin ↔ u ∈ T.maximalFVertices := Set.Finite.mem_toFinset _
  have hlev_I : ∀ v : V, N ≤ T.level v → T.IsIVertex v := fun v hv ↦ by_contra fun hnot ↦ by
    have := hN_f v (T.isFVertex_iff_not_isIVertex.mpr hnot); omega
  have hF_desc_lev : ∀ u ∈ Ffin, ∀ w ∈ T.closedDescendants u, T.level w ≤ N := fun u hu w hw ↦
    (hN_f w (T.isFVertex_of_isDescendant hw (T.mem_maximalFVertices_iff.mp (hF_mem.mp hu)).1)).le
  have hU_has_I : ∀ U₀ : {U₀ : (T.trunc N).rootedSubtrees //
      ∀ u ∈ LN, ∃ hu : T.level u ≤ N, ⟨u, hu⟩ ∈ U₀.1.verts},
      ∀ x : {v : V // T.level v ≤ N}, T.IsIVertex x.1 → x ∈ U₀.1.1.verts := fun U₀ x hxI ↦ by
    obtain ⟨u, hu_lev, hxu⟩ := exists_isIVertex_descendant_levelSet hT (N - T.level x.1) hxI
    rw [Nat.add_sub_of_le x.2] at hu_lev
    obtain ⟨hu, hu_in⟩ := U₀.2 u ((Set.Finite.mem_toFinset _).mpr hu_lev)
    exact ((T.trunc N).rootedSubtreesEquiv U₀.1).2.2 hu_in ((T.trunc_isAncestor_iff N).mpr hxu)
  refine
    { toFun := fun U₀ u ↦
        let huN : T.level u.1 ≤ N := hF_desc_lev u.1 u.2 u.1 (T.self_mem_closedDescendants u.1)
        if hu : (⟨u.1, huN⟩ : {v : V // T.level v ≤ N}) ∈ U₀.1.1.verts then
          some ((T.sectorTree u.1).rootedSubtreesEquiv.symm
            ⟨{w | (⟨w.1, hF_desc_lev u.1 u.2 w.1 w.2⟩ : {v : V // T.level v ≤ N}) ∈ U₀.1.1.verts},
              hu, fun _ hv _ hzw ↦ ((T.trunc N).rootedSubtreesEquiv U₀.1).2.2 hv
                ((T.trunc_isAncestor_iff N).mpr ((T.sectorTree_isAncestor_iff u.1).mp hzw))⟩)
        else none
      invFun := fun f ↦
        ⟨(T.trunc N).rootedSubtreesEquiv.symm
          ⟨{x | T.IsIVertex x.1 ∨ ∃ (u : Ffin) (hanc : T.IsAncestor u.1 x.1)
              (Hu : (T.sectorTree u.1).rootedSubtrees),
              f u = some Hu ∧ ⟨x.1, hanc⟩ ∈ ((T.sectorTree u.1).rootedSubtreesEquiv Hu).1},
            Or.inl hT.isIVertex_root, fun x hx y hyx ↦ by
              have hyx' : T.IsAncestor y.1 x.1 := (T.trunc_isAncestor_iff N).mp hyx
              rcases hx with hxI | ⟨u, huy, Hu, hfu, hmem⟩
              · exact Or.inl (T.isIVertex_of_isAncestor hyx' hxI)
              · by_cases hyI : T.IsIVertex y.1
                · exact Or.inl hyI
                · have hu_memF := T.mem_maximalFVertices_iff.mp (hF_mem.mp u.2)
                  have hparI : T.IsIVertex (T.parent u.1) := hu_memF.2.2
                  have hne_root : u.1 ≠ T.root := hu_memF.2.1
                  have huy' : T.IsAncestor u.1 y.1 := by
                    rcases T.isAncestor_or_isAncestor_of_isAncestor hyx' huy with hyu | huy'
                    · rcases (T.isAncestor_iff_eq_or_isAncestor_parent hne_root).mp hyu with
                        heq | hpar
                      · exact heq ▸ T.isAncestor_refl _
                      · exact False.elim (hyI (T.isIVertex_of_isAncestor hpar hparI))
                    · exact huy'
                  exact Or.inr ⟨u, huy', Hu, hfu,
                    ((T.sectorTree u.1).rootedSubtreesEquiv Hu).2.2 hmem
                      ((T.sectorTree_isAncestor_iff u.1).mpr hyx')⟩⟩,
          fun u hu ↦ ⟨(T.mem_levelSet_iff.mp ((Set.Finite.mem_toFinset _).mp hu)).le,
            Or.inl (hlev_I u (T.mem_levelSet_iff.mp ((Set.Finite.mem_toFinset _).mp hu)).ge)⟩⟩
      left_inv := fun U₀ ↦ Subtype.ext <| (T.trunc N).rootedSubtreesEquiv.injective <|
        Subtype.ext <| Set.ext fun x ↦ by
          rw [rootedSubtreesEquiv_apply, rootedSubtreesEquiv_apply]
          dsimp only [Equiv.apply_symm_apply, rootedSubtreesEquiv_symm_apply, Subgraph.induce_verts,
            Set.mem_ofPred_eq]
          by_cases hxI : T.IsIVertex x.1
          · exact ⟨fun _ ↦ hU_has_I U₀ x hxI, fun _ ↦ Or.inl hxI⟩
          · obtain ⟨u, ⟨huF, hux⟩, _⟩ :=
              (hT.isFVertex_iff_existsUnique_maximalFVertices x.1).mp
                (T.isFVertex_iff_not_isIVertex.mpr hxI)
            let uf : Ffin := ⟨u, hF_mem.mpr huF⟩
            constructor
            · rintro (h | ⟨u', hu'x, Hu, hfu, hmem⟩)
              · exact (hxI h).elim
              · split_ifs at hfu with hu'_mem
                injection hfu with hHu; rw [← hHu] at hmem; simpa using hmem
            · intro hxU
              have hu_mem : (⟨u, hF_desc_lev u (hF_mem.mpr huF) u
                  (T.self_mem_closedDescendants u)⟩ : {v : V // T.level v ≤ N}) ∈ U₀.1.1.verts :=
                ((T.trunc N).rootedSubtreesEquiv U₀.1).2.2 hxU ((T.trunc_isAncestor_iff N).mpr hux)
              refine Or.inr ⟨uf, hux, _, dite_eq_left hu_mem, ?_⟩
              simpa using hxU
      right_inv := fun f ↦ funext fun u ↦ by
        simp only [rootedSubtreesEquiv_symm_apply, Subgraph.induce_verts, Set.mem_ofPred_eq]
        have hu_notI : ¬ T.IsIVertex u.1 :=
          T.isFVertex_iff_not_isIVertex.mp (T.mem_maximalFVertices_iff.mp (hF_mem.mp u.2)).1
        cases hfu : f u with
        | none =>
          refine dite_eq_right fun hmem ↦ ?_
          rcases hmem with huI | ⟨u', hu'u, Hu, hfu', _⟩
          · exact hu_notI huI
          · have huu' : u = u' := Subtype.ext <| by_contra fun hne ↦ Set.disjoint_left.mp
              (T.pairwise_disjoint_closedDescendants_maximalFVertices
                (fun (h : (⟨u.1, hF_mem.mp u.2⟩ : T.maximalFVertices) =
                    ⟨u'.1, hF_mem.mp u'.2⟩) ↦
                  hne (congrArg (fun x : T.maximalFVertices ↦ x.1) h)))
              (T.self_mem_closedDescendants u.1) hu'u
            subst huu'; rw [hfu] at hfu'; exact absurd hfu' (by simp)
        | some Hu =>
          have hu_in : T.IsIVertex u.1 ∨ ∃ (u' : Ffin) (hanc : T.IsAncestor u'.1 u.1)
              (Hu' : (T.sectorTree u'.1).rootedSubtrees), f u' = some Hu' ∧
                ⟨u.1, hanc⟩ ∈ ((T.sectorTree u'.1).rootedSubtreesEquiv Hu').1 :=
            Or.inr ⟨u, T.self_mem_closedDescendants u.1, Hu, hfu,
              ((T.sectorTree u.1).rootedSubtreesEquiv Hu).2.1⟩
          rw [dite_eq_left hu_in, Option.some.injEq]
          apply (T.sectorTree u.1).rootedSubtreesEquiv.injective
          rw [Equiv.apply_symm_apply]; apply Subtype.ext; ext w
          simp only [Set.mem_ofPred_eq]
          have hw_notI : ¬ T.IsIVertex w.1 := T.isFVertex_iff_not_isIVertex.mp
            (T.isFVertex_of_isDescendant w.2 (T.mem_maximalFVertices_iff.mp (hF_mem.mp u.2)).1)
          constructor
          · rintro (hwI | ⟨u', hu'w, Hu', hfu', hw_mem⟩)
            · exact (hw_notI hwI).elim
            · have huu' : u = u' := Subtype.ext <| by_contra fun hne ↦ Set.disjoint_left.mp
                (T.pairwise_disjoint_closedDescendants_maximalFVertices
                  (fun (h : (⟨u.1, hF_mem.mp u.2⟩ : T.maximalFVertices) =
                      ⟨u'.1, hF_mem.mp u'.2⟩) ↦
                    hne (congrArg (fun x : T.maximalFVertices ↦ x.1) h)))
                w.2 hu'w
              subst huu'; rw [hfu, Option.some.injEq] at hfu'; subst hfu'; exact hw_mem
          · intro hw; exact Or.inr ⟨u, w.2, Hu, hfu, hw⟩ }

/-- `\label{thm:LFOR-thin-poly}`: any LFOR-tree `T` of finite poset width (`T.width ≠ ⊤`) is
thin and has finitely many maximal `f`-vertices `F`, and for sufficiently large `h`,
`(T.trunc h).subtreeCount` equals a polynomial `P : Polynomial ℤ` of degree `hT.iSubtree.width`
and leading coefficient `∏ u ∈ F, (1 + (T.sectorTree u).subtreeCount)`. -/
theorem IsLFORTree.exists_polynomial_subtreeCount_of_width_ne_top {T : ORTree V}
    (hT : T.IsLFORTree) (hw : T.width ≠ ⊤) :
    T.IsThin ∧ ∃ (F : Finset V) (N : ℕ) (P : Polynomial ℤ),
      (F : Set V) = T.maximalFVertices ∧
      P.natDegree = hT.iSubtree.width.toNat ∧
      P.leadingCoeff = ∏ u ∈ F, (1 + ((T.sectorTree u).subtreeCount : ℤ)) ∧
      ∀ h ≥ N, ((T.trunc h).subtreeCount : ℤ) = P.eval (h : ℤ) := by
  classical
  have hw_eq := hT.width_eq_iSubtree_width_add_leaves_encard
  have hwI : hT.iSubtree.width ≠ ⊤ := fun h ↦ hw (by rw [hw_eq, h, top_add])
  have hthin : T.IsThin := T.isThin_iff.mpr ⟨hT, hwI⟩
  let hTi := hT.isLFORITree_iSubtree
  let w : ℕ := hT.iSubtree.width.toNat
  have hf_fin := hT.finite_isFVertex_of_width_ne_top hw
  have hF_fin := hT.finite_maximalFVertices_of_width_ne_top hw
  let F := hF_fin.toFinset
  obtain ⟨N_i, hN_i⟩ := (hTi.asympLeafCount_eq_coe_iff w).mp
    (hTi.width_eq_asympLeafCount.symm.trans (ENat.natCast_toNat hwI).symm)
  let N_f := (hf_fin.toFinset.sup T.level) + 1
  have hN_f : ∀ v : V, T.IsFVertex v → T.level v < N_f := fun v hv ↦
    Nat.lt_succ_of_le (Finset.le_sup (hf_fin.mem_toFinset.mpr hv))
  let N := max N_f N_i
  have hN_f' : ∀ v : V, T.IsFVertex v → T.level v < N := fun v hv ↦
    (hN_f v hv).trans_le (le_max_left N_f N_i)
  have hN_i' : ∀ k ≥ N, (hT.iSubtree.trunc k).leafCount = w := fun k hk ↦
    hN_i k ((le_max_right N_f N_i).trans hk)
  let LN := (hT.finite_levelSet N).toFinset
  have hlev_I : ∀ v ∈ T.levelSet N, T.IsIVertex v := fun v hv ↦ by_contra fun hnot ↦ by
    have := hN_f' v (T.isFVertex_iff_not_isIVertex.mpr hnot)
    have := T.mem_levelSet_iff.mp hv; omega
  have hLN_card : LN.card = w := by
    let e : LN ≃ hT.iSubtree.levelSet N :=
      ⟨fun v ↦ ⟨⟨v.1, hlev_I v.1 ((Set.Finite.mem_toFinset _).mp v.2)⟩,
          (hT.iSubtree_level _).trans (T.mem_levelSet_iff.mp ((Set.Finite.mem_toFinset _).mp v.2))⟩,
        fun x ↦ ⟨x.1.1, (Set.Finite.mem_toFinset _).mpr
          ((hT.iSubtree_level x.1).symm.trans (hT.iSubtree.mem_levelSet_iff.mp x.2))⟩,
        fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩
    let _ : Fintype (hT.iSubtree.levelSet N) := (hTi.1.finite_levelSet N).fintype
    rw [← Fintype.card_coe LN, Fintype.card_congr e, ← Nat.card_eq_fintype_card,
      ← hTi.trunc_leafCount_eq N, hN_i' N le_rfl]
  have := hT.finite_level_le N
  let _ : Fintype (T.trunc N).rootedSubtrees := Fintype.ofFinite _
  let act (U₀ : (T.trunc N).rootedSubtrees) : Finset V :=
    LN.filter fun v ↦ ∃ hv : T.level v ≤ N, ⟨v, hv⟩ ∈ U₀.1.verts
  let B : Polynomial ℤ := X + C (1 - (N : ℤ))
  have hB_mon : B.Monic := monic_X_add_C _
  have hB_deg : B.natDegree = 1 := natDegree_X_add_C _
  let S_full := Finset.univ.filter fun U₀ : (T.trunc N).rootedSubtrees ↦ (act U₀).card = w
  let S_rest := Finset.univ.filter fun U₀ : (T.trunc N).rootedSubtrees ↦ (act U₀).card < w
  let P : Polynomial ℤ := ∑ U₀ : (T.trunc N).rootedSubtrees, B ^ (act U₀).card
  have hact_le : ∀ U₀ : (T.trunc N).rootedSubtrees, (act U₀).card ≤ w := fun U₀ ↦
    (Finset.card_filter_le _ _).trans_eq hLN_card
  have hpart_U₀ : S_full ∪ S_rest = Finset.univ ∧ Disjoint S_full S_rest := by
    refine ⟨Finset.ext fun U₀ ↦ ?_, Finset.disjoint_left.mpr fun U₀ h1 h2 ↦ ?_⟩
    · simp only [S_full, S_rest, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have hle := hact_le U₀; omega
    · simp only [S_full, S_rest, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hact_eq_iff (U₀ : (T.trunc N).rootedSubtrees) :
      (act U₀).card = w ↔ ∀ u ∈ LN, ∃ hu : T.level u ≤ N, ⟨u, hu⟩ ∈ U₀.1.verts := by
    rw [← hLN_card]
    refine ⟨fun hcard u hu ↦ ?_, fun hall ↦ ?_⟩
    · have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
      have hu' : u ∈ LN.filter (fun v ↦ ∃ hv : T.level v ≤ N, ⟨v, hv⟩ ∈ U₀.1.verts) := by
        rw [heq]; exact hu
      exact (Finset.mem_filter.mp hu').2
    · exact congrArg Finset.card (Finset.filter_true_of_mem hall)
  let eFull := fullLevelRootedSubtreesEquiv hT hw hN_f'
  have heFull_dom : {U₀ : (T.trunc N).rootedSubtrees //
      ∀ u ∈ LN, ∃ hu : T.level u ≤ N, ⟨u, hu⟩ ∈ U₀.1.verts} ≃ S_full :=
    ⟨fun U₀ ↦ ⟨U₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hact_eq_iff U₀.1).mpr U₀.2⟩⟩,
      fun U₀ ↦ ⟨U₀.1, (hact_eq_iff U₀.1).mp (Finset.mem_filter.mp U₀.2).2⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  let _ : ∀ u : F, Fintype (T.sectorTree u.1).rootedSubtrees := fun u ↦ by
    have hu : u.1 ∈ T.maximalFVertices := (Set.Finite.mem_toFinset _).mp u.2
    have : Finite (T.closedDescendants u.1) :=
      (T.finite_closedDescendants_of_mem_maximalFVertices hu).to_subtype
    exact Fintype.ofFinite _
  let L : ℤ := ∏ u ∈ F, (1 + ((T.sectorTree u).subtreeCount : ℤ))
  have hSfull_card : (S_full.card : ℤ) = L := by
    rw [← Fintype.card_coe S_full, Fintype.card_congr (heFull_dom.symm.trans eFull),
      Fintype.card_pi, Nat.cast_prod]
    refine (Finset.prod_congr rfl fun u _ ↦ ?_).trans
      (Finset.prod_coe_sort F fun u ↦ (1 + ((T.sectorTree u).subtreeCount : ℤ)))
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← subtreeCount_def, Nat.cast_add,
      Nat.cast_one, add_comm]
  have hL_pos : 0 < L := Finset.prod_pos fun _ _ ↦ by positivity
  have hP_split : P = C L * B ^ w + ∑ U₀ ∈ S_rest, B ^ (act U₀).card := by
    dsimp only [P]
    rw [← hpart_U₀.1, Finset.sum_union hpart_U₀.2]
    congr 1
    calc ∑ U₀ ∈ S_full, B ^ (act U₀).card
        = ∑ _ ∈ S_full, B ^ w :=
          Finset.sum_congr rfl fun U₀ hU₀ ↦ by rw [(Finset.mem_filter.mp hU₀).2]
      _ = S_full.card • B ^ w := Finset.sum_const _
      _ = (S_full.card : Polynomial ℤ) * B ^ w := nsmul_eq_mul _ _
      _ = C (S_full.card : ℤ) * B ^ w := by rw [map_natCast]
      _ = C L * B ^ w := by rw [hSfull_card]
  have hlead_mon : (B ^ w).Monic := hB_mon.pow w
  have hlead_deg : (C L * B ^ w).natDegree = w := by
    rw [natDegree_C_mul hL_pos.ne', natDegree_pow, hB_deg, mul_one]
  have hlead_coeff : (C L * B ^ w).leadingCoeff = L := by
    have hmul_ne : (C L).leadingCoeff * (B ^ w).leadingCoeff ≠ 0 := by
      rw [leadingCoeff_C, hlead_mon.leadingCoeff, mul_one]; exact hL_pos.ne'
    rw [leadingCoeff_mul' hmul_ne, leadingCoeff_C, hlead_mon.leadingCoeff, mul_one]
  have hlead_ne : C L * B ^ w ≠ 0 := fun h0 ↦ by
    have hlc := congrArg leadingCoeff h0
    rw [leadingCoeff_zero, hlead_coeff] at hlc
    exact hL_pos.ne' hlc
  have hrest_deg : (∑ U₀ ∈ S_rest, B ^ (act U₀).card).degree < (C L * B ^ w).degree := by
    rw [degree_eq_natDegree hlead_ne, hlead_deg]
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe w)).mpr fun U₀ hU₀ ↦ ?_
    have hlt := (Finset.mem_filter.mp hU₀).2
    have hdeg_u : (B ^ (act U₀).card).degree = ((act U₀).card : WithBot ℕ) := by
      rw [degree_eq_natDegree (hB_mon.pow _).ne_zero, natDegree_pow, hB_deg, mul_one]
    rw [hdeg_u]; exact WithBot.coe_lt_coe.mpr hlt
  refine ⟨hthin, F, N, P, hF_fin.coe_toFinset, ?_, ?_, fun h hh ↦ ?_⟩
  · rw [hP_split, natDegree_add_eq_left_of_degree_lt hrest_deg, hlead_deg]
  · rw [hP_split, add_comm (C L * B ^ w), leadingCoeff_add_of_degree_lt hrest_deg, hlead_coeff]
  · have := hT.finite_level_le h
    let ActSet (U₀ : (T.trunc N).rootedSubtrees) :=
      {v : V // v ∈ T.levelSet N ∧ ∃ hv : T.level v ≤ N, ⟨v, hv⟩ ∈ U₀.1.verts}
    let eAct (U₀ : (T.trunc N).rootedSubtrees) : act U₀ ≃ ActSet U₀ :=
      ⟨fun u ↦ ⟨u.1, (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp u.2).1,
          (Finset.mem_filter.mp u.2).2⟩,
        fun u ↦ ⟨u.1, Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr u.2.1, u.2.2⟩⟩,
        fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    have hfin_sec : ∀ (U₀ : (T.trunc N).rootedSubtrees) (u : ActSet U₀),
        Finite ((T.sectorTree u.1).trunc (h - N)).rootedSubtrees := fun U₀ u ↦ by
      have : Finite {x : T.closedDescendants u.1 // (T.sectorTree u.1).level x ≤ h - N} :=
        Finite.of_injective (f := fun x ↦ (⟨x.1.1, by
          have := T.sectorTree_level_add u.1 x.1; have := x.2
          have := T.mem_levelSet_iff.mp u.2.1; omega⟩ : {v : V // T.level v ≤ h}))
          fun _ _ heq ↦ Subtype.ext (Subtype.ext (congrArg (fun z : {v : V // T.level v ≤ h} ↦
            z.1) heq))
      exact inferInstance
    let _ : ∀ U₀ : (T.trunc N).rootedSubtrees, Fintype (ActSet U₀) := fun U₀ ↦
      Fintype.ofEquiv (act U₀) (eAct U₀)
    let instSec : ∀ (U₀ : (T.trunc N).rootedSubtrees) (u : ActSet U₀),
        Fintype ((T.sectorTree u.1).trunc (h - N)).rootedSubtrees := fun U₀ u ↦
      let _ := hfin_sec U₀ u; Fintype.ofFinite _
    let _ : ∀ U₀ : (T.trunc N).rootedSubtrees, Fintype
        (∀ u : ActSet U₀, ((T.sectorTree u.1).trunc (h - N)).rootedSubtrees) := fun U₀ ↦
      let _ := instSec U₀; Pi.instFintype
    have heq_nat : (T.trunc h).subtreeCount = ∑ U₀ : (T.trunc N).rootedSubtrees,
        (h - N + 1) ^ (act U₀).card := by
      rw [subtreeCount_def, Nat.card_congr (truncRootedSubtreesEquiv hT hh),
        Nat.card_eq_fintype_card, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun U₀ _ ↦ ?_
      let _ := instSec U₀
      rw [Fintype.card_pi]
      trans ∏ _ : ActSet U₀, (h - N + 1)
      · refine Finset.prod_congr rfl fun u _ ↦ ?_
        rw [← Nat.card_eq_fintype_card, ← subtreeCount_def]
        exact sectorTree_trunc_subtreeCount_eq_add_one hT hN_f' hN_i' u.2.1 (h - N)
      · rw [Finset.prod_const, Finset.card_univ, ← Fintype.card_congr (eAct U₀), Fintype.card_coe]
    rw [heq_nat, Nat.cast_sum]
    dsimp only [P, B]
    change _ = (Polynomial.evalRingHom (h : ℤ))
      (∑ U₀ : (T.trunc N).rootedSubtrees, (X + C (1 - (N : ℤ))) ^ (act U₀).card)
    rw [map_sum]
    refine Finset.sum_congr rfl fun U₀ _ ↦ ?_
    simp only [coe_evalRingHom, eval_pow, eval_add, eval_X, eval_C]
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_sub hh, Nat.cast_one]
    congr 1; ring

/-- Sharp repaired `\label{prp:s-poly-LFOR}`: on any finite-width LFOR-tree `T`,
`(T.trunc h).subtreeCount` eventually equals a positive-leading-coefficient integer polynomial
of degree `hT.iSubtree.width.toNat` (which coincides with `T.asympLeafCount.toNat` when
`T.leaves = ∅`, and strictly differs from `T.asympLeafCount = T.width` whenever
`T.leaves.Nonempty`). -/
theorem IsLFORTree.exists_polynomial_subtreeCount_deg_iSubtree_width {T : ORTree V}
    (hT : T.IsLFORTree) (hw : T.width ≠ ⊤) :
    ∃ (N : ℕ) (P : Polynomial ℤ), 0 < P.leadingCoeff ∧
      (P.natDegree : ℕ∞) = hT.iSubtree.width ∧
      ∀ h ≥ N, ((T.trunc h).subtreeCount : ℤ) = P.eval (h : ℤ) := by
  obtain ⟨hT_thin, F, N, P, _, hdeg, hlead, heval⟩ :=
    exists_polynomial_subtreeCount_of_width_ne_top hT hw
  obtain ⟨_, hwI⟩ := T.isThin_iff.mp hT_thin
  refine ⟨N, P, ?_, hdeg ▸ ENat.natCast_toNat hwI, heval⟩
  rw [hlead]
  exact Finset.prod_pos fun _ _ ↦ by positivity

/-- `\label{cor:poly-vert}`: for any finite-width LFOR-tree `T` with maximal `f`-vertices `F`,
`(T.trunc h).subtreeCount` eventually equals a rational polynomial `Q : Polynomial ℚ` in the
truncation vertex count `n_h = Nat.card {v : V // T.level v ≤ h}`, of degree `w = hT.iSubtree.width`
and leading coefficient `(∏ u ∈ F, (1 + (T.sectorTree u).subtreeCount)) / w ^ w`. -/
theorem IsLFORTree.exists_polynomial_subtreeCount_card_of_width_ne_top {T : ORTree V}
    (hT : T.IsLFORTree) (hw : T.width ≠ ⊤) :
    T.IsThin ∧ ∃ (F : Finset V) (N : ℕ) (Q : Polynomial ℚ),
      (F : Set V) = T.maximalFVertices ∧
      let w := hT.iSubtree.width.toNat
      Q.natDegree = w ∧
      Q.leadingCoeff =
        (∏ u ∈ F, (1 + ((T.sectorTree u).subtreeCount : ℚ))) / ((w : ℚ) ^ w) ∧
      ∀ h ≥ N, ((T.trunc h).subtreeCount : ℚ) =
        Q.eval (Nat.card {v : V // T.level v ≤ h} : ℚ) := by
  classical
  obtain ⟨hthin, F, N₀, P, hF, hdeg, hlead, heval⟩ :=
    exists_polynomial_subtreeCount_of_width_ne_top hT hw
  obtain ⟨_, hwI⟩ := T.isThin_iff.mp hthin
  let hTi := hT.isLFORITree_iSubtree; let w := hT.iSubtree.width.toNat
  have hw_pos : 1 ≤ w := Nat.one_le_cast.mp
    (by rw [ENat.natCast_toNat hwI, hTi.width_eq_asympLeafCount]; exact hTi.one_le_asympLeafCount)
  have hw_ne : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf_fin := hT.finite_isFVertex_of_width_ne_top hw
  obtain ⟨N_i, hN_i⟩ := (hTi.asympLeafCount_eq_coe_iff w).mp
    (hTi.width_eq_asympLeafCount.symm.trans (ENat.natCast_toNat hwI).symm)
  let N_f := (hf_fin.toFinset.sup T.level) + 1
  let N := max N₀ (max N_f N_i)
  have hcard_lev : ∀ k ≥ N, Nat.card (T.levelSet k) = w := fun k hk ↦ by
    have hk_I : ∀ v ∈ T.levelSet k, T.IsIVertex v := fun v hv ↦ by_contra fun hnot ↦ by
      have hlt : T.level v < N_f := Nat.lt_succ_of_le (Finset.le_sup (hf_fin.mem_toFinset.mpr
        (T.isFVertex_iff_not_isIVertex.mpr hnot)))
      have := T.mem_levelSet_iff.mp hv; have := le_max_left N_f N_i
      have := le_max_right N₀ (max N_f N_i); omega
    let e : T.levelSet k ≃ hT.iSubtree.levelSet k :=
      ⟨fun v ↦ ⟨⟨v.1, hk_I v.1 v.2⟩, (hT.iSubtree_level _).trans (T.mem_levelSet_iff.mp v.2)⟩,
        fun x ↦ ⟨x.1.1, (hT.iSubtree_level x.1).symm.trans (hT.iSubtree.mem_levelSet_iff.mp x.2)⟩,
        fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩
    rw [Nat.card_congr e, ← hTi.trunc_leafCount_eq k]
    exact hN_i k ((le_max_right N_f N_i).trans ((le_max_right N₀ _).trans hk))
  have hcard_succ : ∀ k : ℕ, Nat.card {v : V // T.level v ≤ k + 1} =
      Nat.card {v : V // T.level v ≤ k} + Nat.card (T.levelSet (k + 1)) := fun k ↦ by
    have := hT.finite_level_le k; have := (hT.finite_levelSet (k + 1)).to_subtype
    have := hT.finite_level_le (k + 1); let _ := Fintype.ofFinite {v : V // T.level v ≤ k}
    let _ := Fintype.ofFinite (T.levelSet (k + 1))
    let _ := Fintype.ofFinite {v : V // T.level v ≤ k + 1}
    let e : {v : V // T.level v ≤ k} ⊕ T.levelSet (k + 1) ≃ {v : V // T.level v ≤ k + 1} :=
      ⟨Sum.elim (fun x ↦ ⟨x.1, Nat.le_succ_of_le x.2⟩) (fun x ↦ ⟨x.1, x.2.le⟩),
       fun y ↦ if hy : T.level y.1 ≤ k then Sum.inl ⟨y.1, hy⟩
         else Sum.inr ⟨y.1, by have := y.2; rw [mem_levelSet_iff]; omega⟩,
       fun | .inl x => by simp [x.2]
           | .inr x => by simp [show ¬ T.level x.1 ≤ k by rw [T.mem_levelSet_iff.mp x.2]; omega],
       fun y ↦ by by_cases hy : T.level y.1 ≤ k <;> simp [hy]⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← Fintype.card_congr e, Fintype.card_sum]
  have hcard_lin : ∀ h ≥ N, Nat.card {v : V // T.level v ≤ h} =
      Nat.card {v : V // T.level v ≤ N} + w * (h - N) := fun h hh ↦ by
    refine Nat.le_induction (by simp) (fun k hk ih ↦ ?_) h hh
    rw [hcard_succ k, ih, hcard_lev (k + 1) (hk.trans (Nat.le_succ k)),
      show k + 1 - N = (k - N) + 1 by omega, Nat.mul_succ, Nat.add_assoc]
  let Pℚ := P.map (Int.castRingHom ℚ)
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, leadingCoeff_zero] at hlead
    have : 0 < ∏ u ∈ F, (1 + ((T.sectorTree u).subtreeCount : ℤ)) :=
      Finset.prod_pos fun _ _ ↦ by positivity
    omega
  have hPℚ_deg : Pℚ.natDegree = w := by
    rw [natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hPℚ_lead : Pℚ.leadingCoeff =
      ∏ u ∈ F, (1 + ((T.sectorTree u).subtreeCount : ℚ)) := by
    rw [leadingCoeff_map_of_injective Int.cast_injective, hlead]; simp
  let L : Polynomial ℚ := C (1 / (w : ℚ)) * X +
    C ((N : ℚ) - (Nat.card {v : V // T.level v ≤ N} : ℚ) / (w : ℚ))
  have hL_deg : L.natDegree = 1 := by
    dsimp only [L]; rw [natDegree_add_C, natDegree_C_mul_X _ (one_div_ne_zero hw_ne)]
  refine ⟨hthin, F, N, Pℚ.comp L, hF, by rw [natDegree_comp, hPℚ_deg, hL_deg, mul_one], ?_,
    fun h hh ↦ ?_⟩
  · rw [leadingCoeff_comp (by rw [hL_deg]; exact one_ne_zero), hPℚ_lead,
      show L.leadingCoeff = 1 / (w : ℚ) by rw [leadingCoeff, hL_deg]; simp [L],
      hPℚ_deg, one_div_pow, mul_one_div]
  · have hL_eval : L.eval (Nat.card {v : V // T.level v ≤ h} : ℚ) = (h : ℚ) := by
      rw [hcard_lin h hh]
      simp only [L, eval_add, eval_mul, eval_C, eval_X, Nat.cast_add, Nat.cast_mul,
        Nat.cast_sub hh]; field_simp [hw_ne]; ring
    rw [eval_comp, hL_eval, show Pℚ.eval (h : ℚ) = ((P.eval (h : ℤ) : ℤ) : ℚ) by simp [Pℚ],
      ← heval h ((le_max_left N₀ _).trans hh)]
    norm_cast

end ORTree
end Papers.arxiv_2312_11379
