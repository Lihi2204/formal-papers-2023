module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique G. Alvarado, Louisa Catalano, Tomás
   Merchán, Lisa Naples, "Asymptotics of maximum distance minimizers", arXiv:2309.08055,
   https://arxiv.org/abs/2309.08055, DOI: https://doi.org/10.1007/s10231-026-01702-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2309_08055.NoLoops

import PaperLib.MeasureTheory.Geometric.WazewskiContinuum
import PaperLib.Topology.Path.Arc
import PaperLib.Topology.Path.ArcConnected
import PaperLib.Topology.Path.FirstHit
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Connected.LocallyPathConnected
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Rooted Tree Structure and Pruning for Maximum Distance Minimizers

Formalizes Section 4.1 rooted tree terminology (`IsSubtree`, `IsSubRoot`, `IsLooseBranch`,
`subRoot`, `IsNonCovering`, `IsBranchPoint`, `IsTopBranchPoint`, `directedOpenArc`, `IsLimb`,
`IsDescendant`, `IsChild`, `descendantPath`, `eraseDescendantPath`) and Lemma 4.6 (`(P1)`–`(P3)`)
on `IsRectifiableTree Γ` in both the `Metric.cthickening r E` and un-thickened Remark 4.9 settings.

## Source correspondence

- Section 4.1 (`arXiv:2309.08055`, `AsymptoticsPaper.tex` lines 887–952 & 997–999):
  `(P1)` `no_nonCovering_looseBranch_cthickening`,
  `no_nonCovering_looseBranch_of_isMaxDistMinimizer`;
  `(P2)` `hausdorffMeasure_limb_le_four_mul_cthickening`,
  `hausdorffMeasure_limb_le_four_mul_of_isMaxDistMinimizer`;
  `(P3)` `finite_branchPoints_diff_cthickening`,
  `finite_branchPoints_diff_cthickening_of_isMaxDistMinimizer`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_08055

open Filter Function Metric MeasureTheory MeasureTheory.Measure Set Bornology Topology
open scoped ENNReal NNReal unitInterval RealInnerProductSpace

/-! ### Rooted tree definitions and unfolding APIs -/

section TreeDefs
variable {n : ℕ} {E Γ T : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ}
variable {z x y w w' x' p : EuclideanSpace ℝ (Fin n)} {η : Set (EuclideanSpace ℝ (Fin n))}
/-- `T` is a subtree of `Γ` if `T ⊆ Γ`, `T` is a rectifiable curve, and `T` is nontrivial. -/
def IsSubtree (Γ T : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  T ⊆ Γ ∧ IsRectifiableCurve T ∧ T.Nontrivial
theorem isSubtree_def (Γ T : Set (EuclideanSpace ℝ (Fin n))) :
    IsSubtree Γ T = (T ⊆ Γ ∧ IsRectifiableCurve T ∧ T.Nontrivial) := rfl
@[simp, grind =] theorem isSubtree_iff :
    IsSubtree Γ T ↔ T ⊆ Γ ∧ IsRectifiableCurve T ∧ T.Nontrivial := Iff.rfl
namespace IsSubtree
theorem subset (h : IsSubtree Γ T) : T ⊆ Γ := h.1
theorem isRectifiableCurve (h : IsSubtree Γ T) : IsRectifiableCurve T := h.2.1
theorem nontrivial (h : IsSubtree Γ T) : T.Nontrivial := h.2.2
theorem isRectifiableTree (hΓ : IsRectifiableTree Γ) (h : IsSubtree Γ T) : IsRectifiableTree T :=
  isRectifiableTree_iff.mpr ⟨h.2.1, fun _ hJ ↦ hΓ.not_isJordanCurve (hJ.trans h.1)⟩
theorem hausdorffMeasure_pos (h : IsSubtree Γ T) : 0 < μH[1] T :=
  let ⟨_, hx, _, hy, hxy⟩ := h.2.2
  (edist_pos.mpr hxy).trans_le (h.2.1.edist_le_hausdorffMeasure hx hy)
theorem toReal_hausdorffMeasure_pos (h : IsSubtree Γ T) : 0 < (μH[1] T).toReal :=
  ENNReal.toReal_pos h.hausdorffMeasure_pos.ne' h.2.1.hausdorffMeasure_ne_top
end IsSubtree
/-- `x` is a sub-root of `T` in `Γ` if `x ∈ T` and every closed `ε`-ball meets `Γ \ T`. -/
def IsSubRoot (Γ T : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ T ∧ ∀ ε > 0, (Metric.closedBall x ε ∩ (Γ \ T)).Nonempty
theorem isSubRoot_def (Γ T : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    IsSubRoot Γ T x = (x ∈ T ∧ ∀ ε > 0, (Metric.closedBall x ε ∩ (Γ \ T)).Nonempty) := rfl
@[simp, grind =] theorem isSubRoot_iff :
    IsSubRoot Γ T x ↔ x ∈ T ∧ ∀ ε > 0, (Metric.closedBall x ε ∩ (Γ \ T)).Nonempty := Iff.rfl
theorem isSubRoot_iff_mem_closure : IsSubRoot Γ T x ↔ x ∈ T ∧ x ∈ closure (Γ \ T) := by
  rw [isSubRoot_iff, Metric.mem_closure_iff]; refine and_congr_right fun _ ↦ ⟨fun h ε hε ↦ ?_,
    fun h ε hε ↦ let ⟨y, hyS, hyx⟩ := h ε hε; ⟨y, mem_closedBall.mpr (dist_comm y x ▸ hyx.le), hyS⟩⟩
  let ⟨y, hyB, hyS⟩ := h (ε / 2) (half_pos hε)
  exact ⟨y, hyS, (dist_comm x y ▸ mem_closedBall.mp hyB).trans_lt (half_lt_self hε)⟩
/-- `T` is a loose branch of `Γ` if `IsSubtree Γ T` and `T` has a unique sub-root `x` with
`(Γ \ T) ∪ {x}` connected. -/
def IsLooseBranch (Γ T : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsSubtree Γ T ∧ ∃ x, (∀ y, IsSubRoot Γ T y ↔ y = x) ∧ IsConnected ((Γ \ T) ∪ {x})
theorem isLooseBranch_def (Γ T : Set (EuclideanSpace ℝ (Fin n))) : IsLooseBranch Γ T =
    (IsSubtree Γ T ∧ ∃ x, (∀ y, IsSubRoot Γ T y ↔ y = x) ∧ IsConnected ((Γ \ T) ∪ {x})) := rfl
@[simp, grind =] theorem isLooseBranch_iff : IsLooseBranch Γ T ↔
    IsSubtree Γ T ∧ ∃ x, (∀ y, IsSubRoot Γ T y ↔ y = x) ∧ IsConnected ((Γ \ T) ∪ {x}) := Iff.rfl
/-- Canonical sub-root `x_T` of `T` in `Γ` (or `0` when none exists uniquely). -/
noncomputable def subRoot (Γ T : Set (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (∃ x, (∀ y, IsSubRoot Γ T y ↔ y = x) ∧ IsConnected ((Γ \ T) ∪ {x}))
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)
theorem subRoot_def (Γ T : Set (EuclideanSpace ℝ (Fin n))) : subRoot Γ T =
    @dite _ (∃ x, (∀ y, IsSubRoot Γ T y ↔ y = x) ∧ IsConnected ((Γ \ T) ∪ {x}))
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl
namespace IsLooseBranch
theorem isSubtree (h : IsLooseBranch Γ T) : IsSubtree Γ T := h.1
theorem isSubRoot_iff_eq_subRoot (h : IsLooseBranch Γ T) : IsSubRoot Γ T y ↔ y = subRoot Γ T :=
  (subRoot_def Γ T).symm ▸ dite_eq_left_of_eq_true (eq_true h.2) ▸ h.2.choose_spec.1 y
theorem isSubRoot_subRoot (h : IsLooseBranch Γ T) : IsSubRoot Γ T (subRoot Γ T) :=
  h.isSubRoot_iff_eq_subRoot.mpr rfl
theorem eq_subRoot_of_isSubRoot (h : IsLooseBranch Γ T) (hy : IsSubRoot Γ T y) :
    y = subRoot Γ T := h.isSubRoot_iff_eq_subRoot.mp hy
theorem isConnected_sdiff_union_subRoot (h : IsLooseBranch Γ T) :
    IsConnected ((Γ \ T) ∪ {subRoot Γ T}) :=
  (subRoot_def Γ T).symm ▸ dite_eq_left_of_eq_true (eq_true h.2) ▸ h.2.choose_spec.2
theorem isRectifiableCurve_sdiff_union_subRoot (hΓ : IsRectifiableCurve Γ)
    (h : IsLooseBranch Γ T) : IsRectifiableCurve ((Γ \ T) ∪ {subRoot Γ T}) := by
  let x := subRoot Γ T; have hsub : (Γ \ T) ∪ {x} ⊆ Γ :=
    union_subset sdiff_subset (singleton_subset_iff.mpr (h.1.subset h.isSubRoot_subRoot.1))
  have hcl : IsClosed ((Γ \ T) ∪ {x}) := closure_subset_iff_isClosed.mp <| by
    rw [closure_union, closure_singleton]; exact union_subset (fun y hy ↦ by_cases
      (fun hyT : y ∈ T ↦ Or.inr (mem_singleton_iff.mpr
        (h.eq_subRoot_of_isSubRoot (isSubRoot_iff_mem_closure.mpr ⟨hyT, hy⟩))))
      (fun h ↦ Or.inl ⟨closure_minimal sdiff_subset hΓ.isClosed hy, h⟩)) subset_union_right
  exact isRectifiableCurve_iff.mpr ⟨⟨x, Or.inr rfl⟩, hΓ.isCompact.of_isClosed_subset hcl hsub,
    h.isConnected_sdiff_union_subRoot, (measure_mono hsub).trans_lt hΓ.hausdorffMeasure_lt_top⟩
theorem hausdorffMeasure_sdiff_union_subRoot_add (_hΓ : IsRectifiableCurve Γ)
    (h : IsLooseBranch Γ T) : μH[1] ((Γ \ T) ∪ {subRoot Γ T}) + μH[1] T = μH[1] Γ := by
  have := nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin n)) one_pos; let x := subRoot Γ T
  have hm := measure_union_add_inter ((Γ \ T) ∪ {x}) h.1.2.1.isClosed.measurableSet (μ := μH[1])
  rw [show ((Γ \ T) ∪ {x}) ∪ T = Γ by rw [union_right_comm, sdiff_union_of_subset h.1.subset,
      union_eq_self_of_subset_right (singleton_subset_iff.mpr (h.1.subset h.isSubRoot_subRoot.1))],
    show ((Γ \ T) ∪ {x}) ∩ T = {x} from Set.ext fun y ↦ ⟨fun ⟨hy, hyT⟩ ↦ hy.resolve_left (·.2 hyT),
      fun h' ↦ ⟨Or.inr h', h' ▸ h.isSubRoot_subRoot.1⟩⟩, measure_singleton, add_zero] at hm
  exact hm.symm
end IsLooseBranch
/-- On a rectifiable tree, a sub-root `x` with `(Γ \ T) ∪ {x}` connected is unique. -/
theorem isLooseBranch_iff_exists_isSubRoot (hΓ : IsRectifiableTree Γ) :
    IsLooseBranch Γ T ↔ IsSubtree Γ T ∧ ∃ x, IsSubRoot Γ T x ∧ IsConnected ((Γ \ T) ∪ {x}) := by
  refine ⟨fun ⟨hT, x, hx, hc⟩ ↦ ⟨hT, x, (hx x).mpr rfl, hc⟩,
    fun ⟨hT, x, hx, hc⟩ ↦ ⟨hT, x, fun y ↦ ⟨fun hy ↦ ?_, fun h ↦ h ▸ hx⟩, hc⟩⟩
  by_contra hyx; let S := (Γ \ T) ∪ {x}
  have hS_sub : S ⊆ Γ := union_subset sdiff_subset (singleton_subset_iff.mpr (hT.subset hx.1))
  have hcl_sub : closure S ⊆ Γ := closure_minimal hS_sub hΓ.isClosed
  have hcl_c : IsRectifiableCurve (closure S) := isRectifiableCurve_iff.mpr ⟨⟨x, subset_closure
    (Or.inr rfl)⟩, hΓ.isCompact.of_isClosed_subset isClosed_closure hcl_sub, hc.closure,
    (measure_mono hcl_sub).trans_lt hΓ.hausdorffMeasure_lt_top⟩
  obtain ⟨α₁, hα₁, hα₁T⟩ := hT.2.1.isPathConnected.exists_injective_path hx.1 hy.1 (Ne.symm hyx)
  obtain ⟨α₂, hα₂, hα₂S⟩ := hcl_c.isPathConnected.exists_injective_path (subset_closure
    (Or.inr rfl)) (closure_mono subset_union_left (isSubRoot_iff_mem_closure.mp hy).2) (Ne.symm hyx)
  have := nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin n)) one_pos
  have hzero : μH[1] (range α₁) = 0 := le_antisymm ((measure_mono fun p hp ↦
    if hpx : p = x then Or.inr hpx else Or.inl ⟨hα₂S (hΓ.range_eq_of_injective_path hα₁ hα₂
      (hα₁T.trans hT.subset) (hα₂S.trans hcl_sub) ▸ hp), fun hpS ↦ hpS.elim (·.2 (hα₁T hp)) hpx⟩
    ).trans ((measure_union_le ((closure S \ S) : Set _) {x}).trans_eq (by
      rw [hc.hausdorffMeasure_closure_diff_eq_zero
        (ne_top_of_le_ne_top hΓ.hausdorffMeasure_ne_top (measure_mono hS_sub)),
        measure_singleton, add_zero]))) bot_le
  exact hyx (edist_eq_zero.mp (le_antisymm (hzero ▸ (isConnected_univ.image α₁
    α₁.continuous.continuousOn |>.edist_le_hausdorffMeasure ⟨0, mem_univ 0, α₁.source⟩
    ⟨1, mem_univ 1, α₁.target⟩).trans_eq (congrArg _ image_univ)) bot_le)).symm
/-- `T` is non-covering with respect to `E` at scale `r` if `Disjoint T (cthickening (2 * r) E)`. -/
def IsNonCovering (E : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ)
    (T : Set (EuclideanSpace ℝ (Fin n))) : Prop := Disjoint T (Metric.cthickening (2 * r) E)
theorem isNonCovering_def (E : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ)
    (T : Set (EuclideanSpace ℝ (Fin n))) :
    IsNonCovering E r T = Disjoint T (Metric.cthickening (2 * r) E) := rfl
@[simp, grind =] theorem isNonCovering_iff :
    IsNonCovering E r T ↔ Disjoint T (Metric.cthickening (2 * r) E) := Iff.rfl
/-- `x ∈ Γ` is a branch point of `(Γ, z)` if `x = z` or small `closedBall x ε` complements have
`≥ 3` connected components (`ENat.card`). -/
def IsBranchPoint (Γ : Set (EuclideanSpace ℝ (Fin n))) (z x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ Γ ∧ (x = z ∨ ∃ ε₀ > 0, ∀ ε,
    0 < ε → ε < ε₀ → 3 ≤ ENat.card (ConnectedComponents ↥(Γ \ Metric.closedBall x ε)))
theorem isBranchPoint_def (Γ : Set (EuclideanSpace ℝ (Fin n))) (z x : EuclideanSpace ℝ (Fin n)) :
    IsBranchPoint Γ z x = (x ∈ Γ ∧ (x = z ∨ ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      3 ≤ ENat.card (ConnectedComponents ↥(Γ \ Metric.closedBall x ε)))) := rfl
@[simp, grind =] theorem isBranchPoint_iff : IsBranchPoint Γ z x ↔ x ∈ Γ ∧ (x = z ∨ ∃ ε₀ > 0,
    ∀ ε, 0 < ε → ε < ε₀ → 3 ≤ ENat.card (ConnectedComponents ↥(Γ \ Metric.closedBall x ε))) :=
  Iff.rfl
theorem IsBranchPoint.mem (h : IsBranchPoint Γ z x) : x ∈ Γ := h.1
theorem isBranchPoint_root (hz : z ∈ Γ) : IsBranchPoint Γ z z := ⟨hz, Or.inl rfl⟩
/-- Topological cut-point valence `≥ 3` at `x ∈ Γ` (or `x = z`). -/
def IsTopBranchPoint (Γ : Set (EuclideanSpace ℝ (Fin n))) (z x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ Γ ∧ (x = z ∨ 3 ≤ ENat.card (ConnectedComponents ↥(Γ \ {x})))
theorem isTopBranchPoint_def (Γ : Set (EuclideanSpace ℝ (Fin n))) (z x : EuclideanSpace ℝ (Fin n)) :
    IsTopBranchPoint Γ z x = (x ∈ Γ ∧ (x = z ∨ 3 ≤ ENat.card (ConnectedComponents ↥(Γ \ {x})))) :=
  rfl
@[simp, grind =] theorem isTopBranchPoint_iff : IsTopBranchPoint Γ z x ↔
    x ∈ Γ ∧ (x = z ∨ 3 ≤ ENat.card (ConnectedComponents ↥(Γ \ {x}))) := Iff.rfl
/-- The open simple arc `treeArc Γ x y \ {x, y}` in `Γ` between `x` and `y`. -/
noncomputable def directedOpenArc (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) := treeArc Γ x y \ {x, y}
theorem directedOpenArc_def (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) : directedOpenArc Γ x y = treeArc Γ x y \ {x, y} := rfl
@[simp, grind =] theorem mem_directedOpenArc_iff :
    w ∈ directedOpenArc Γ x y ↔ w ∈ treeArc Γ x y ∧ w ≠ x ∧ w ≠ y := by
  simp [directedOpenArc_def, mem_insert_iff, not_or]
@[simp] theorem directedOpenArc_self (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : directedOpenArc Γ x x = ∅ := by
  ext w; simp only [mem_directedOpenArc_iff, mem_empty_iff_false, iff_false]; rintro ⟨hw, hwx, -⟩
  by_cases hex : ∃ α : Path x x, Injective α ∧ range α ⊆ Γ
  · exact zero_ne_one (congrArg Subtype.val
      (hex.choose_spec.1 (hex.choose.source.trans hex.choose.target.symm)))
  · rw [treeArc_def, dite_eq_right_of_eq_false (eq_false hex)] at hw; split_ifs at hw <;> simp_all
theorem IsRectifiableTree.directedOpenArc_comm (hΓ : IsRectifiableTree Γ)
    (x y : EuclideanSpace ℝ (Fin n)) : directedOpenArc Γ x y = directedOpenArc Γ y x := by
  rw [directedOpenArc_def, directedOpenArc_def, hΓ.treeArc_comm, pair_comm]
theorem hausdorffMeasure_directedOpenArc (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) : μH[1] (directedOpenArc Γ x y) = μH[1] (treeArc Γ x y) :=
  have := nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin n)) one_pos
  measure_sdiff_null ((Set.toFinite ({x, y} : Set _)).measure_zero μH[1])
/-- `η` is the limb from `x` to `y` in `(Γ, z)` if `x ≠ y` are consecutive branch points. -/
def IsLimb (Γ : Set (EuclideanSpace ℝ (Fin n))) (z x y : EuclideanSpace ℝ (Fin n))
    (η : Set (EuclideanSpace ℝ (Fin n))) : Prop := x ∈ Γ ∧ y ∈ Γ ∧ x ≠ y ∧
  IsBranchPoint Γ z x ∧ IsBranchPoint Γ z y ∧
  (∀ w ∈ directedOpenArc Γ x y, ¬ IsBranchPoint Γ z w) ∧ η = directedOpenArc Γ x y
theorem isLimb_def (Γ : Set (EuclideanSpace ℝ (Fin n))) (z x y : EuclideanSpace ℝ (Fin n))
    (η : Set (EuclideanSpace ℝ (Fin n))) : IsLimb Γ z x y η = (x ∈ Γ ∧ y ∈ Γ ∧ x ≠ y ∧
      IsBranchPoint Γ z x ∧ IsBranchPoint Γ z y ∧
      (∀ w ∈ directedOpenArc Γ x y, ¬ IsBranchPoint Γ z w) ∧ η = directedOpenArc Γ x y) := rfl
@[simp, grind =] theorem isLimb_iff : IsLimb Γ z x y η ↔ x ∈ Γ ∧ y ∈ Γ ∧ x ≠ y ∧
    IsBranchPoint Γ z x ∧ IsBranchPoint Γ z y ∧
    (∀ w ∈ directedOpenArc Γ x y, ¬ IsBranchPoint Γ z w) ∧ η = directedOpenArc Γ x y := Iff.rfl
/-- `w'` is a descendant of `w` in `(Γ, z)` if `w ≠ w'` and `w ∈ treeArc Γ z w'`. -/
def IsDescendant (Γ : Set (EuclideanSpace ℝ (Fin n))) (z w w' : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsBranchPoint Γ z w ∧ IsBranchPoint Γ z w' ∧ w ≠ w' ∧ w ∈ treeArc Γ z w'
theorem isDescendant_def (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (z w w' : EuclideanSpace ℝ (Fin n)) : IsDescendant Γ z w w' =
    (IsBranchPoint Γ z w ∧ IsBranchPoint Γ z w' ∧ w ≠ w' ∧ w ∈ treeArc Γ z w') := rfl
@[simp, grind =] theorem isDescendant_iff : IsDescendant Γ z w w' ↔
    IsBranchPoint Γ z w ∧ IsBranchPoint Γ z w' ∧ w ≠ w' ∧ w ∈ treeArc Γ z w' := Iff.rfl
/-- `w'` is a child of `w` in `(Γ, z)` if it is a descendant with no intermediate branch points. -/
def IsChild (Γ : Set (EuclideanSpace ℝ (Fin n))) (z w w' : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsDescendant Γ z w w' ∧ ∀ u ∈ directedOpenArc Γ w w', ¬ IsBranchPoint Γ z u
theorem isChild_def (Γ : Set (EuclideanSpace ℝ (Fin n))) (z w w' : EuclideanSpace ℝ (Fin n)) :
    IsChild Γ z w w' = (IsDescendant Γ z w w' ∧
      ∀ u ∈ directedOpenArc Γ w w', ¬ IsBranchPoint Γ z u) := rfl
@[simp, grind =] theorem isChild_iff : IsChild Γ z w w' ↔
    IsDescendant Γ z w w' ∧ ∀ u ∈ directedOpenArc Γ w w', ¬ IsBranchPoint Γ z u := Iff.rfl
theorem IsChild.isLimb (h : IsChild Γ z w w') : IsLimb Γ z w w' (directedOpenArc Γ w w') :=
  ⟨h.1.1.mem, h.1.2.1.mem, h.1.2.2.1, h.1.1, h.1.2.1, h.2, rfl⟩
/-- The descendant path of `x` associated to `x'` in `(Γ, z)`. -/
noncomputable def descendantPath (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (z x x' : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  directedOpenArc Γ x x' ∪ {x'} ∪ {d | IsDescendant Γ z x' d} ∪
    ⋃ (u : EuclideanSpace ℝ (Fin n)) (d : EuclideanSpace ℝ (Fin n)) (_ : IsDescendant Γ z x' d)
      (_ : IsChild Γ z u d), directedOpenArc Γ u d
theorem descendantPath_def (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (z x x' : EuclideanSpace ℝ (Fin n)) : descendantPath Γ z x x' =
    directedOpenArc Γ x x' ∪ {x'} ∪ {d | IsDescendant Γ z x' d} ∪
      ⋃ (u : EuclideanSpace ℝ (Fin n)) (d : EuclideanSpace ℝ (Fin n)) (_ : IsDescendant Γ z x' d)
        (_ : IsChild Γ z u d), directedOpenArc Γ u d := rfl
@[simp, grind =] theorem mem_descendantPath_iff : p ∈ descendantPath Γ z x x' ↔
    ((p ∈ directedOpenArc Γ x x' ∨ p = x') ∨ IsDescendant Γ z x' p) ∨
      ∃ u d, IsDescendant Γ z x' d ∧ IsChild Γ z u d ∧ p ∈ directedOpenArc Γ u d := by
  rw [descendantPath_def]; simp only [mem_union, mem_singleton_iff, mem_ofPred_eq, mem_iUnion,
    exists_prop]
/-- Erasing the descendant path of `x` associated to `x'` from `T ⊆ ℝⁿ`. -/
noncomputable def eraseDescendantPath (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (z x x' : EuclideanSpace ℝ (Fin n)) (T : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) := T \ descendantPath Γ z x x'
theorem eraseDescendantPath_def (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (z x x' : EuclideanSpace ℝ (Fin n)) (T : Set (EuclideanSpace ℝ (Fin n))) :
    eraseDescendantPath Γ z x x' T = T \ descendantPath Γ z x x' := rfl
@[simp, grind =] theorem mem_eraseDescendantPath_iff :
    p ∈ eraseDescendantPath Γ z x x' T ↔ p ∈ T ∧ p ∉ descendantPath Γ z x x' := Iff.rfl
end TreeDefs

/-! ### Component cardinality characterizations (`ENat.card`) -/

private lemma k_le_enatCard_iff {X : Type*} [TopologicalSpace X] {S : Set X} {k : ℕ} :
    (k : ℕ∞) ≤ ENat.card (ConnectedComponents ↥S) ↔ ∃ f : Fin k → X, (∀ i, f i ∈ S) ∧
      Pairwise fun i j ↦ connectedComponentIn S (f i) ≠ connectedComponentIn S (f j) := by
  classical
  refine ⟨fun hk ↦ ?_, fun ⟨f, hfS, hpair⟩ ↦ ?_⟩
  · obtain ⟨g, hg⟩ : ∃ g : Fin k → ConnectedComponents ↥S, Injective g := by
      by_cases hfin : Finite (ConnectedComponents ↥S)
      · have := Fintype.ofFinite (ConnectedComponents ↥S); rw [ENat.card_eq_coe_fintype_card] at hk
        exact ⟨fun i ↦ (Fintype.equivFin _).symm (i.castLE (by exact_mod_cast hk)),
          (Fintype.equivFin _).symm.injective.comp (Fin.castLE_injective (by exact_mod_cast hk))⟩
      · have : Infinite (ConnectedComponents ↥S) := not_finite_iff_infinite.mp hfin
        exact ⟨fun i ↦ Infinite.natEmbedding _ i.1,
          (Infinite.natEmbedding _).injective.comp Fin.val_injective⟩
    choose u hu using fun i ↦ ConnectedComponents.surjective_coe (g i)
    exact ⟨fun i ↦ (u i).1, fun i ↦ (u i).2, fun i j hij heq ↦ hij (hg ((hu i).symm.trans
      (((ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (u i).2 (u j).2).mpr heq).trans
        (hu j))))⟩
  · simpa [ENat.card_eq_coe_fintype_card] using ENat.card_le_card_of_injective
      (f := fun i : Fin k ↦ (↑(⟨f i, hfS i⟩ : ↥S) : ConnectedComponents ↥S)) fun i j h ↦
        by_contra fun hij ↦ hpair hij
          ((ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (hfS i) (hfS j)).mp h)

/-- Equivalence between `2 ≤ ENat.card (ConnectedComponents ↥S)` and two separated points. -/
theorem two_le_enatCard_connectedComponents_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    2 ≤ ENat.card (ConnectedComponents ↥S) ↔
      ∃ x₁ ∈ S, ∃ x₂ ∈ S, connectedComponentIn S x₁ ≠ connectedComponentIn S x₂ := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) by rfl, k_le_enatCard_iff]
  exact ⟨fun ⟨f, hf, hp⟩ ↦ ⟨f 0, hf 0, f 1, hf 1, hp (by decide)⟩,
    fun ⟨x₁, hx₁, x₂, hx₂, h12⟩ ↦ ⟨![x₁, x₂], fun i ↦ by fin_cases i <;> assumption,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩⟩

/-- Equivalence between `3 ≤ ENat.card (ConnectedComponents ↥S)` and three separated points. -/
theorem three_le_enatCard_connectedComponents_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    3 ≤ ENat.card (ConnectedComponents ↥S) ↔ ∃ x₁ ∈ S, ∃ x₂ ∈ S, ∃ x₃ ∈ S,
      connectedComponentIn S x₁ ≠ connectedComponentIn S x₂ ∧
      connectedComponentIn S x₁ ≠ connectedComponentIn S x₃ ∧
      connectedComponentIn S x₂ ≠ connectedComponentIn S x₃ := by
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) by rfl, k_le_enatCard_iff]
  exact ⟨fun ⟨f, hf, hp⟩ ↦ ⟨f 0, hf 0, f 1, hf 1, f 2, hf 2, hp (by decide), hp (by decide),
      hp (by decide)⟩, fun ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23⟩ ↦
      ⟨![x₁, x₂, x₃], fun i ↦ by fin_cases i <;> assumption,
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩⟩

/-- Every topological branch point (`IsTopBranchPoint`) is a metric-ball branch point. -/
theorem IsTopBranchPoint.isBranchPoint {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))}
    {z x : EuclideanSpace ℝ (Fin n)} (h : IsTopBranchPoint Γ z x) : IsBranchPoint Γ z x := by
  refine ⟨h.1, h.2.imp id fun h3 ↦ ?_⟩
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ :=
    three_le_enatCard_connectedComponents_iff.mp h3
  refine ⟨min (dist p₁ x) (min (dist p₂ x) (dist p₃ x)),
    lt_min (dist_pos.mpr hp₁.2) (lt_min (dist_pos.mpr hp₂.2) (dist_pos.mpr hp₃.2)),
    fun ε hε0 hε ↦ three_le_enatCard_connectedComponents_iff.mpr ?_⟩
  have hm : ∀ {p}, p ∈ Γ \ {x} → ε < dist p x → p ∈ Γ \ Metric.closedBall x ε :=
    fun hp hlt ↦ ⟨hp.1, fun h ↦ (mem_closedBall.mp h).not_gt hlt⟩
  have hsep : ∀ {a b}, a ∈ Γ \ Metric.closedBall x ε → b ∈ Γ \ Metric.closedBall x ε →
      connectedComponentIn (Γ \ {x}) a ≠ connectedComponentIn (Γ \ {x}) b →
      connectedComponentIn (Γ \ Metric.closedBall x ε) a ≠
        connectedComponentIn (Γ \ Metric.closedBall x ε) b := fun {a _} _ hb hne heq ↦ hne
    (connectedComponentIn_eq (connectedComponentIn_mono a (sdiff_subset_sdiff_right
      (singleton_subset_iff.mpr (mem_closedBall_self hε0.le)))
      (heq.symm ▸ mem_connectedComponentIn hb)))
  have h1 := hm hp₁ (hε.trans_le (min_le_left _ _))
  have h2 := hm hp₂ (hε.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have h3' := hm hp₃ (hε.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  exact ⟨p₁, h1, p₂, h2, p₃, h3', hsep h1 h2 h12, hsep h1 h3' h13, hsep h2 h3' h23⟩

/-! ### Topological structure of rectifiable curves and trees -/

/-- Every rectifiable curve `Γ ⊆ ℝⁿ` is locally path-connected in the subspace topology. -/
theorem IsRectifiableCurve.locallyPathConnectedSpace {n : ℕ}
    {Γ : Set (EuclideanSpace ℝ (Fin n))} (hΓ : IsRectifiableCurve Γ) :
    LocallyPathConnectedSpace Γ := by
  obtain ⟨_, γ, hγ_lip, hγ_img⟩ :=
    (MeasureTheory.hausdorffMeasure_lt_top_iff_exists_lipschitzWith_surjOn_Icc
      hΓ.isCompact hΓ.isConnected).mp hΓ.hausdorffMeasure_lt_top
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hf_cont : Continuous (fun t : I ↦ (⟨γ t.1, hγ_img ▸ ⟨t.1, t.2, rfl⟩⟩ : Γ)) :=
    Continuous.subtype_mk (hγ_lip.continuous.comp continuous_subtype_val) _
  exact (hf_cont.isClosedMap.isQuotientMap hf_cont fun ⟨_, hy⟩ ↦
    let ⟨t, ht, hty⟩ := hγ_img ▸ hy; ⟨⟨t, ht⟩, Subtype.ext hty⟩).locallyPathConnectedSpace

theorem IsRectifiableTree.locallyPathConnectedSpace {n : ℕ}
    {Γ : Set (EuclideanSpace ℝ (Fin n))} (hΓ : IsRectifiableTree Γ) :
    LocallyPathConnectedSpace Γ := hΓ.isRectifiableCurve.locallyPathConnectedSpace

namespace IsRectifiableTree
section
variable {n : ℕ} {Γ F : Set (EuclideanSpace ℝ (Fin n))}
variable {a b p q u v w x y : EuclideanSpace ℝ (Fin n)}

private lemma preimage_connectedComponentIn_sdiff_singleton_eq (_hΓ : IsRectifiableTree Γ)
    (x w : EuclideanSpace ℝ (Fin n)) (hw : w ∈ Γ \ {x}) :
    (Subtype.val : Γ → _) ⁻¹' connectedComponentIn (Γ \ {x}) w =
      connectedComponentIn (((Subtype.val : Γ → _) ⁻¹' {x})ᶜ) ⟨w, hw.1⟩ := by
  refine Subset.antisymm (fun p hp ↦ ?_) fun p hp ↦ (isPreconnected_connectedComponentIn.image
    Subtype.val continuous_subtype_val.continuousOn).subset_connectedComponentIn
    ⟨⟨w, hw.1⟩, mem_connectedComponentIn hw.2, rfl⟩
    (by rintro _ ⟨q, hq, rfl⟩; exact ⟨q.2, connectedComponentIn_subset _ (⟨w, hw.1⟩ : Γ) hq⟩)
    ⟨p, hp, rfl⟩
  have himg : IsPreconnected ((Subtype.val : Γ → _) ''
      ((Subtype.val : Γ → _) ⁻¹' connectedComponentIn (Γ \ {x}) w)) := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr
      ((connectedComponentIn_subset _ _).trans sdiff_subset)]
    exact isPreconnected_connectedComponentIn
  exact (Topology.IsInducing.subtypeVal.isPreconnected_image.mp himg).subset_connectedComponentIn
    (mem_connectedComponentIn hw) (fun _ hq ↦ (connectedComponentIn_subset _ _ hq).2) hp

private lemma exists_open_inter_eq_connectedComponentIn (hΓ : IsRectifiableTree Γ)
    (x w : EuclideanSpace ℝ (Fin n)) : ∃ W, IsOpen W ∧ ∀ z ∈ Γ, z ∈ W ↔
      z ∈ connectedComponentIn (Γ \ {x}) w := by
  have := hΓ.locallyConnectedSpace
  have hopen : IsOpen ((Subtype.val : Γ → _) ⁻¹' connectedComponentIn (Γ \ {x}) w) := by
    by_cases hw : w ∈ Γ \ {x}
    · rw [hΓ.preimage_connectedComponentIn_sdiff_singleton_eq x w hw]
      exact ((isClosed_singleton (x := x)).preimage
        continuous_subtype_val).isOpen_compl.connectedComponentIn
    · simp [connectedComponentIn_eq_empty hw]
  obtain ⟨W, hWo, hWC⟩ := isOpen_induced_iff.mp hopen
  exact ⟨W, hWo, fun z hzΓ ↦ by
    change (⟨z, hzΓ⟩ : Γ) ∈ Subtype.val ⁻¹' W ↔ (⟨z, hzΓ⟩ : Γ) ∈ Subtype.val ⁻¹' _; rw [hWC]⟩

/-- Closure of a single component `connectedComponentIn (Γ \ {x}) w` is `insert x C`. -/
theorem closure_connectedComponentIn_sdiff_singleton (hΓ : IsRectifiableTree Γ)
    (hx : x ∈ Γ) (hw : w ∈ Γ \ {x}) :
    closure (connectedComponentIn (Γ \ {x}) w) = insert x (connectedComponentIn (Γ \ {x}) w) := by
  let C := connectedComponentIn (Γ \ {x}) w
  have hsub_cl : closure C ⊆ insert x C := fun y hy ↦ by
    have hyΓ : y ∈ Γ :=
      closure_minimal ((connectedComponentIn_subset _ _).trans sdiff_subset) hΓ.isClosed hy
    refine (eq_or_ne y x).imp id fun hyx ↦ ?_
    obtain ⟨V, _, hVD⟩ := hΓ.exists_open_inter_eq_connectedComponentIn x y
    obtain ⟨z, hzV, hzC⟩ := _root_.mem_closure_iff.mp hy V ‹_›
      ((hVD y hyΓ).mpr (mem_connectedComponentIn ⟨hyΓ, hyx⟩))
    have hzD := (hVD z ((connectedComponentIn_subset _ _).trans sdiff_subset hzC)).mp hzV
    exact (by dsimp only [C]; rw [connectedComponentIn_eq hzD, ← connectedComponentIn_eq hzC] :
      connectedComponentIn (Γ \ {x}) y = C) ▸ mem_connectedComponentIn ⟨hyΓ, hyx⟩
  refine Subset.antisymm hsub_cl (insert_subset ?_ subset_closure); by_contra hx_not
  have hC_cl : IsClosed C := closure_subset_iff_isClosed.mp fun y hy ↦
    (hsub_cl hy).resolve_left fun hyx ↦ hx_not (by subst hyx; exact hy)
  obtain ⟨W, hWo, hGC⟩ := hΓ.exists_open_inter_eq_connectedComponentIn x w
  obtain ⟨z, hzΓ, hzW, hzCc⟩ := hΓ.isPreconnected W Cᶜ hWo hC_cl.isOpen_compl
    (fun z hz ↦ by_cases (fun h : z ∈ C ↦ Or.inl ((hGC z hz).mpr h)) Or.inr)
    ⟨w, hw.1, (hGC w hw.1).mpr (mem_connectedComponentIn hw)⟩
    ⟨x, hx, fun hxC ↦ (connectedComponentIn_subset _ _ hxC).2 rfl⟩
  exact hzCc ((hGC z hzΓ).mp hzW)

/-- `insert x (connectedComponentIn (Γ \ {x}) w)` is a subtree of `Γ`. -/
theorem isSubtree_insert_connectedComponentIn_sdiff_singleton (hΓ : IsRectifiableTree Γ)
    (hx : x ∈ Γ) (hw : w ∈ Γ \ {x}) :
    IsSubtree Γ (insert x (connectedComponentIn (Γ \ {x}) w)) := by
  let C := connectedComponentIn (Γ \ {x}) w
  have hcl := hΓ.closure_connectedComponentIn_sdiff_singleton hx hw
  have hsub : insert x C ⊆ Γ :=
    insert_subset hx ((connectedComponentIn_subset _ _).trans sdiff_subset)
  exact ⟨hsub, isRectifiableCurve_iff.mpr ⟨⟨x, mem_insert x C⟩,
    hcl ▸ hΓ.isCompact.of_isClosed_subset isClosed_closure (hcl.trans_subset hsub),
    hcl ▸ (isConnected_connectedComponentIn_iff.mpr hw).closure,
    (measure_mono hsub).trans_lt hΓ.hausdorffMeasure_lt_top⟩,
    ⟨w, mem_insert_of_mem x (mem_connectedComponentIn hw), x, mem_insert x C, hw.2⟩⟩

/-- Removing `connectedComponentIn (Γ \ {x}) w` from `Γ` leaves a rectifiable curve. -/
theorem isRectifiableCurve_sdiff_connectedComponentIn (hΓ : IsRectifiableTree Γ)
    (hx : x ∈ Γ) (hw : w ∈ Γ \ {x}) :
    IsRectifiableCurve (Γ \ connectedComponentIn (Γ \ {x}) w) := by
  classical
  let C := connectedComponentIn (Γ \ {x}) w
  have hx_mem : x ∈ Γ \ C := ⟨hx, fun hxC ↦ (connectedComponentIn_subset _ _ hxC).2 rfl⟩
  obtain ⟨W, hWo, hGC⟩ := hΓ.exists_open_inter_eq_connectedComponentIn x w
  have hsdiff_eq : Γ \ C = Γ ∩ Wᶜ := Set.ext fun z ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, mt (hGC z h1).mp h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, mt (hGC z h1).mpr h2⟩⟩
  have hclC := hΓ.closure_connectedComponentIn_sdiff_singleton hx hw
  have hsep : ∀ {U V : Set (EuclideanSpace ℝ (Fin n))}, IsOpen U → IsOpen V →
      Γ \ C ⊆ U ∪ V → ((Γ \ C) ∩ U).Nonempty → ((Γ \ C) ∩ V).Nonempty → x ∈ U →
      ((Γ \ C) ∩ (U ∩ V)).Nonempty := fun {U V} hUo hVo hcov _ ⟨q, hqGC, hqV⟩ hxU ↦ by
    by_contra hdisj; have hqx : q ≠ x := fun hqx ↦ hdisj ⟨x, hx_mem, hxU, hqx ▸ hqV⟩
    have hcov' : Γ ⊆ (U ∪ W) ∪ (V \ closure C) := fun p hp ↦
      if hpC : p ∈ C then Or.inl (Or.inr ((hGC p hp).mpr hpC)) else
        (hcov ⟨hp, hpC⟩).elim (fun hpU ↦ Or.inl (Or.inl hpU)) fun hpV ↦
          if hpx : p = x then Or.inl (Or.inl (hpx ▸ hxU))
          else Or.inr ⟨hpV, by rw [hclC, mem_insert_iff, not_or]; exact ⟨hpx, hpC⟩⟩
    obtain ⟨z, hzΓ, hzU', hzV'⟩ := hΓ.isPreconnected (U ∪ W) (V \ closure C)
      (hUo.union hWo) (hVo.sdiff isClosed_closure) hcov' ⟨x, hx, Or.inl hxU⟩
      ⟨q, hqGC.1, hqV, by rw [hclC, mem_insert_iff, not_or]; exact ⟨hqx, hqGC.2⟩⟩
    exact hdisj ⟨z, ⟨hzΓ, fun h ↦ hzV'.2 (subset_closure h)⟩,
      hzU'.resolve_right (mt (hGC z hzΓ).mp fun h ↦ hzV'.2 (subset_closure h)), hzV'.1⟩
  refine isRectifiableCurve_iff.mpr ⟨⟨x, hx_mem⟩,
    hsdiff_eq ▸ hΓ.isCompact.inter_right hWo.isClosed_compl,
    ⟨⟨x, hx_mem⟩, fun U V hUo hVo hcov hU hV ↦ (hcov hx_mem).elim (hsep hUo hVo hcov hU hV)
      fun hxV ↦ let ⟨z, hz, hzV, hzU⟩ := hsep hVo hUo (union_comm U V ▸ hcov) hV hU hxV
        ⟨z, hz, hzU, hzV⟩⟩, (measure_mono sdiff_subset).trans_lt hΓ.hausdorffMeasure_lt_top⟩

/-- Two distinct cut components at `x` give a loose branch with sub-root `x`. -/
theorem isLooseBranch_insert_connectedComponentIn_sdiff_singleton (hΓ : IsRectifiableTree Γ)
    (hx : x ∈ Γ) (hw : w ∈ Γ \ {x}) (hu : u ∈ Γ \ {x})
    (hne : connectedComponentIn (Γ \ {x}) u ≠ connectedComponentIn (Γ \ {x}) w) :
    IsLooseBranch Γ (insert x (connectedComponentIn (Γ \ {x}) w)) ∧
      subRoot Γ (insert x (connectedComponentIn (Γ \ {x}) w)) = x := by
  let C := connectedComponentIn (Γ \ {x}) w; let T := insert x C
  have hD_sub : connectedComponentIn (Γ \ {x}) u ⊆ Γ \ T := fun p hp ↦
    ⟨(connectedComponentIn_subset _ _ hp).1, fun hpT ↦ hpT.elim
      (fun hpx ↦ (connectedComponentIn_subset _ _ hp).2 hpx)
      fun hpC ↦ hne ((connectedComponentIn_eq hp).trans (connectedComponentIn_eq hpC).symm)⟩
  have hsdiff_eq : (Γ \ T) ∪ {x} = Γ \ C := Set.ext fun p ↦ by
    simp only [T, mem_union, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun hp ↦ hp.elim (fun h ↦ ⟨h.1, h.2.2⟩)
      (fun hpx ↦ ⟨hpx ▸ hx, fun hpC ↦ (connectedComponentIn_subset _ _ hpC).2 hpx⟩),
      fun ⟨hpΓ, hpC⟩ ↦ if hpx : p = x then Or.inr hpx else Or.inl ⟨hpΓ, hpx, hpC⟩⟩
  have hsr : IsSubRoot Γ T x := isSubRoot_iff_mem_closure.mpr ⟨mem_insert x C,
    closure_mono hD_sub (hΓ.closure_connectedComponentIn_sdiff_singleton hx hu ▸ mem_insert x _)⟩
  have hlb : IsLooseBranch Γ T := (isLooseBranch_iff_exists_isSubRoot hΓ).mpr
    ⟨hΓ.isSubtree_insert_connectedComponentIn_sdiff_singleton hx hw, x, hsr,
      hsdiff_eq ▸ (hΓ.isRectifiableCurve_sdiff_connectedComponentIn hx hw).isConnected⟩
  exact ⟨hlb, (hlb.eq_subRoot_of_isSubRoot hsr).symm⟩

/-- Cut-point characterization of `directedOpenArc Γ a b`. -/
theorem mem_directedOpenArc_iff_connectedComponentIn_ne (hΓ : IsRectifiableTree Γ)
    (ha : a ∈ Γ) (hb : b ∈ Γ) (hab : a ≠ b) (_hp : p ∈ Γ) (hpa : p ≠ a) (hpb : p ≠ b) :
    p ∈ directedOpenArc Γ a b ↔
      connectedComponentIn (Γ \ {p}) a ≠ connectedComponentIn (Γ \ {p}) b := by
  refine ⟨fun hp_arc heq ↦ ?_, fun hne ↦ mem_directedOpenArc_iff.mpr ⟨by_contra fun hp_not ↦ hne
    (connectedComponentIn_eq ((hΓ.isConnected_treeArc ha hb).isPreconnected
      |>.subset_connectedComponentIn (hΓ.left_mem_treeArc ha hb)
        (show treeArc Γ a b ⊆ Γ \ {p} from fun q hq ↦
          ⟨hΓ.treeArc_subset ha hb hq, fun hqp ↦ hp_not (hqp ▸ hq)⟩)
      (hΓ.right_mem_treeArc ha hb))), hpa, hpb⟩⟩
  have := hΓ.locallyPathConnectedSpace
  have hjoin := (((isClosed_singleton (x := p)).preimage
    continuous_subtype_val).isOpen_compl).joinedIn_of_mem_connectedComponentIn (show
      (⟨b, hb⟩ : Γ) ∈ connectedComponentIn (((Subtype.val : Γ → _) ⁻¹' {p})ᶜ) ⟨a, ha⟩ from by
      rw [← hΓ.preimage_connectedComponentIn_sdiff_singleton_eq p a ⟨ha, hpa.symm⟩]
      exact heq ▸ mem_connectedComponentIn ⟨hb, hpb.symm⟩)
  let γ₀ : Path a b := hjoin.somePath.map continuous_subtype_val
  have hγ₀_sub : range γ₀ ⊆ Γ \ {p} := by rintro _ ⟨t, rfl⟩; exact ⟨(hjoin.somePath t).2,
    connectedComponentIn_subset (((Subtype.val : Γ → _) ⁻¹' {p})ᶜ) ⟨a, ha⟩ (hjoin.somePath_mem t)⟩
  obtain ⟨β, hβ_inj, hβ_sub⟩ := Path.exists_injective_of_ne hab γ₀
  exact (hγ₀_sub (hβ_sub ((hΓ.range_eq_treeArc hβ_inj
    ((hβ_sub.trans hγ₀_sub).trans sdiff_subset)).symm ▸ hp_arc.1))).2 rfl

/-- Splitting `treeArc Γ a b` at any point `p ∈ treeArc Γ a b`. -/
theorem treeArc_eq_union_of_mem (hΓ : IsRectifiableTree Γ)
    (ha : a ∈ Γ) (hb : b ∈ Γ) (hp : p ∈ treeArc Γ a b) :
    treeArc Γ a b = treeArc Γ a p ∪ treeArc Γ p b ∧ treeArc Γ a p ∩ treeArc Γ p b = {p} := by
  rcases eq_or_ne a b with rfl | hab
  · rw [treeArc_self ha] at hp; rcases mem_singleton_iff.mp hp with rfl; simp [treeArc_self ha]
  rcases eq_or_ne p a with rfl | hpa
  · rw [treeArc_self ha]; exact ⟨(union_eq_self_of_subset_left (singleton_subset_iff.mpr
      (hΓ.left_mem_treeArc ha hb))).symm, inter_eq_left.mpr (singleton_subset_iff.mpr
      (hΓ.left_mem_treeArc ha hb))⟩
  rcases eq_or_ne p b with rfl | hpb
  · rw [treeArc_self hb]; exact ⟨(union_eq_self_of_subset_right (singleton_subset_iff.mpr
      (hΓ.right_mem_treeArc ha hb))).symm, inter_eq_right.mpr (singleton_subset_iff.mpr
      (hΓ.right_mem_treeArc ha hb))⟩
  obtain ⟨α, hα_inj, hαΓ, heq_ab⟩ := hΓ.exists_injective_path_treeArc ha hb hab
  obtain ⟨τ, hτ_eq⟩ : p ∈ range α := heq_ab ▸ hp
  have hτ0 : (0 : I) < τ := lt_of_le_of_ne τ.2.1 fun h0 ↦ hpa (hτ_eq ▸ h0 ▸ α.source)
  have hτ1 : τ < (1 : I) := lt_of_le_of_ne τ.2.2 fun h1 ↦ hpb (hτ_eq ▸ h1.symm ▸ α.target)
  let α₁ : Path a p := (α.subpath 0 τ).cast α.source.symm hτ_eq.symm
  let α₂ : Path p b := (α.subpath τ 1).cast hτ_eq.symm α.target.symm
  have hd : (0 : ℝ) < 1 - τ.1 := sub_pos.mpr (Subtype.coe_lt_coe.mp hτ1)
  have hτ0_r : (τ : ℝ) ≠ 0 := (show (0 : ℝ) < τ from Subtype.coe_lt_coe.mp hτ0).ne'
  have hα₁_r : range α₁ = α '' Iic τ := Subset.antisymm (by rintro _ ⟨u, rfl⟩; exact ⟨_, by
      change (Icc.convexComb (0 : I) τ u : ℝ) ≤ τ.1
      rw [Icc.coe_convexComb, Icc.coe_zero]; nlinarith [τ.2.1, u.2.1, u.2.2], rfl⟩)
    fun _ ⟨t, ht, hq⟩ ↦ ⟨⟨(t : ℝ) / τ, div_nonneg t.2.1 τ.2.1, div_le_one_of_le₀ ht τ.2.1⟩,
      hq ▸ congrArg α (Subtype.ext (by
        rw [Icc.coe_convexComb, Icc.coe_zero, mul_zero, zero_add]; exact div_mul_cancel₀ _ hτ0_r))⟩
  have hα₂_r : range α₂ = α '' Ici τ := Subset.antisymm (by rintro _ ⟨u, rfl⟩; exact ⟨_, by
      change τ.1 ≤ (Icc.convexComb τ (1 : I) u : ℝ)
      rw [Icc.coe_convexComb, Icc.coe_one, mul_one]; linarith [mul_nonneg u.2.1 hd.le], rfl⟩)
    fun _ ⟨t, ht, hq⟩ ↦ ⟨⟨(t.1 - τ.1) / (1 - τ.1), div_nonneg (sub_nonneg.mpr ht) hd.le,
      div_le_one_of_le₀ (sub_le_sub_right t.2.2 _) hd.le⟩, hq ▸ congrArg α (Subtype.ext (by
        simp only [Icc.coe_convexComb, Icc.coe_one, mul_one]; field_simp [hd.ne']; ring))⟩
  have heq_ap := (hΓ.range_eq_treeArc ((Path.injective_cast_iff _ _ _).mpr
    ((Path.injective_subpath_iff hα_inj 0 τ).mpr hτ0.ne))
    (hα₁_r ▸ (image_subset_range α _).trans hαΓ)).symm
  have heq_pb := (hΓ.range_eq_treeArc ((Path.injective_cast_iff _ _ _).mpr
    ((Path.injective_subpath_iff hα_inj τ 1).mpr hτ1.ne))
    (hα₂_r ▸ (image_subset_range α _).trans hαΓ)).symm
  rw [heq_ab, heq_ap, heq_pb, hα₁_r, hα₂_r, ← image_union, Iic_union_Ici, image_univ]
  exact ⟨rfl, Subset.antisymm (fun _ ⟨⟨s₁, hs₁, h1⟩, ⟨_, hs₂, hs⟩⟩ ↦ by
    rw [← h1, show s₁ = τ from le_antisymm hs₁ (hα_inj (hs.trans h1.symm) ▸ hs₂), hτ_eq]; rfl)
    (singleton_subset_iff.mpr ⟨⟨τ, le_rfl, hτ_eq⟩, ⟨τ, le_rfl, hτ_eq⟩⟩)⟩

/-- Concatenation of `treeArc`s meeting only at `p`. -/
theorem treeArc_eq_union_of_inter_eq_singleton (hΓ : IsRectifiableTree Γ)
    (ha : a ∈ Γ) (hp : p ∈ Γ) (hb : b ∈ Γ) (hinter : treeArc Γ a p ∩ treeArc Γ p b = {p}) :
    treeArc Γ a b = treeArc Γ a p ∪ treeArc Γ p b ∧ p ∈ treeArc Γ a b := by
  rcases eq_or_ne a p with rfl | hap; · simp [treeArc_self ha, hΓ.left_mem_treeArc ha hb]
  rcases eq_or_ne p b with rfl | hpb; · simp [treeArc_self hp, hΓ.right_mem_treeArc ha hp]
  obtain ⟨α₁, hα₁_inj, hα₁Γ, heq₁⟩ := hΓ.exists_injective_path_treeArc ha hp hap
  obtain ⟨α₂, hα₂_inj, hα₂Γ, heq₂⟩ := hΓ.exists_injective_path_treeArc hp hb hpb
  let β : Path a b := α₁.trans α₂
  have hβ_inj : Injective β := fun s t hst ↦ by
    dsimp [β] at hst; rw [Path.trans_apply, Path.trans_apply] at hst
    have hc : ∀ {u v : I} (hu : (u : ℝ) ≤ 1 / 2) (hv : ¬ (v : ℝ) ≤ 1 / 2),
        α₁ ⟨2 * u.1, mul_nonneg zero_le_two u.2.1, by linarith⟩ =
        α₂ ⟨2 * v.1 - 1, by linarith [not_le.mp hv], by linarith [v.2.2]⟩ → False :=
      fun {u v} _ _ h ↦ by
        have hmem : α₁ ⟨2 * u.1, _⟩ ∈ treeArc Γ a p ∩ treeArc Γ p b :=
          ⟨heq₁ ▸ mem_range_self _, heq₂ ▸ h ▸ (mem_range_self _ : α₂ _ ∈ range α₂)⟩
        rw [hinter, mem_singleton_iff] at hmem
        have h0 := congrArg Subtype.val (hα₂_inj ((h.symm.trans hmem).trans α₂.source.symm))
        dsimp at h0; linarith [not_le.mp ‹_›]
    split_ifs at hst with hs ht ht <;> [skip; exact (hc hs ht hst).elim;
      exact (hc ht hs hst.symm).elim; skip]
    · exact Subtype.ext (by have h := congrArg Subtype.val (hα₁_inj hst); dsimp at h; linarith)
    · exact Subtype.ext (by have h := congrArg Subtype.val (hα₂_inj hst); dsimp at h; linarith)
  have hβ_range : range β = treeArc Γ a p ∪ treeArc Γ p b := by rw [Path.trans_range, heq₁, heq₂]
  rw [(hΓ.range_eq_treeArc hβ_inj (hβ_range ▸ union_subset (heq₁ ▸ hα₁Γ) (heq₂ ▸ hα₂Γ))).symm,
    hβ_range]; exact ⟨rfl, Or.inl (hΓ.right_mem_treeArc ha hp)⟩

/-- Gate projection onto any sub-continuum `F ⊆ Γ`: `∃ p ∈ F, treeArc Γ q p ∩ F = {p}`. -/
theorem exists_gate_on_isRectifiableCurve (hΓ : IsRectifiableTree Γ)
    (hF_sub : F ⊆ Γ) (hF : IsRectifiableCurve F) (hq : q ∈ Γ) :
    ∃ p ∈ F, treeArc Γ q p ∩ F = {p} := by
  by_cases hqF : q ∈ F; · exact ⟨q, hqF, by rw [treeArc_self hq, singleton_inter_of_mem hqF]⟩
  obtain ⟨q₀, hq₀F⟩ := hF.nonempty
  obtain ⟨γ, hγ_inj, hγΓ, _⟩ :=
    hΓ.exists_injective_path_treeArc hq (hF_sub hq₀F) (fun h ↦ hqF (h ▸ hq₀F))
  have hne : (range γ ∩ F).Nonempty := ⟨q₀, γ.target_mem_range, hq₀F⟩
  let τ := γ.firstHit hF.isClosed hne; let p := γ τ
  let α : Path q p := (γ.subpath 0 τ).cast γ.source.symm rfl
  have heq_qp : treeArc Γ q p = range α := (hΓ.range_eq_treeArc ((Path.injective_cast_iff _ _ _).mpr
    ((Path.injective_subpath_iff hγ_inj 0 τ).mpr ((γ.firstHit_pos_iff hF.isClosed hne).mpr hqF).ne))
    (by rintro _ ⟨s, rfl⟩; exact hγΓ (mem_range_self _))).symm
  refine ⟨p, γ.firstHit_mem hF.isClosed hne, Subset.antisymm (fun _ ⟨h1, hsF⟩ ↦ by
    rw [heq_qp] at h1; rcases h1 with ⟨s, rfl⟩; change (γ.subpath 0 τ) s ∈ F at hsF
    simp only [α, (γ.subpath_zero_firstHit_mem_iff hF.isClosed hne hqF s).mp hsF, Path.target]
    exact mem_singleton p) (singleton_subset_iff.mpr ⟨hΓ.right_mem_treeArc hq
      (hF_sub (γ.firstHit_mem hF.isClosed hne)), γ.firstHit_mem hF.isClosed hne⟩)⟩

private lemma connectedComponentIn_treeArc_sdiff_of_gate (hΓ : IsRectifiableTree Γ)
    (hu : u ∈ Γ) (hv : v ∈ Γ) (huv : u ≠ v) (hq : q ∈ Γ)
    (hq_arc : q ∉ treeArc Γ u v) (hgate : treeArc Γ q u ∩ treeArc Γ u v = {u}) :
    q ∈ connectedComponentIn (Γ \ {v}) u ∧ q ∉ connectedComponentIn (Γ \ {u}) v :=
  have hqu : q ≠ u := fun h ↦ hq_arc (by subst h; exact hΓ.left_mem_treeArc hu hv)
  have hqv : q ≠ v := fun h ↦ hq_arc (by subst h; exact hΓ.right_mem_treeArc hu hv)
  ⟨(hΓ.isConnected_treeArc hq hu).isPreconnected.subset_connectedComponentIn
    (hΓ.right_mem_treeArc hq hu) (show treeArc Γ q u ⊆ Γ \ {v} from fun z hz ↦
      ⟨hΓ.treeArc_subset hq hu hz, fun hzv ↦ huv (mem_singleton_iff.mp
        (hgate ▸ ⟨(mem_singleton_iff.mp hzv) ▸ hz, hΓ.right_mem_treeArc hu hv⟩)).symm⟩)
    (hΓ.left_mem_treeArc hq hu), fun hqCu ↦
    (hΓ.mem_directedOpenArc_iff_connectedComponentIn_ne hq hv hqv hu hqu.symm huv).mp
      (mem_directedOpenArc_iff.mpr ⟨(hΓ.treeArc_eq_union_of_inter_eq_singleton
        hq hu hv hgate).2, hqu.symm, huv⟩) (connectedComponentIn_eq hqCu).symm⟩

/-- Removing an unbranched open arc `η = directedOpenArc Γ x y` splits `Γ \ η` into two disjoint
rectifiable curves `Γ₀` and `Γ₁`. -/
theorem split_sdiff_directedOpenArc (hΓ : IsRectifiableTree Γ) (hx : x ∈ Γ) (hy : y ∈ Γ)
    (hxy : x ≠ y)
    (hno : ∀ w ∈ directedOpenArc Γ x y, ¬ (3 ≤ ENat.card (ConnectedComponents ↥(Γ \ {w})))) :
    let Γ₀ := Γ \ connectedComponentIn (Γ \ {x}) y
    let Γ₁ := Γ \ connectedComponentIn (Γ \ {y}) x
    IsRectifiableCurve Γ₀ ∧ x ∈ Γ₀ ∧ IsRectifiableCurve Γ₁ ∧ y ∈ Γ₁ ∧ Disjoint Γ₀ Γ₁ ∧
      Γ₀ ∪ Γ₁ = Γ \ directedOpenArc Γ x y ∧
      connectedComponentIn (Γ \ {x}) y = directedOpenArc Γ x y ∪ Γ₁ ∧
      μH[1] Γ = μH[1] (Γ₀ ∪ Γ₁) + μH[1] (directedOpenArc Γ x y) := by
  let η := directedOpenArc Γ x y
  let C_y := connectedComponentIn (Γ \ {x}) y; let C_x := connectedComponentIn (Γ \ {y}) x
  obtain ⟨α, hα_inj, _, heq_xy⟩ := hΓ.exists_injective_path_treeArc hx hy hxy
  have h_η_sub : η ⊆ C_x ∩ C_y := fun w hw ↦ let ⟨hw_arc, hwx, hwy⟩ := mem_directedOpenArc_iff.mp hw
    ⟨(heq_xy ▸ Path.isConnected_range_sdiff_target hα_inj).isPreconnected
      |>.subset_connectedComponentIn ⟨hΓ.left_mem_treeArc hx hy, hxy⟩
        (sdiff_subset_sdiff_left (hΓ.treeArc_subset hx hy)) ⟨hw_arc, hwy⟩,
     (heq_xy ▸ Path.isConnected_range_sdiff_source hα_inj).isPreconnected
      |>.subset_connectedComponentIn ⟨hΓ.right_mem_treeArc hx hy, hxy.symm⟩
        (sdiff_subset_sdiff_left (hΓ.treeArc_subset hx hy)) ⟨hw_arc, hwx⟩⟩
  have h_part : ∀ q ∈ Γ, (q ∈ η) ∨ (q ∈ C_x ∧ q ∉ C_y) ∨ (q ∈ C_y ∧ q ∉ C_x) := fun q hq ↦ by
    by_cases hq_arc : q ∈ treeArc Γ x y
    · by_cases hqx : q = x
      · subst q; exact Or.inr (Or.inl ⟨mem_connectedComponentIn ⟨hx, hxy⟩,
          fun h ↦ (connectedComponentIn_subset (Γ \ {x}) y h).2 rfl⟩)
      by_cases hqy : q = y
      · subst q; exact Or.inr (Or.inr ⟨mem_connectedComponentIn ⟨hy, hxy.symm⟩,
          fun h ↦ (connectedComponentIn_subset (Γ \ {y}) x h).2 rfl⟩)
      exact Or.inl (mem_directedOpenArc_iff.mpr ⟨hq_arc, hqx, hqy⟩)
    · obtain ⟨p, hp_arc, hp_gate⟩ := hΓ.exists_gate_on_isRectifiableCurve
        (hΓ.treeArc_subset hx hy) (hΓ.isRectifiableCurve_treeArc hx hy) hq
      have hqp : q ≠ p := fun h ↦ hq_arc (h ▸ hp_arc); have hpΓ := hΓ.treeArc_subset hx hy hp_arc
      have hp_not_η : p ∉ η := fun hpη ↦ by
        rcases mem_directedOpenArc_iff.mp hpη with ⟨-, hpx, hpy⟩
        have hsp := (hΓ.treeArc_eq_union_of_mem hx hy hp_arc).1
        have hp_arm : ∀ {u}, u ∈ Γ → p ≠ u → treeArc Γ p u ⊆ treeArc Γ x y →
            p ∈ directedOpenArc Γ q u := fun {u} huΓ hpu hsub ↦ mem_directedOpenArc_iff.mpr
          ⟨(hΓ.treeArc_eq_union_of_inter_eq_singleton hq hpΓ huΓ (Subset.antisymm
            (fun _ ⟨h1, h2⟩ ↦ hp_gate ▸ ⟨h1, hsub h2⟩) (singleton_subset_iff.mpr
              ⟨hΓ.right_mem_treeArc hq hpΓ, hΓ.left_mem_treeArc hpΓ huΓ⟩))).2, hqp.symm, hpu⟩
        have hqx : q ≠ x := fun h ↦ hq_arc (by subst h; exact hΓ.left_mem_treeArc hx hy)
        have hqy : q ≠ y := fun h ↦ hq_arc (by subst h; exact hΓ.right_mem_treeArc hx hy)
        exact hno p hpη (three_le_enatCard_connectedComponents_iff.mpr
          ⟨x, ⟨hx, hpx.symm⟩, y, ⟨hy, hpy.symm⟩, q, ⟨hq, hqp⟩,
            (hΓ.mem_directedOpenArc_iff_connectedComponentIn_ne hx hy hxy hpΓ hpx hpy).mp hpη,
            fun h1 ↦ (hΓ.mem_directedOpenArc_iff_connectedComponentIn_ne hq hx hqx hpΓ hqp.symm
              hpx).mp (hp_arm hx hpx
              (hΓ.treeArc_comm x p ▸ hsp ▸ subset_union_left)) h1.symm,
            fun h2 ↦ (hΓ.mem_directedOpenArc_iff_connectedComponentIn_ne hq hy hqy hpΓ hqp.symm
              hpy).mp (hp_arm hy hpy (hsp ▸ subset_union_right)) h2.symm⟩)
      exact (eq_or_ne p x).elim (fun hpx ↦ Or.inr (Or.inl
        (connectedComponentIn_treeArc_sdiff_of_gate hΓ hx hy hxy hq hq_arc (hpx ▸ hp_gate))))
        fun hpx ↦
          have hpy : p = y := by_contra fun h ↦
            hp_not_η (mem_directedOpenArc_iff.mpr ⟨hp_arc, hpx, h⟩)
        Or.inr (Or.inr (connectedComponentIn_treeArc_sdiff_of_gate hΓ hy hx hxy.symm hq
          (hΓ.treeArc_comm x y ▸ hq_arc) (by rw [hpy] at hp_gate; rwa [hΓ.treeArc_comm y x])))
  let Γ₀ := Γ \ C_y; let Γ₁ := Γ \ C_x
  have hdisj : Disjoint Γ₀ Γ₁ := Set.disjoint_left.mpr fun q hq0 hq1 ↦ (h_part q hq0.1).elim
    (fun h ↦ hq0.2 (h_η_sub h).2) (·.elim (fun h' ↦ hq1.2 h'.1) (fun h' ↦ hq0.2 h'.1))
  have hunion : Γ₀ ∪ Γ₁ = Γ \ η := Set.ext fun q ↦
    ⟨(·.elim (fun h0 ↦ ⟨h0.1, fun hη ↦ h0.2 (h_η_sub hη).2⟩)
        (fun h1 ↦ ⟨h1.1, fun hη ↦ h1.2 (h_η_sub hη).1⟩)),
      fun ⟨hqΓ, hqn⟩ ↦ (h_part q hqΓ).elim (fun h ↦ (hqn h).elim)
        (·.elim (fun h' ↦ Or.inl ⟨hqΓ, h'.2⟩) (fun h' ↦ Or.inr ⟨hqΓ, h'.2⟩))⟩
  have hCy_eq : C_y = η ∪ Γ₁ := Set.ext fun q ↦
    ⟨fun hq ↦ (h_part q ((connectedComponentIn_subset _ _).trans sdiff_subset hq)).elim Or.inl
      (·.elim (fun h' ↦ (h'.2 hq).elim)
        fun h' ↦ Or.inr ⟨((connectedComponentIn_subset _ _).trans sdiff_subset hq), h'.2⟩),
     (·.elim (fun h' ↦ (h_η_sub h').2) fun ⟨hqΓ, hCx⟩ ↦ (h_part q hqΓ).elim
       (fun h' ↦ (h_η_sub h').2) (·.elim (fun h1 ↦ (hCx h1.1).elim) (·.1)))⟩
  have hmeas := measure_union_add_inter (Γ \ η)
    ((hΓ.isCompact_treeArc hx hy).isClosed.measurableSet.diff
      (Set.toFinite ({x, y} : Set _)).isClosed.measurableSet) (μ := μH[1])
  change μH[1] ((Γ \ η) ∪ η) + μH[1] ((Γ \ η) ∩ η) = μH[1] (Γ \ η) + μH[1] η at hmeas
  rw [sdiff_union_of_subset (show η ⊆ Γ from sdiff_subset.trans (hΓ.treeArc_subset hx hy)),
    sdiff_inter_self, measure_empty, add_zero, ← hunion] at hmeas
  exact ⟨hΓ.isRectifiableCurve_sdiff_connectedComponentIn hx ⟨hy, hxy.symm⟩,
    ⟨hx, fun h ↦ (connectedComponentIn_subset _ _ h).2 rfl⟩,
    hΓ.isRectifiableCurve_sdiff_connectedComponentIn hy ⟨hx, hxy⟩,
    ⟨hy, fun h ↦ (connectedComponentIn_subset _ _ h).2 rfl⟩, hdisj, hunion, hCy_eq, hmeas⟩

end
end IsRectifiableTree

/-! ### Unified geometric pruning engine outside `Metric.cthickening (2 * r) E` -/

section Engine
private abbrev Pt (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev CSet (n : ℕ) := Set (EuclideanSpace ℝ (Fin n))
variable {n : ℕ} {E Γ : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ}

private structure MinCtx {n : ℕ} (E Γ : CSet n) (r : ℝ) : Prop where
  e_ne : E.Nonempty
  r_pos : 0 < r
  tree : IsRectifiableTree Γ
  cov : (Γ ∩ Metric.cthickening (2 * r) E).Nonempty
  minimality : ∀ Γ', IsRectifiableCurve Γ' → Γ ∩ Metric.cthickening (2 * r) E ⊆ Γ' →
    μH[1] Γ ≤ μH[1] Γ'

private lemma minCtx_mk (hE_ne : E.Nonempty) (hr : 0 < r) (hT : IsRectifiableTree Γ)
    (hcov : E ⊆ Metric.cthickening r Γ) (hmin : ∀ Γ', IsRectifiableCurve Γ' →
      Γ ∩ Metric.cthickening (2 * r) E ⊆ Γ' → μH[1] Γ ≤ μH[1] Γ') : MinCtx E Γ r where
  e_ne := hE_ne
  r_pos := hr
  tree := hT
  minimality := hmin
  cov := let ⟨y₀, hy₀⟩ := hE_ne; let ⟨p, hpΓ, hyp⟩ := (cthickening_eq_setOf_exists_dist_le
    hT.isRectifiableCurve.isCompact hr.le ▸ hcov) hy₀
    ⟨p, hpΓ, mem_cthickening_of_dist_le p y₀ (2 * r) E hy₀
      ((dist_comm p y₀ ▸ hyp).trans (by linarith))⟩

private lemma minCtx_mono {F : CSet n} (hE_ne : E.Nonempty) (hr : 0 < r)
    (hT : IsRectifiableTree Γ) (hEF : E ⊆ F) (hF2 : F ⊆ Metric.cthickening r E)
    (hΓ : IsMaxDistMinimizer F r Γ) : MinCtx E Γ r :=
  minCtx_mk hE_ne hr hT (hEF.trans hΓ.subset_cthickening) fun Γ' hΓ' hcov ↦
    (isMaxDistMinimizer_iff_forall_le.mp hΓ).2.2 Γ' hΓ' fun y hyF ↦ by
      obtain ⟨p, hpΓ, hyp⟩ := (cthickening_eq_setOf_exists_dist_le hΓ.isRectifiableCurve.isCompact
        hr.le ▸ hΓ.subset_cthickening) hyF
      have hpE : p ∈ Metric.cthickening (2 * r) E :=
        (TauCeti.mem_cthickening_iff_infDist_le hE_ne (by positivity)).mpr <| by
          have := (TauCeti.mem_cthickening_iff_infDist_le hE_ne hr.le).mp (hF2 hyF)
          linarith [infDist_le_infDist_add_dist (x := p) (y := y) (s := E), dist_comm y p]
      exact mem_cthickening_of_dist_le y p r Γ' (hcov ⟨hpΓ, hpE⟩) hyp

private lemma minCtx_cthickening (hE_ne : E.Nonempty) (hE : IsCompact E) (hr : 0 < r)
    (hΓ : IsMaxDistMinimizer (Metric.cthickening r E) r Γ) : MinCtx E Γ r :=
  minCtx_mono hE_ne hr (isRectifiableTree_of_isMaxDistMinimizer_cthickening hE_ne hE hr hΓ)
    (self_subset_cthickening E) Subset.rfl hΓ

private lemma minCtx_unthickened (hE_ne : E.Nonempty) (hE : IsCompact E)
    (hno : ¬ ∃ Γ₀, IsRectifiableCurve Γ₀ ∧ E ⊆ Γ₀) (hr : 0 < r)
    (hΓ : IsMaxDistMinimizer E r Γ) : MinCtx E Γ r :=
  minCtx_mono hE_ne hr (isRectifiableTree_of_not_exists_isRectifiableCurve_subset hE hno hΓ).2
    Subset.rfl (self_subset_cthickening E) hΓ

private lemma MinCtx.no_nonCovering_looseBranch (c : MinCtx E Γ r) :
    ¬ ∃ T, IsLooseBranch Γ T ∧ IsNonCovering E r T := by
  rintro ⟨T, hT, hnc⟩; let Γ' := (Γ \ T) ∪ {subRoot Γ T}
  have hΓ'_c := hT.isRectifiableCurve_sdiff_union_subRoot c.tree.isRectifiableCurve
  have hreal : (μH[1] Γ').toReal + (μH[1] T).toReal = (μH[1] Γ).toReal := by
    rw [← hT.hausdorffMeasure_sdiff_union_subRoot_add c.tree.isRectifiableCurve,
      ENNReal.toReal_add hΓ'_c.hausdorffMeasure_ne_top hT.1.2.1.hausdorffMeasure_ne_top]
  linarith [hT.isSubtree.toReal_hausdorffMeasure_pos, ENNReal.toReal_mono
    hΓ'_c.hausdorffMeasure_ne_top (c.minimality Γ' hΓ'_c fun p ⟨hpΓ, hpE⟩ ↦
      Or.inl ⟨hpΓ, fun hpT ↦ Set.disjoint_left.mp hnc hpT hpE⟩)]

private lemma MinCtx.treeArc_eq_segment (c : MinCtx E Γ r) {x y : Pt n} (hx : x ∈ Γ) (hy : y ∈ Γ)
    (hxy : x ≠ y) (hdisj_E : Disjoint (directedOpenArc Γ x y) (Metric.cthickening (2 * r) E))
    (hno : ∀ w ∈ directedOpenArc Γ x y, ¬ (3 ≤ ENat.card (ConnectedComponents ↥(Γ \ {w})))) :
    treeArc Γ x y = segment ℝ x y := by
  obtain ⟨hΓ₀, hx₀, hΓ₁, hy₁, _, hunion, _, hmeas⟩ :=
    c.tree.split_sdiff_directedOpenArc hx hy hxy hno
  let Γ₀ := Γ \ connectedComponentIn (Γ \ {x}) y; let Γ₁ := Γ \ connectedComponentIn (Γ \ {y}) x
  let Γ' := (Γ₀ ∪ segment ℝ x y) ∪ Γ₁
  have hΓ'_c : IsRectifiableCurve Γ' := (hΓ₀.union (isRectifiableCurve_segment x y)
    ⟨x, hx₀, left_mem_segment ℝ x y⟩).union hΓ₁ ⟨y, Or.inr (right_mem_segment ℝ x y), hy₁⟩
  have h01_fin : μH[1] (Γ₀ ∪ Γ₁) ≠ ⊤ :=
    ne_top_of_le_ne_top c.tree.hausdorffMeasure_ne_top (hunion ▸ measure_mono sdiff_subset)
  have harc_le : (μH[1] (treeArc Γ x y)).toReal ≤ dist x y := by
    have hΓ'_le : μH[1] Γ' ≤ μH[1] (Γ₀ ∪ Γ₁) + edist x y :=
      (show Γ' = (Γ₀ ∪ Γ₁) ∪ segment ℝ x y by ext p; simp only [Γ', mem_union]; tauto) ▸
        (measure_union_le _ _).trans_eq (by rw [hausdorffMeasure_segment])
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h01_fin, (edist_lt_top x y).ne⟩)
      ((c.minimality Γ' hΓ'_c fun p ⟨hpΓ, hpE⟩ ↦ ((hunion.symm ▸ ⟨hpΓ, fun hpη ↦
        Set.disjoint_left.mp hdisj_E hpη hpE⟩ : p ∈ Γ₀ ∪ Γ₁)).elim (fun h ↦ Or.inl (Or.inl h))
          Or.inr).trans hΓ'_le)
    rw [hmeas, hausdorffMeasure_directedOpenArc, ENNReal.toReal_add h01_fin
      (c.tree.isRectifiableCurve_treeArc hx hy).hausdorffMeasure_ne_top,
      ENNReal.toReal_add h01_fin (edist_lt_top x y).ne, ← dist_edist] at h1; linarith
  have hsub_seg : treeArc Γ x y ⊆ segment ℝ x y := fun p hp ↦ by
    obtain ⟨hsplit, hinter⟩ := c.tree.treeArc_eq_union_of_mem hx hy hp
    have hpΓ := c.tree.treeArc_subset hx hy hp
    have := nullSingletonClass_hausdorff (Pt n) one_pos
    have hm := measure_union_add_inter (treeArc Γ x p)
      (c.tree.isCompact_treeArc hpΓ hy).isClosed.measurableSet (μ := μH[1])
    rw [← hsplit, hinter, measure_singleton, add_zero] at hm
    have hsum : (μH[1] (treeArc Γ x p)).toReal + (μH[1] (treeArc Γ p y)).toReal =
        (μH[1] (treeArc Γ x y)).toReal := by
      rw [hm, ENNReal.toReal_add (c.tree.isRectifiableCurve_treeArc hx hpΓ).hausdorffMeasure_ne_top
        (c.tree.isRectifiableCurve_treeArc hpΓ hy).hausdorffMeasure_ne_top]
    have hd1 := (c.tree.isRectifiableCurve_treeArc hx hpΓ).dist_le_toReal_hausdorffMeasure
      (c.tree.left_mem_treeArc hx hpΓ) (c.tree.right_mem_treeArc hx hpΓ)
    have hd2 := (c.tree.isRectifiableCurve_treeArc hpΓ hy).dist_le_toReal_hausdorffMeasure
      (c.tree.left_mem_treeArc hpΓ hy) (c.tree.right_mem_treeArc hpΓ hy)
    have hdist_eq : dist p x + dist y p = dist y x := by
      have := dist_triangle x p y; rw [dist_comm p x, dist_comm y p, dist_comm y x]; linarith
    rw [mem_segment_iff_sameRay, sameRay_iff_norm_add, show (p - x) + (y - p) = y - x by abel,
      ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, hdist_eq]
  refine Subset.antisymm hsub_seg fun q ⟨s₂, t₂', _, ht₂', hst₂', hq_eq⟩ ↦ ?_
  have hd_pos : 0 < dist y x := dist_pos.mpr hxy.symm
  have hcalc : ∀ {z : Pt n} {s t : ℝ}, 0 ≤ t → s + t = 1 → z = s • x + t • y →
      dist z x = t * dist y x := fun {z s t} ht hst hz ↦ by
    rw [dist_eq_norm, show z - x = t • (y - x) by rw [hz, show s = 1 - t by linarith]; module,
      norm_smul, Real.norm_of_nonneg ht, ← dist_eq_norm]
  have hfq := hcalc ht₂' hst₂' hq_eq.symm
  obtain ⟨p, hp_arc, hfpq⟩ := ((c.tree.isConnected_treeArc hx hy).isPreconnected.image (dist · x)
    (continuous_id.dist continuous_const).continuousOn).Icc_subset
    (mem_image_of_mem (dist · x) (c.tree.left_mem_treeArc hx hy))
    (mem_image_of_mem (dist · x) (c.tree.right_mem_treeArc hx hy))
    ⟨(dist_self x).symm ▸ hfq.symm ▸ mul_nonneg ht₂' hd_pos.le,
      hfq.symm ▸ mul_le_of_le_one_left hd_pos.le (by linarith)⟩
  obtain ⟨s₁, t₁', _, ht₁', hst₁', hp_eq⟩ := hsub_seg hp_arc
  have ht12 := mul_right_cancel₀ hd_pos.ne'
    ((hcalc ht₁' hst₁' hp_eq.symm).symm.trans (hfpq.trans hfq))
  exact (hp_eq.symm.trans (by rw [show s₁ = s₂ by linarith, ht12, hq_eq])) ▸ hp_arc

private lemma exists_disjoint_cut_components_of_finset_topBranch (hTree : IsRectifiableTree Γ) :
    ∀ (S : Finset (Pt n)), S.Nonempty →
      (∀ x ∈ S, x ∈ Γ ∧ 3 ≤ ENat.card (ConnectedComponents ↥(Γ \ {x}))) →
      ∃ L : Finset (Pt n × Pt n × Pt n), L.card = S.card ∧
        (∀ t ∈ L, t.1 ∈ S ∧ t.2.1 ∈ Γ \ {t.1} ∧ t.2.2 ∈ Γ \ {t.1} ∧
          connectedComponentIn (Γ \ {t.1}) t.2.2 ≠ connectedComponentIn (Γ \ {t.1}) t.2.1 ∧
          Disjoint (connectedComponentIn (Γ \ {t.1}) t.2.1) (S : Set _)) ∧
        (L : Set (Pt n × Pt n × Pt n)).PairwiseDisjoint
          (fun t ↦ connectedComponentIn (Γ \ {t.1}) t.2.1) := by
  classical
  intro S; induction hcard : S.card using Nat.strongRecOn generalizing S with
  | ind m ih =>
    intro hSne hS; by_cases h1 : m = 1
    · obtain ⟨x₀, rfl⟩ := Finset.card_eq_one.mp (hcard.trans h1)
      obtain ⟨p₁, hp₁, p₂, hp₂, _, _, h12, _, _⟩ :=
        three_le_enatCard_connectedComponents_iff.mp (hS x₀ (Finset.mem_singleton_self x₀)).2
      exact ⟨{(x₀, p₁, p₂)}, by simp [h1], fun t ht ↦ Finset.mem_singleton.mp ht ▸
        ⟨Finset.mem_singleton_self x₀, hp₁, hp₂, h12.symm, by
          rw [Finset.coe_singleton, disjoint_singleton_right]
          exact fun h ↦ (connectedComponentIn_subset (Γ \ {x₀}) p₁ h).2 rfl⟩, by simp⟩
    · have hm_pos : 0 < m := hcard ▸ Finset.card_pos.mpr hSne
      obtain ⟨r₀, hr₀S⟩ := hSne; have hr₀Γ := (hS r₀ hr₀S).1
      let fset : Pt n → Finset (Pt n) := fun u ↦ S.filter (· ∈ treeArc Γ r₀ u)
      obtain ⟨y, hyS, hy_max⟩ := Finset.exists_max_image S (fun u ↦ (fset u).card) ⟨r₀, hr₀S⟩
      have hyr₀ : y ≠ r₀ := by
        obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hr₀S, hcard]; omega)
        rcases Finset.mem_erase.mp hs₁ with ⟨hs₁_ne, hs₁S⟩
        have hf : fset r₀ = {r₀} := Finset.ext fun s ↦ by
          simp only [fset, Finset.mem_filter, IsRectifiableTree.treeArc_self hr₀Γ,
            mem_singleton_iff, Finset.mem_singleton, and_iff_right_iff_imp]; exact fun h ↦ h ▸ hr₀S
        have hsub2 : ({r₀, s₁} : Finset _) ⊆ fset s₁ := fun u hu ↦ by
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact Finset.mem_filter.mpr ⟨hr₀S, hTree.left_mem_treeArc hr₀Γ (hS s₁ hs₁S).1⟩
          · rw [Finset.mem_singleton.mp hu']
            exact Finset.mem_filter.mpr ⟨hs₁S, hTree.right_mem_treeArc hr₀Γ (hS s₁ hs₁S).1⟩
        intro hy_eq; have hle := hy_max s₁ hs₁S
        have h2 := (Finset.card_pair hs₁_ne.symm).symm.trans_le (Finset.card_le_card hsub2)
        rw [hy_eq, show (fset r₀).card = 1 by rw [hf, Finset.card_singleton]] at hle; omega
      let S₀ := S.erase y; have hyΓ := (hS y hyS).1; let C₀ := connectedComponentIn (Γ \ {y}) r₀
      have hS₀_in_C₀ : ∀ s ∈ S₀, s ∈ C₀ := fun s hs ↦ by
        rcases Finset.mem_erase.mp hs with ⟨hsy, hsS⟩; have hsΓ := (hS s hsS).1
        have hy_not_arc : y ∉ treeArc Γ r₀ s := fun hy_arc ↦ by
          have hsub := (hTree.treeArc_eq_union_of_mem hr₀Γ hsΓ hy_arc).1 ▸ subset_union_left
          have hs_not : s ∉ treeArc Γ r₀ y := fun hs_arc ↦ by
            have heq := Subset.antisymm hsub
              ((hTree.treeArc_eq_union_of_mem hr₀Γ hyΓ hs_arc).1 ▸ subset_union_left)
            obtain ⟨α₁, hα₁, _, h1⟩ := hTree.exists_injective_path_treeArc hr₀Γ hyΓ hyr₀.symm
            have hsr₀ : r₀ ≠ s := fun h ↦ hyr₀ (mem_singleton_iff.mp
              (IsRectifiableTree.treeArc_self hr₀Γ ▸ h ▸ hy_arc))
            obtain ⟨α₂, hα₂, _, h2⟩ := hTree.exists_injective_path_treeArc hr₀Γ hsΓ hsr₀
            rcases Path.endpoints_eq_or_swap_of_range_eq hα₁ hα₂ (h1.symm.trans (heq.trans h2))
              with ⟨_, hys⟩ | ⟨hr₀s, _⟩ <;> [exact hsy hys.symm; exact hsr₀ hr₀s]
          have hsub_s : insert s (fset y) ⊆ fset s := fun u hu ↦ by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact Finset.mem_filter.mpr ⟨hsS, hTree.right_mem_treeArc hr₀Γ hsΓ⟩
            · exact Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hu').1, hsub (Finset.mem_filter.mp hu').2⟩
          have hle := Finset.card_le_card hsub_s
          rw [Finset.card_insert_of_notMem (by simp [fset, Finset.mem_filter, hs_not])] at hle
          exact (Nat.lt_of_succ_le hle).not_ge (hy_max s hsS)
        exact (hTree.isConnected_treeArc hr₀Γ hsΓ).isPreconnected.subset_connectedComponentIn
          (hTree.left_mem_treeArc hr₀Γ hsΓ) (show treeArc Γ r₀ s ⊆ Γ \ {y} from fun u hu ↦
            ⟨hTree.treeArc_subset hr₀Γ hsΓ hu, fun huy ↦ hy_not_arc (huy ▸ hu)⟩)
          (hTree.right_mem_treeArc hr₀Γ hsΓ)
      obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ :=
        three_le_enatCard_connectedComponents_iff.mp (hS y hyS).2
      obtain ⟨d₁, hd₁, d₂, hd₂, hd₁0, hd₂0, hd12⟩ : ∃ d₁ ∈ Γ \ {y}, ∃ d₂ ∈ Γ \ {y},
          connectedComponentIn (Γ \ {y}) d₁ ≠ C₀ ∧ connectedComponentIn (Γ \ {y}) d₂ ≠ C₀ ∧
          connectedComponentIn (Γ \ {y}) d₁ ≠ connectedComponentIn (Γ \ {y}) d₂ :=
        if hc1 : connectedComponentIn (Γ \ {y}) p₁ = C₀ then
          ⟨p₂, hp₂, p₃, hp₃, hc1 ▸ h12.symm, hc1 ▸ h13.symm, h23⟩
        else if hc2 : connectedComponentIn (Γ \ {y}) p₂ = C₀ then
          ⟨p₁, hp₁, p₃, hp₃, hc1, hc2 ▸ h23.symm, h13⟩
        else ⟨p₁, hp₁, p₂, hp₂, hc1, hc2, h12⟩
      have hD_disj : ∀ {d}, d ∈ Γ \ {y} → connectedComponentIn (Γ \ {y}) d ≠ C₀ →
          Disjoint (connectedComponentIn (Γ \ {y}) d) C₀ ∧
          Disjoint (connectedComponentIn (Γ \ {y}) d) (S : Set _) := fun {d} _ hDC₀ ↦
        have h1 := Set.disjoint_left.mpr fun _ hz1 hz2 ↦
          hDC₀ ((connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm)
        ⟨h1, Set.disjoint_left.mpr fun z hzD hzS ↦ if hzy : z = y then
          (connectedComponentIn_subset _ _ hzD).2 hzy else
          Set.disjoint_left.mp h1 hzD (hS₀_in_C₀ z (Finset.mem_erase.mpr ⟨hzy, hzS⟩))⟩
      obtain ⟨L₀, hL₀_card, hprop₀, hdisj₀⟩ := ih (m - 1) (Nat.sub_lt hm_pos zero_lt_one) S₀
        (by rw [Finset.card_erase_of_mem hyS, hcard]) ⟨r₀, Finset.mem_erase.mpr ⟨hyr₀.symm, hr₀S⟩⟩
        fun x hx ↦ hS x (Finset.mem_of_mem_erase hx)
      let comp := fun t : Pt n × Pt n × Pt n ↦ connectedComponentIn (Γ \ {t.1}) t.2.1
      have hL₀_in_C₀ : ∀ t ∈ L₀, y ∉ comp t → comp t ⊆ C₀ ∧ Disjoint (comp t) (S : Set _) :=
        fun t ht hy_not ↦ by
        rcases hprop₀ t ht with ⟨htS₀, hw, _, _, hdisj_S₀⟩
        have hinC₀ : insert t.1 (comp t) ⊆ C₀ := by
          change insert t.1 (comp t) ⊆ connectedComponentIn (Γ \ {y}) r₀
          rw [connectedComponentIn_eq (hS₀_in_C₀ t.1 htS₀)]
          exact (hTree.isSubtree_insert_connectedComponentIn_sdiff_singleton
            (hS t.1 (Finset.mem_of_mem_erase htS₀)).1 hw).isRectifiableCurve.isPreconnected
            |>.subset_connectedComponentIn (mem_insert _ _)
              (show insert t.1 (comp t) ⊆ Γ \ {y} from fun z hz ↦ (mem_insert_iff.mp hz).elim
                (· ▸ ⟨(hS t.1 (Finset.mem_of_mem_erase htS₀)).1, (Finset.mem_erase.mp htS₀).1⟩)
                fun hzC ↦ ⟨(connectedComponentIn_subset _ _ hzC).1, fun hzy ↦ hy_not (hzy ▸ hzC)⟩)
        exact ⟨(subset_insert _ _).trans hinC₀, Set.disjoint_left.mpr fun z hzC hzS ↦
          if hzy : z = y then hy_not (hzy ▸ hzC) else
            Set.disjoint_left.mp hdisj_S₀ hzC (Finset.mem_erase.mpr ⟨hzy, hzS⟩)⟩
      have hr₀_mem : r₀ ∈ Γ \ {y} := ⟨hr₀Γ, hyr₀.symm⟩
      have h_ins : ∀ {A : Finset _} {d : Pt n}, A ⊆ L₀ → (∀ t ∈ A, y ∉ comp t) → d ∈ Γ \ {y} →
          connectedComponentIn (Γ \ {y}) d ≠ C₀ → (A : Set _).PairwiseDisjoint comp →
          let A' := insert (y, d, r₀) A
          A'.card = A.card + 1 ∧ (∀ t ∈ A', t.1 ∈ S ∧ t.2.1 ∈ Γ \ {t.1} ∧ t.2.2 ∈ Γ \ {t.1} ∧
            connectedComponentIn (Γ \ {t.1}) t.2.2 ≠ connectedComponentIn (Γ \ {t.1}) t.2.1 ∧
            Disjoint (connectedComponentIn (Γ \ {t.1}) t.2.1) (S : Set _)) ∧
          (A' : Set _).PairwiseDisjoint comp := fun {A d} hAL hAy hd hDC₀ hAd ↦ by
        have hD := hD_disj hd hDC₀
        refine ⟨Finset.card_insert_of_notMem fun h ↦
          (Finset.mem_erase.mp (hprop₀ _ (hAL h)).1).1 rfl, fun t ht ↦
          (Finset.mem_insert.mp ht).elim (fun h ↦ h ▸ ⟨hyS, hd, hr₀_mem, hDC₀.symm, hD.2⟩)
          fun htA ↦ let ⟨h1, h2, h3, h4, _⟩ := hprop₀ t (hAL htA)
          ⟨Finset.mem_of_mem_erase h1, h2, h3, h4, (hL₀_in_C₀ t (hAL htA) (hAy t htA)).2⟩, ?_⟩
        rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨hAd, fun t ht _ ↦ hD.1.mono_right (hL₀_in_C₀ t (hAL ht) (hAy t ht)).1⟩
      by_cases hex_t : ∃ t₀ ∈ L₀, y ∈ comp t₀
      · obtain ⟨t₀, ht₀, hyt₀⟩ := hex_t
        have hy_not : ∀ t ∈ L₀, t ≠ t₀ → y ∉ comp t :=
          fun t ht htt₀ hyt ↦ Set.disjoint_left.mp (hdisj₀ ht ht₀ htt₀) hyt hyt₀
        obtain ⟨hc1, hp1, hd1⟩ := h_ins (Finset.erase_subset t₀ L₀)
          (fun t ht ↦ hy_not t (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp ht).1)
          hd₁ hd₁0 (hdisj₀.subset (Finset.erase_subset _ _))
        have h_ne2 : (y, d₂, r₀) ∉ insert (y, d₁, r₀) (L₀.erase t₀) := fun h ↦
          (Finset.mem_insert.mp h).elim (fun h ↦ hd12 (by cases h; rfl))
            fun h ↦ (Finset.mem_erase.mp (hprop₀ _ (Finset.mem_erase.mp h).2).1).1 rfl
        have hL₀_pos : 1 ≤ L₀.card := Finset.card_pos.mpr ⟨t₀, ht₀⟩
        refine ⟨insert (y, d₂, r₀) (insert (y, d₁, r₀) (L₀.erase t₀)), (by
          rw [Finset.card_insert_of_notMem h_ne2, hc1, Finset.card_erase_of_mem ht₀, hL₀_card]
          omega), fun t ht ↦ (Finset.mem_insert.mp ht).elim
            (fun h ↦ h ▸ ⟨hyS, hd₂, hr₀_mem, hd₂0.symm, (hD_disj hd₂ hd₂0).2⟩) (hp1 t), ?_⟩
        rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]; refine ⟨hd1, fun t ht _ ↦ ?_⟩
        exact (Finset.mem_insert.mp ht).elim (fun h ↦ h ▸ Set.disjoint_left.mpr fun _ hz1 hz2 ↦
          hd12 ((connectedComponentIn_eq hz2).trans (connectedComponentIn_eq hz1).symm))
          fun ht' ↦ (hD_disj hd₂ hd₂0).1.mono_right (hL₀_in_C₀ t (Finset.mem_erase.mp ht').2
            (hy_not t (Finset.mem_erase.mp ht').2 (Finset.mem_erase.mp ht').1)).1
      · push Not at hex_t; obtain ⟨hc1, hp1, hd1⟩ := h_ins Subset.rfl hex_t hd₁ hd₁0 hdisj₀
        exact ⟨_, by rw [hc1, hL₀_card]; omega, hp1, hd1⟩

private lemma MinCtx.lt_infDist (c : MinCtx E Γ r) {d : ℝ} (hd : 0 ≤ d) {x : Pt n}
    (hx : x ∉ Metric.cthickening d E) : d < infDist x E :=
  not_le.mp ((TauCeti.mem_cthickening_iff_infDist_le c.e_ne hd).not.mp hx)

private lemma MinCtx.finite_topBranch_diff_cthickening (c : MinCtx E Γ r) {δ : ℝ} (hδ : 0 < δ) :
    {x ∈ Γ \ Metric.cthickening ((2 + δ) * r) E |
      3 ≤ ENat.card (ConnectedComponents ↥(Γ \ {x}))}.Finite := by
  by_contra hinf; have hr := c.r_pos; have hδr : 0 < δ * r := mul_pos hδ hr
  obtain ⟨m, hm⟩ := exists_nat_gt ((μH[1] Γ).toReal / (δ * r))
  obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hinf (m + 1)
  obtain ⟨L, hL_card, hprop, hdisj⟩ := exists_disjoint_cut_components_of_finset_topBranch c.tree S
    (Finset.card_pos.mp (by omega)) fun x hx ↦ ⟨(hS_sub hx).1.1, (hS_sub hx).2⟩
  let C : Pt n × Pt n × Pt n → CSet n := fun t ↦ connectedComponentIn (Γ \ {t.1}) t.2.1
  have hC_meas : ∀ t, MeasurableSet (C t) := fun t ↦ by
    obtain ⟨W, hWo, hGC⟩ := c.tree.exists_open_inter_eq_connectedComponentIn t.1 t.2.1
    exact (show C t = Γ ∩ W from Set.ext fun z ↦ ⟨fun hzC ↦ ⟨(connectedComponentIn_subset _ _
      |>.trans sdiff_subset) hzC, (hGC z ((connectedComponentIn_subset _ _).trans sdiff_subset
      hzC)).mpr hzC⟩, fun ⟨hzΓ, hzW⟩ ↦ (hGC z hzΓ).mp hzW⟩) ▸
      c.tree.isClosed.measurableSet.inter hWo.measurableSet
  have hC_lb : ∀ t ∈ L, ENNReal.ofReal (δ * r) ≤ μH[1] (C t) := fun t ht ↦ by
    rcases hprop t ht with ⟨ht_S, hw, hu, hne, _⟩; have ht_in := hS_sub ht_S
    have hloose := (c.tree.isLooseBranch_insert_connectedComponentIn_sdiff_singleton
      ht_in.1.1 hw hu hne).1
    obtain ⟨p, hpT, hpE⟩ := Set.not_disjoint_iff.mp fun hnc ↦
      c.no_nonCovering_looseBranch ⟨_, hloose, isNonCovering_iff.mpr hnc⟩
    have hp_inf := (TauCeti.mem_cthickening_iff_infDist_le c.e_ne (by positivity)).mp hpE
    have hpt_inf := c.lt_infDist (by positivity) ht_in.1.2
    have := nullSingletonClass_hausdorff (Pt n) one_pos
    have hmeas_eq : μH[1] (insert t.1 (C t)) = μH[1] (C t) := le_antisymm
      ((show insert t.1 (C t) = C t ∪ {t.1} by ext; simp) ▸ (measure_union_le _ _).trans_eq
        (by rw [measure_singleton, add_zero])) (measure_mono (subset_insert _ _))
    have := infDist_le_infDist_add_dist (x := t.1) (y := p) (s := E)
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ((edist_dist t.1 p).symm ▸
      (hloose.1.2.1.edist_le_hausdorffMeasure (mem_insert _ _) hpT).trans_eq hmeas_eq)
  have hsum_le : ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (δ * r) ≤ μH[1] Γ :=
    (by rw [Finset.sum_const, nsmul_eq_mul, hL_card, hS_card] :
        (((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (δ * r)) = ∑ _ ∈ L, ENNReal.ofReal (δ * r)).trans_le
      ((Finset.sum_le_sum hC_lb).trans <| (measure_biUnion_finset hdisj fun t _ ↦ hC_meas t) ▸
        measure_mono (iUnion₂_subset fun t _ ↦
          (connectedComponentIn_subset _ _).trans sdiff_subset))
  have hreal := ENNReal.toReal_mono c.tree.hausdorffMeasure_ne_top hsum_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hδr.le] at hreal
  linarith [(div_lt_iff₀ hδr).mp hm, mul_lt_mul_of_pos_right
    (show (m : ℝ) < (m + 1 : ℕ) by exact_mod_cast Nat.lt_succ_self m) hδr]

private lemma MinCtx.local_ray_and_complement (c : MinCtx E Γ r)
    {x : Pt n} (hx : x ∈ Γ \ Metric.cthickening (6 * r) E) :
    ∃ R > 0, R < r ∧ (∀ q ∈ Metric.closedBall x R, q ∉ Metric.cthickening (3 * r) E) ∧
      (∀ w ∈ Γ ∩ Metric.closedBall x R, w ≠ x →
        ¬ (3 ≤ ENat.card (ConnectedComponents ↥(Γ \ {w})))) ∧
      ∀ w ∈ Γ \ {x}, ∃ a ∈ connectedComponentIn (Γ \ {x}) w ∩ Metric.sphere x R,
        ∃ Γ₁ : CSet n, IsRectifiableCurve Γ₁ ∧ a ∈ Γ₁ ∧ x ∉ Γ₁ ∧ treeArc Γ x a = segment ℝ x a ∧
          connectedComponentIn (Γ \ {x}) w = directedOpenArc Γ x a ∪ Γ₁ := by
  have hr := c.r_pos
  have hB_fin : {w ∈ Γ \ Metric.cthickening (3 * r) E |
      3 ≤ ENat.card (ConnectedComponents ↥(Γ \ {w}))}.Finite := by
    simpa [show (2 + 1 : ℝ) * r = 3 * r by ring] using c.finite_topBranch_diff_cthickening one_pos
  obtain ⟨r_b, hr_b_pos, hr_b_disj⟩ := Metric.isOpen_iff.mp
    (hB_fin.subset sdiff_subset).isClosed.isOpen_compl x (·.2 (mem_singleton x))
  let R := min (r / 2) (r_b / 2); have hR_pos : 0 < R := lt_min (half_pos hr) (half_pos hr_b_pos)
  have hR_ltr : R < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hball_not_3r : ∀ q ∈ Metric.closedBall x R, q ∉ Metric.cthickening (3 * r) E := fun q hq hE ↦
    by have h6r := c.lt_infDist (by positivity) hx.2
       have hq_inf := (TauCeti.mem_cthickening_iff_infDist_le c.e_ne (by positivity)).mp hE
       have hqx : dist x q ≤ r := (dist_comm q x ▸ mem_closedBall.mp hq).trans hR_ltr.le
       linarith [infDist_le_infDist_add_dist (x := x) (y := q) (s := E)]
  refine ⟨R, hR_pos, hR_ltr, hball_not_3r, fun w ⟨hwΓ, hwB⟩ hwx h3 ↦ hr_b_disj (mem_ball.mpr
    ((mem_closedBall.mp hwB).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_b_pos))))
    ⟨⟨⟨hwΓ, hball_not_3r w hwB⟩, h3⟩, hwx⟩, fun w hw ↦ ?_⟩
  let C := connectedComponentIn (Γ \ {x}) w
  have hnot_2r : ∀ {p}, p ∈ Metric.cthickening (2 * r) E → R < dist p x := fun {p} hpE ↦
    lt_of_not_ge fun hle ↦ hball_not_3r p (mem_closedBall.mpr hle)
      (cthickening_mono (by linarith) E hpE)
  obtain ⟨q_out, hq_out_C, hq_out_R⟩ : ∃ q_out ∈ insert x C, R < dist q_out x := by
    by_cases hex : ∃ u ∈ Γ \ {x}, connectedComponentIn (Γ \ {x}) u ≠ C
    · obtain ⟨u, hu, hne_u⟩ := hex; by_contra hnone; push Not at hnone
      exact c.no_nonCovering_looseBranch
        ⟨_, (c.tree.isLooseBranch_insert_connectedComponentIn_sdiff_singleton hx.1 hw hu hne_u).1,
          isNonCovering_iff.mpr <| Set.disjoint_left.mpr fun p hpC hpE ↦
            (hnot_2r hpE).not_ge (hnone p hpC)⟩
    · push Not at hex; obtain ⟨p, hpΓ, hpE⟩ := c.cov
      have hpx : p ≠ x := fun h ↦ hball_not_3r x (mem_closedBall_self hR_pos.le)
        (h ▸ cthickening_mono (by linarith) E hpE)
      exact ⟨p, mem_insert_of_mem x (hex p ⟨hpΓ, hpx⟩ ▸ mem_connectedComponentIn ⟨hpΓ, hpx⟩),
        hnot_2r hpE⟩
  have hsub_C := c.tree.isSubtree_insert_connectedComponentIn_sdiff_singleton hx.1 hw
  obtain ⟨γ, hγ_inj, hγ_in_C, _⟩ := (hsub_C.isRectifiableTree c.tree).exists_injective_path_treeArc
    (mem_insert x C) hq_out_C (fun h ↦ by simp [← h] at hq_out_R; linarith)
  have hF_cl : IsClosed ((Metric.ball x R)ᶜ) := isOpen_ball.isClosed_compl
  have hne_hit : (range γ ∩ (Metric.ball x R)ᶜ).Nonempty :=
    ⟨q_out, γ.target_mem_range, fun h ↦ (mem_ball.mp h).not_gt hq_out_R⟩
  have hx_nF : x ∉ (Metric.ball x R)ᶜ := not_not.mpr (mem_ball_self hR_pos)
  let τ := γ.firstHit hF_cl hne_hit; let a := γ τ
  have ha_sph : a ∈ Metric.sphere x R := by
    have hfr := γ.firstHit_mem_frontier hF_cl hne_hit hx_nF
    rwa [frontier_compl, frontier_ball x hR_pos.ne'] at hfr
  have hax_ne : x ≠ a := fun h ↦ by
    have hd := mem_sphere.mp ha_sph; rw [← h, dist_self] at hd; linarith
  let α : Path x a := (γ.subpath 0 τ).cast γ.source.symm rfl
  have hα_in_C : range α ⊆ insert x C :=
    (by rintro _ ⟨s, rfl⟩; exact mem_range_self _ : range α ⊆ range γ).trans hγ_in_C
  have ha_C : a ∈ C := (hα_in_C α.target_mem_range).resolve_left hax_ne.symm
  have haΓ : a ∈ Γ := (connectedComponentIn_subset _ _ ha_C).1
  have heq_xa : treeArc Γ x a = range α := (c.tree.range_eq_treeArc
    ((Path.injective_cast_iff _ _ _).mpr ((Path.injective_subpath_iff hγ_inj 0 τ).mpr
      ((γ.firstHit_pos_iff hF_cl hne_hit).mpr hx_nF).ne)) (hα_in_C.trans hsub_C.subset)).symm
  have hxa_ball : ∀ u ∈ directedOpenArc Γ x a, u ∈ Metric.ball x R := fun u hu ↦ by
    obtain ⟨s, rfl⟩ : u ∈ range α := heq_xa ▸ hu.1
    exact by_contra fun hu_nb ↦ (mem_directedOpenArc_iff.mp hu).2.2
      (by simp [α, (γ.subpath_zero_firstHit_mem_iff hF_cl hne_hit hx_nF s).mp hu_nb, a])
  have hno_xa : ∀ u ∈ directedOpenArc Γ x a, ¬ (3 ≤ ENat.card (ConnectedComponents ↥(Γ \ {u}))) :=
    fun u hu h3 ↦ hr_b_disj (mem_ball.mpr (lt_trans (mem_ball.mp (hxa_ball u hu))
      ((min_le_right _ _).trans_lt (half_lt_self hr_b_pos)))) ⟨⟨⟨c.tree.treeArc_subset hx.1
        haΓ hu.1, hball_not_3r u (ball_subset_closedBall (hxa_ball u hu))⟩, h3⟩,
        (mem_directedOpenArc_iff.mp hu).2.1⟩
  obtain ⟨_, _, hΓ₁, ha₁, _, _, hCy_eq, _⟩ :=
    c.tree.split_sdiff_directedOpenArc hx.1 haΓ hax_ne hno_xa
  exact ⟨a, ⟨ha_C, ha_sph⟩, Γ \ connectedComponentIn (Γ \ {a}) x, hΓ₁, ha₁,
    (·.2 (mem_connectedComponentIn ⟨hx.1, hax_ne⟩)), c.treeArc_eq_segment hx.1 haΓ hax_ne
      (Set.disjoint_left.mpr fun u hu huE ↦ hball_not_3r u (ball_subset_closedBall (hxa_ball u hu))
        (cthickening_mono (by linarith) E huE)) hno_xa, (connectedComponentIn_eq ha_C).trans hCy_eq⟩

private lemma MinCtx.two_le_enatCard_sdiff_singleton (c : MinCtx E Γ r)
    {x : Pt n} (hx : x ∈ Γ \ Metric.cthickening (6 * r) E) :
    2 ≤ ENat.card (ConnectedComponents ↥(Γ \ {x})) := by
  by_contra hnot2
  obtain ⟨R, hR_pos, _, hball_not_3r, hno_top, hray⟩ := c.local_ray_and_complement hx
  obtain ⟨p₀, hp₀Γ, hp₀E⟩ := c.cov
  have hp₀x : p₀ ≠ x := fun h ↦ hball_not_3r x (mem_closedBall_self hR_pos.le)
    (h ▸ cthickening_mono (by linarith [c.r_pos]) E hp₀E)
  obtain ⟨a, ⟨ha_C, ha_sph⟩, _, _, _, _, hseg, _⟩ := hray p₀ ⟨hp₀Γ, hp₀x⟩
  have haΓ : a ∈ Γ := (connectedComponentIn_subset _ _ ha_C).1
  have hax_ne : x ≠ a := fun h ↦ by
    have hd := mem_sphere.mp ha_sph; rw [← h, dist_self] at hd; linarith
  have hT_sub_B : ∀ q ∈ treeArc Γ x a, q ∈ Metric.closedBall x R := fun q hq ↦
    (convex_closedBall x R).segment_subset
      (mem_closedBall_self hR_pos.le) (sphere_subset_closedBall ha_sph) (hseg ▸ hq)
  obtain ⟨_, _, hΓ₁, ha₁, _, hunion, _, _⟩ := c.tree.split_sdiff_directedOpenArc hx.1 haΓ hax_ne
    fun u hu ↦ hno_top u ⟨c.tree.treeArc_subset hx.1 haΓ hu.1, hT_sub_B u hu.1⟩
      (mem_directedOpenArc_iff.mp hu).2.1
  let Γ₁ := Γ \ connectedComponentIn (Γ \ {a}) x; let T := treeArc Γ x a
  have hCy_all : connectedComponentIn (Γ \ {x}) a = Γ \ {x} :=
    Subset.antisymm (connectedComponentIn_subset _ _) fun q hq ↦ (by_contra fun hne ↦ hnot2
      (two_le_enatCard_connectedComponents_iff.mpr ⟨q, hq, a, ⟨haΓ, hax_ne.symm⟩, hne⟩) :
      connectedComponentIn (Γ \ {x}) q = connectedComponentIn (Γ \ {x}) a) ▸
      mem_connectedComponentIn hq
  have hsdiff_eq : (Γ \ T) ∪ {a} = Γ₁ := by
    ext q; simp only [T, Γ₁] at hunion ⊢; rw [hCy_all] at hunion
    rw [show Γ \ (Γ \ {x}) = {x} from Set.ext fun z ↦ ⟨fun ⟨hzΓ, h⟩ ↦
      by_contra (h ⟨hzΓ, ·⟩), fun hzx ↦ ⟨mem_singleton_iff.mp hzx ▸ hx.1, (·.2 hzx)⟩⟩] at hunion
    refine ⟨fun hq ↦ hq.elim (fun ⟨h1, h2⟩ ↦ ((hunion.symm ▸ (show q ∈ Γ \ directedOpenArc Γ x a
      from ⟨h1, (h2 <| ·.1)⟩) : q ∈ ({x} : Set _) ∪ Γ₁).resolve_left fun h ↦ h2
        (by rw [mem_singleton_iff.mp h]; exact c.tree.left_mem_treeArc hx.1 haΓ))) (· ▸ ha₁),
      fun hq₁ ↦ ?_⟩
    by_cases hqa : q = a; · exact Or.inr hqa
    have hq_u : q ∈ ({x} : Set _) ∪ Γ₁ := Or.inr hq₁; rw [hunion] at hq_u
    exact Or.inl ⟨hq_u.1, fun hqT ↦ hq_u.2 (mem_directedOpenArc_iff.mpr ⟨hqT,
      fun hqx ↦ hq₁.2 (hqx.symm ▸ mem_connectedComponentIn ⟨hx.1, hax_ne⟩), hqa⟩)⟩
  have hp₀_not_T : p₀ ∉ T := fun hpT ↦
    hball_not_3r p₀ (hT_sub_B p₀ hpT) (cthickening_mono (by linarith [c.r_pos]) E hp₀E)
  have hp₀_mem : p₀ ∈ Γ₁ \ {a} := ⟨hsdiff_eq ▸ Or.inl ⟨hp₀Γ, hp₀_not_T⟩,
    fun h ↦ hp₀_not_T (mem_singleton_iff.mp h ▸ c.tree.right_mem_treeArc hx.1 haΓ)⟩
  have ha_cl : a ∈ closure (Γ \ T) :=
    closure_mono ((connectedComponentIn_subset _ _).trans fun q (hq : q ∈ Γ₁ \ {a}) ↦
      (hsdiff_eq.symm ▸ hq.1).resolve_right hq.2)
      ((isRectifiableTree_iff.mpr ⟨hΓ₁, fun _ hJ ↦ c.tree.not_isJordanCurve
        (hJ.trans sdiff_subset)⟩).closure_connectedComponentIn_sdiff_singleton ha₁ hp₀_mem ▸
          mem_insert a _)
  exact c.no_nonCovering_looseBranch ⟨T, (isLooseBranch_iff_exists_isSubRoot c.tree).mpr
    ⟨⟨c.tree.treeArc_subset hx.1 haΓ, c.tree.isRectifiableCurve_treeArc hx.1 haΓ,
      ⟨x, c.tree.left_mem_treeArc hx.1 haΓ, a, c.tree.right_mem_treeArc hx.1 haΓ, hax_ne⟩⟩,
      a, isSubRoot_iff_mem_closure.mpr ⟨c.tree.right_mem_treeArc hx.1 haΓ, ha_cl⟩,
      hsdiff_eq ▸ hΓ₁.isConnected⟩, isNonCovering_iff.mpr <| Set.disjoint_left.mpr fun q hqT hqE ↦
        hball_not_3r q (hT_sub_B q hqT) (cthickening_mono (by linarith [c.r_pos]) E hqE)⟩

private lemma isConnected_openSegment_ray_union {x a : Pt n} {Γ₁ : CSet n} {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hεR : ε < R) (haS : a ∈ Metric.sphere x R)
    (hΓ₁ : IsRectifiableCurve Γ₁) (ha₁ : a ∈ Γ₁) (hdisj : ∀ q ∈ Metric.closedBall x ε, q ∉ Γ₁)
    (hseg : treeArc Γ x a = segment ℝ x a) :
    IsConnected ((directedOpenArc Γ x a ∪ Γ₁) \ Metric.closedBall x ε) := by
  let φ : ℝ → Pt n := fun t ↦ (1 - t) • x + t • a
  have hφ_d : ∀ t : ℝ, 0 ≤ t → dist (φ t) x = t * R := fun t ht ↦ by
    rw [dist_eq_norm, show φ t - x = t • (a - x) by dsimp [φ]; module,
      norm_smul, Real.norm_of_nonneg ht, ← dist_eq_norm, mem_sphere.mp haS]
  have heq : (directedOpenArc Γ x a ∪ Γ₁) \ Metric.closedBall x ε = (φ '' Ioc (ε / R) 1) ∪ Γ₁ := by
    ext q; simp only [Set.mem_sdiff, mem_union, mem_closedBall]; constructor
    · rintro ⟨hq_arc | hq₁, hq_far⟩
      · rcases (hseg ▸ (mem_directedOpenArc_iff.mp hq_arc).1) with ⟨s, t, _, ht, hst, rfl⟩
        have hs_eq : s = 1 - t := by linarith
        have htd : dist (s • x + t • a) x = t * R := by rw [hs_eq]; exact hφ_d t ht
        exact Or.inl ⟨t, ⟨(div_lt_iff₀ hR).mpr (by rw [htd] at hq_far; linarith),
          by linarith⟩, by simp [φ, hs_eq]⟩
      · exact Or.inr hq₁
    · rintro (⟨t, ⟨ht1, ht2⟩, rfl⟩ | hq₁)
      · have ht0 : 0 < t := (div_pos hε hR).trans ht1
        have hfar : ¬ dist (φ t) x ≤ ε :=
          by rw [hφ_d t ht0.le]; linarith [(div_lt_iff₀ hR).mp ht1]
        rcases eq_or_lt_of_le ht2 with rfl | ht_lt1
        · simp only [φ, sub_self, zero_smul, one_smul, zero_add] at hfar ⊢; exact ⟨Or.inr ha₁, hfar⟩
        · refine ⟨Or.inl (mem_directedOpenArc_iff.mpr ⟨hseg ▸
            ⟨1 - t, t, by linarith, ht0.le, by ring, rfl⟩, fun h0 ↦ ?_, fun h1 ↦ ?_⟩), hfar⟩
          · have := hφ_d t ht0.le; rw [h0, dist_self] at this; nlinarith [hR]
          · have hd := congrArg (dist · x) h1
            rw [hφ_d t ht0.le, mem_sphere.mp haS] at hd; nlinarith
      · exact ⟨Or.inr hq₁, fun hle ↦ hdisj q (mem_closedBall.mpr hle) hq₁⟩
  rw [heq]; exact ((isConnected_Ioc ((div_lt_one hR).mpr hεR)).image φ
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn).union
    ⟨a, ⟨1, ⟨(div_lt_one hR).mpr hεR, le_rfl⟩, by simp [φ]⟩, ha₁⟩ hΓ₁.isConnected

private lemma MinCtx.isBranchPoint_iff_isTopBranchPoint (c : MinCtx E Γ r)
    {z x : Pt n} (hx : x ∈ Γ \ Metric.cthickening (6 * r) E) :
    IsBranchPoint Γ z x ↔ IsTopBranchPoint Γ z x := by
  refine ⟨fun hbr ↦ ?_, IsTopBranchPoint.isBranchPoint⟩
  by_contra hnot_top; have hxz : x ≠ z := fun h ↦ hnot_top ⟨hx.1, Or.inl h⟩
  have hnot3 : ¬ (3 ≤ ENat.card (ConnectedComponents ↥(Γ \ {x}))) := (hnot_top ⟨hx.1, Or.inr ·⟩)
  obtain ⟨ε₀, hε₀_pos, hε₀_br⟩ := hbr.2.resolve_left hxz
  obtain ⟨R, hR_pos, _, _, _, hray⟩ := c.local_ray_and_complement hx
  obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ :=
    two_le_enatCard_connectedComponents_iff.mp (c.two_le_enatCard_sdiff_singleton hx)
  obtain ⟨a₁, ⟨_, ha₁S⟩, Γ₁₁, hΓ₁₁, ha₁_mem, hx_not_1, hseg₁, hC₁_eq⟩ := hray w₁ hw₁
  obtain ⟨a₂, ⟨_, ha₂S⟩, Γ₁₂, hΓ₁₂, ha₂_mem, hx_not_2, hseg₂, hC₂_eq⟩ := hray w₂ hw₂
  obtain ⟨r₁, hr₁_pos, hr₁_disj⟩ := Metric.isOpen_iff.mp hΓ₁₁.isClosed.isOpen_compl x hx_not_1
  obtain ⟨r₂, hr₂_pos, hr₂_disj⟩ := Metric.isOpen_iff.mp hΓ₁₂.isClosed.isOpen_compl x hx_not_2
  let ε := min (ε₀ / 2) (min (R / 2) (min (r₁ / 2) (r₂ / 2)))
  have hε_pos : 0 < ε := by positivity
  have hε_lt_R : ε < R :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hR_pos)
  have hb_disj : ∀ {r' : ℝ} {S : CSet n}, ε < r' →
      (∀ y ∈ Metric.ball x r', y ∉ S) → ∀ q ∈ Metric.closedBall x ε, q ∉ S :=
    fun hεr hdisj q hq ↦ hdisj q (mem_ball.mpr ((mem_closedBall.mp hq).trans_lt hεr))
  have hK₁_conn := isConnected_openSegment_ray_union hR_pos hε_pos hε_lt_R ha₁S hΓ₁₁ ha₁_mem
    (hb_disj (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
      (half_lt_self hr₁_pos)) hr₁_disj) hseg₁
  have hK₂_conn := isConnected_openSegment_ray_union hR_pos hε_pos hε_lt_R ha₂S hΓ₁₂ ha₂_mem
    (hb_disj (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
      (half_lt_self hr₂_pos)) hr₂_disj) hseg₂
  have hcov_ε : Γ \ Metric.closedBall x ε ⊆
      ((directedOpenArc Γ x a₁ ∪ Γ₁₁) \ Metric.closedBall x ε) ∪
      ((directedOpenArc Γ x a₂ ∪ Γ₁₂) \ Metric.closedBall x ε) := fun q ⟨hqΓ, hq_far⟩ ↦ by
    have hqx : q ≠ x := fun h ↦ hq_far (h ▸ mem_closedBall_self hε_pos.le)
    have hq_in : q ∈ connectedComponentIn (Γ \ {x}) w₁ ∨ q ∈ connectedComponentIn (Γ \ {x}) w₂ :=
      by_contra fun hneither ↦ hnot3 (three_le_enatCard_connectedComponents_iff.mpr
        ⟨w₁, hw₁, w₂, hw₂, q, ⟨hqΓ, hqx⟩, hw12,
          fun heq ↦ (not_or.mp hneither).1 (heq ▸ mem_connectedComponentIn ⟨hqΓ, hqx⟩),
          fun heq ↦ (not_or.mp hneither).2 (heq ▸ mem_connectedComponentIn ⟨hqΓ, hqx⟩)⟩)
    exact hq_in.elim (fun h1 ↦ Or.inl ⟨hC₁_eq ▸ h1, hq_far⟩) (fun h2 ↦ Or.inr ⟨hC₂_eq ▸ h2, hq_far⟩)
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ := three_le_enatCard_connectedComponents_iff.mp
    (hε₀_br ε hε_pos ((min_le_left _ _).trans_lt (half_lt_self hε₀_pos)))
  have hsame : ∀ {K : CSet n}, IsConnected K → K ⊆ Γ \ Metric.closedBall x ε →
      ∀ {p q}, p ∈ K → q ∈ K → connectedComponentIn (Γ \ Metric.closedBall x ε) p =
        connectedComponentIn (Γ \ Metric.closedBall x ε) q := fun hK hK_sub _ _ hpK hqK ↦
    connectedComponentIn_eq (hK.isPreconnected.subset_connectedComponentIn hpK hK_sub hqK)
  have hC₁_sub : (directedOpenArc Γ x a₁ ∪ Γ₁₁) \ Metric.closedBall x ε ⊆
      Γ \ Metric.closedBall x ε :=
    fun _ hu ↦ ⟨((connectedComponentIn_subset (Γ \ {x}) w₁) (hC₁_eq ▸ hu.1)).1, hu.2⟩
  have hC₂_sub : (directedOpenArc Γ x a₂ ∪ Γ₁₂) \ Metric.closedBall x ε ⊆
      Γ \ Metric.closedBall x ε :=
    fun _ hu ↦ ⟨((connectedComponentIn_subset (Γ \ {x}) w₂) (hC₂_eq ▸ hu.1)).1, hu.2⟩
  rcases hcov_ε hp₁ with h | h <;> rcases hcov_ε hp₂ with h' | h' <;>
    rcases hcov_ε hp₃ with h'' | h''
  all_goals first
    | exact h12 (hsame hK₁_conn hC₁_sub h h') | exact h12 (hsame hK₂_conn hC₂_sub h h')
    | exact h13 (hsame hK₁_conn hC₁_sub h h'') | exact h13 (hsame hK₂_conn hC₂_sub h h'')
    | exact h23 (hsame hK₁_conn hC₁_sub h' h'') | exact h23 (hsame hK₂_conn hC₂_sub h' h'')

private lemma MinCtx.hausdorffMeasure_directedOpenArc_le (c : MinCtx E Γ r)
    (hChain : ∀ {x₀ x₁ : Pt n}, x₀ ∈ Γ ∩ Metric.cthickening (2 * r) E →
      x₁ ∈ Γ ∩ Metric.cthickening (2 * r) E → ∃ (N : ℕ) (x : ℕ → Pt n), 2 ≤ N ∧ x 0 = x₀ ∧
        x 1 = x₁ ∧ x (N + 1) = x₀ ∧ (∀ i ∈ Finset.Icc 2 N, x i ∈ Γ ∩ Metric.cthickening (2 * r) E) ∧
        ∀ j ∈ Finset.Icc 1 N, dist (x j) (x (j + 1)) ≤ 4 * r)
    {z x y : Pt n} (hx : x ∈ Γ) (hy : y ∈ Γ) (hxy : x ≠ y)
    (hsub : directedOpenArc Γ x y ⊆ Γ \ Metric.cthickening (6 * r) E)
    (hno_br : ∀ w ∈ directedOpenArc Γ x y, ¬ IsBranchPoint Γ z w) :
    (μH[1] (directedOpenArc Γ x y)).toReal ≤ 4 * r := by
  have hr := c.r_pos
  obtain ⟨hΓ₀, _, hΓ₁, _, hdisj, hunion, _, hmeas⟩ := c.tree.split_sdiff_directedOpenArc hx hy hxy
    fun w hw h3 ↦ hno_br w hw (IsTopBranchPoint.isBranchPoint ⟨(hsub hw).1, Or.inr h3⟩)
  let Γ₀ := Γ \ connectedComponentIn (Γ \ {x}) y; let Γ₁ := Γ \ connectedComponentIn (Γ \ {y}) x
  by_contra hgt; rw [not_le] at hgt
  have hη_fin : μH[1] (directedOpenArc Γ x y) ≠ ⊤ := hausdorffMeasure_directedOpenArc Γ x y ▸
    (c.tree.isRectifiableCurve_treeArc hx hy).hausdorffMeasure_ne_top
  have h01_fin : μH[1] (Γ₀ ∪ Γ₁) ≠ ⊤ :=
    ne_top_of_le_ne_top c.tree.hausdorffMeasure_ne_top (hunion ▸ measure_mono sdiff_subset)
  have hpart : ∀ {p}, p ∈ Γ → p ∈ Metric.cthickening (2 * r) E → p ∈ Γ₀ ∨ p ∈ Γ₁ :=
    fun {p} hpΓ hpE ↦ (mem_union _ _ _).mp (hunion.symm ▸ (⟨hpΓ, fun h ↦
      (hsub h).2 (cthickening_mono (by linarith) E hpE)⟩ : p ∈ Γ \ _))
  have hdrop : ∀ Γ', IsRectifiableCurve Γ' → Γ ∩ Metric.cthickening (2 * r) E ⊆ Γ' →
      (μH[1] Γ').toReal < (μH[1] Γ).toReal → False := fun Γ' hΓ' hcov hlt ↦
    hlt.not_ge (ENNReal.toReal_mono hΓ'.hausdorffMeasure_ne_top (c.minimality Γ' hΓ' hcov))
  have hΓ_eq : (μH[1] Γ).toReal = (μH[1] Γ₀).toReal + (μH[1] Γ₁).toReal +
      (μH[1] (directedOpenArc Γ x y)).toReal := by
    rw [hmeas, measure_union hdisj hΓ₁.isClosed.measurableSet, ENNReal.toReal_add (by
        rw [measure_union hdisj hΓ₁.isClosed.measurableSet] at h01_fin; exact h01_fin) hη_fin,
      ENNReal.toReal_add hΓ₀.hausdorffMeasure_ne_top hΓ₁.hausdorffMeasure_ne_top]
  have hcov_0 : ¬ (Γ₀ ∩ Metric.cthickening (2 * r) E).Nonempty := fun ⟨x₀, hx₀Γ, hx₀E⟩ ↦ by
    by_cases h1e : ¬ (Γ₁ ∩ Metric.cthickening (2 * r) E).Nonempty
    · exact hdrop Γ₀ hΓ₀ (fun p ⟨hpΓ, hpE⟩ ↦ (hpart hpΓ hpE).resolve_right (fun h ↦
        h1e ⟨p, h, hpE⟩)) (by linarith [ENNReal.toReal_nonneg (a := μH[1] Γ₁)])
    · obtain ⟨x₁, hx₁Γ, hx₁E⟩ := not_not.mp h1e
      obtain ⟨N, seq, _, _, hseq1, hseqN, hseq_mem, hseq_dist⟩ :=
        hChain ⟨sdiff_subset hx₀Γ, hx₀E⟩ ⟨sdiff_subset hx₁Γ, hx₁E⟩
      have hsp : ∀ k ≤ N + 1, 1 ≤ k → seq k ∈ Γ₀ ∨ seq k ∈ Γ₁ := fun k hk1 hk2 ↦
        (eq_or_lt_of_le hk1).elim (· ▸ hseqN ▸ hpart (sdiff_subset hx₀Γ) hx₀E) fun hk_lt ↦
          (eq_or_lt_of_le hk2).elim (· ▸ hseq1 ▸ hpart (sdiff_subset hx₁Γ) hx₁E) fun hk_gt ↦
            let h := hseq_mem k (Finset.mem_Icc.mpr ⟨hk_gt, Nat.lt_succ_iff.mp hk_lt⟩)
            hpart h.1 h.2
      obtain ⟨j, hj, hj1, hj0⟩ : ∃ j ∈ Finset.Icc 1 N, seq j ∈ Γ₁ ∧ seq (j + 1) ∈ Γ₀ := by
        by_contra hno_j; push Not at hno_j
        have hall : ∀ k, 1 ≤ k → k ≤ N + 1 → seq k ∈ Γ₁ := fun k ↦ by
          induction k with
          | zero => intro h0; omega
          | succ k ih =>
            intro _ hk_le; rcases eq_or_ne k 0 with rfl | hk0
            · simpa [hseq1] using hx₁Γ
            · exact (hsp (k + 1) hk_le (by omega)).resolve_left (hno_j k
                (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, by omega⟩)
                (ih (Nat.pos_of_ne_zero hk0) (by omega)))
        exact Set.disjoint_left.mp hdisj hx₀Γ (hseqN ▸ hall (N + 1) (by omega) le_rfl)
      let a := seq j; let b := seq (j + 1); let Γ' := (Γ₁ ∪ segment ℝ a b) ∪ Γ₀
      have hΓ'_c : IsRectifiableCurve Γ' := (hΓ₁.union (isRectifiableCurve_segment a b)
        ⟨a, hj1, left_mem_segment ℝ a b⟩).union hΓ₀ ⟨b, Or.inr (right_mem_segment ℝ a b), hj0⟩
      have hΓ'_le : (μH[1] Γ').toReal ≤ (μH[1] Γ₀).toReal + (μH[1] Γ₁).toReal + dist a b := by
        have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h01_fin, (edist_lt_top a b).ne⟩)
          (((show Γ' = (Γ₀ ∪ Γ₁) ∪ segment ℝ a b by ext p; simp only [Γ', mem_union]; tauto) ▸
            measure_union_le _ _).trans_eq (by rw [hausdorffMeasure_segment]))
        rwa [ENNReal.toReal_add h01_fin (edist_lt_top a b).ne, ← dist_edist,
          measure_union hdisj hΓ₁.isClosed.measurableSet,
          ENNReal.toReal_add hΓ₀.hausdorffMeasure_ne_top hΓ₁.hausdorffMeasure_ne_top] at h2
      exact hdrop Γ' hΓ'_c (fun p ⟨hpΓ, hpE⟩ ↦ (hpart hpΓ hpE).elim Or.inr (Or.inl <| Or.inl ·))
        (by linarith [hseq_dist j hj])
  exact hdrop Γ₁ hΓ₁ (fun p ⟨hpΓ, hpE⟩ ↦ (hpart hpΓ hpE).resolve_left fun h ↦ hcov_0 ⟨p, h, hpE⟩)
    (by linarith [ENNReal.toReal_nonneg (a := μH[1] Γ₀)])

private lemma MinCtx.finite_branchPoints_diff_cthickening (c : MinCtx E Γ r) (z : Pt n) :
    {x ∈ Γ \ Metric.cthickening (6 * r) E | IsBranchPoint Γ z x}.Finite := by
  have htop_fin : {x ∈ Γ \ Metric.cthickening (6 * r) E |
      3 ≤ ENat.card (ConnectedComponents ↥(Γ \ {x}))}.Finite := by
    simpa [show (2 + 4 : ℝ) * r = 6 * r by ring] using
      c.finite_topBranch_diff_cthickening (by norm_num : (0 : ℝ) < 4)
  refine (htop_fin.insert z).subset fun x hx ↦ ?_
  rcases (c.isBranchPoint_iff_isTopBranchPoint hx.1).mp hx.2 with ⟨_, rfl | h3⟩
  exacts [mem_insert _ _, mem_insert_of_mem z ⟨hx.1, h3⟩]

end Engine

/-! ### Public pruning theorems for thickened and un-thickened minimizers -/

section PublicTheorems
variable {n : ℕ} {E Γ T η : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ}
variable {z x y : EuclideanSpace ℝ (Fin n)}
/-- Thickened `(P1)`: `Γ` admits no non-covering loose branch. -/
theorem no_nonCovering_looseBranch_cthickening (hE_ne : E.Nonempty) (hE : IsCompact E)
    (hr : 0 < r) (hΓ : IsMaxDistMinimizer (Metric.cthickening r E) r Γ) :
    ¬ ∃ T, IsLooseBranch Γ T ∧ IsNonCovering E r T :=
  (minCtx_cthickening hE_ne hE hr hΓ).no_nonCovering_looseBranch
/-- Thickened `(P2)` for unbranched directed open arcs outside `Metric.cthickening (6 * r) E`. -/
theorem hausdorffMeasure_directedOpenArc_le_four_mul_cthickening (hE_ne : E.Nonempty)
    (hE : IsCompact E) (hE_path : IsPathConnected E) (hr : 0 < r)
    (hΓ : IsMaxDistMinimizer (Metric.cthickening r E) r Γ) (hx : x ∈ Γ) (hy : y ∈ Γ) (hxy : x ≠ y)
    (hsub : directedOpenArc Γ x y ⊆ Γ \ Metric.cthickening (6 * r) E)
    (hno : ∀ w ∈ directedOpenArc Γ x y, ¬ IsBranchPoint Γ z w) :
    (μH[1] (directedOpenArc Γ x y)).toReal ≤ 4 * r :=
  (minCtx_cthickening hE_ne hE hr hΓ).hausdorffMeasure_directedOpenArc_le
    (fun h0 h1 ↦ exists_chain_of_isMaxDistMinimizer_cthickening hE hE_path hr hΓ h0 h1)
    hx hy hxy hsub hno
/-- Thickened `(P2)` for limbs outside `Metric.cthickening (6 * r) E`. -/
theorem hausdorffMeasure_limb_le_four_mul_cthickening (hE_ne : E.Nonempty) (hE : IsCompact E)
    (hE_path : IsPathConnected E) (hr : 0 < r)
    (hΓ : IsMaxDistMinimizer (Metric.cthickening r E) r Γ) (hlimb : IsLimb Γ z x y η)
    (hsub : η ⊆ Γ \ Metric.cthickening (6 * r) E) : (μH[1] η).toReal ≤ 4 * r :=
  hlimb.2.2.2.2.2.2.symm ▸ hausdorffMeasure_directedOpenArc_le_four_mul_cthickening hE_ne hE
    hE_path hr hΓ hlimb.1 hlimb.2.1 hlimb.2.2.1 (hlimb.2.2.2.2.2.2 ▸ hsub) hlimb.2.2.2.2.2.1
/-- Thickened `(P3)`: `Γ` has finitely many branch points outside `Metric.cthickening (6 * r) E`. -/
theorem finite_branchPoints_diff_cthickening (hE_ne : E.Nonempty) (hE : IsCompact E) (hr : 0 < r)
    (hΓ : IsMaxDistMinimizer (Metric.cthickening r E) r Γ) (z : EuclideanSpace ℝ (Fin n)) :
    {x ∈ Γ \ Metric.cthickening (6 * r) E | IsBranchPoint Γ z x}.Finite :=
  (minCtx_cthickening hE_ne hE hr hΓ).finite_branchPoints_diff_cthickening z
/-- Thickened `(P3)` restricted to any subtree `T ⊆ Γ`. -/
theorem IsSubtree.finite_branchPoints_cthickening (hE_ne : E.Nonempty) (hE : IsCompact E)
    (hr : 0 < r) (hΓ : IsMaxDistMinimizer (Metric.cthickening r E) r Γ) (hT : IsSubtree Γ T)
    (z : EuclideanSpace ℝ (Fin n)) :
    {x ∈ T \ Metric.cthickening (6 * r) E | IsBranchPoint Γ z x}.Finite :=
  (finite_branchPoints_diff_cthickening hE_ne hE hr hΓ z).subset
    fun _ hx ↦ ⟨⟨hT.subset hx.1.1, hx.1.2⟩, hx.2⟩
/-- Branch-point equivalence (`IsBranchPoint ↔ IsTopBranchPoint`) outside `B(E, 6r)`. -/
theorem isBranchPoint_iff_isTopBranchPoint_cthickening (hE_ne : E.Nonempty) (hE : IsCompact E)
    (hr : 0 < r) (hΓ : IsMaxDistMinimizer (Metric.cthickening r E) r Γ)
    (hx : x ∈ Γ \ Metric.cthickening (6 * r) E) : IsBranchPoint Γ z x ↔ IsTopBranchPoint Γ z x :=
  (minCtx_cthickening hE_ne hE hr hΓ).isBranchPoint_iff_isTopBranchPoint hx
/-- Thickened two-component separation outside `Metric.cthickening (6 * r) E`. -/
theorem two_le_enatCard_connectedComponents_cthickening (hE_ne : E.Nonempty) (hE : IsCompact E)
    (hr : 0 < r) (hΓ : IsMaxDistMinimizer (Metric.cthickening r E) r Γ)
    (hx : x ∈ Γ \ Metric.cthickening (6 * r) E) :
    2 ≤ ENat.card (ConnectedComponents ↥(Γ \ {x})) :=
  (minCtx_cthickening hE_ne hE hr hΓ).two_le_enatCard_sdiff_singleton hx
/-- Un-thickened `(P1)` when `E` is not contained in any rectifiable curve. -/
theorem no_nonCovering_looseBranch_of_isMaxDistMinimizer (hE : IsCompact E)
    (hno : ¬ ∃ Γ₀, IsRectifiableCurve Γ₀ ∧ E ⊆ Γ₀) (hr : 0 < r) (hΓ : IsMaxDistMinimizer E r Γ) :
    ¬ ∃ T, IsLooseBranch Γ T ∧ IsNonCovering E r T := by
  by_cases h : E.Nonempty
  · exact (minCtx_unthickened h hE hno hr hΓ).no_nonCovering_looseBranch
  · exact fun _ ↦ hno ⟨segment ℝ 0 0, isRectifiableCurve_segment 0 0,
      (not_nonempty_iff_eq_empty.mp h) ▸ empty_subset _⟩
/-- Un-thickened `(P2)` for unbranched directed open arcs outside `Metric.cthickening (6 * r) E`. -/
theorem hausdorffMeasure_directedOpenArc_le_four_mul_of_isMaxDistMinimizer (hE_ne : E.Nonempty)
    (hE : IsCompact E) (hE_path : IsPathConnected E) (hno : ¬ ∃ Γ₀, IsRectifiableCurve Γ₀ ∧ E ⊆ Γ₀)
    (hr : 0 < r) (hΓ : IsMaxDistMinimizer E r Γ) (hx : x ∈ Γ) (hy : y ∈ Γ) (hxy : x ≠ y)
    (hsub : directedOpenArc Γ x y ⊆ Γ \ Metric.cthickening (6 * r) E)
    (hno_br : ∀ w ∈ directedOpenArc Γ x y, ¬ IsBranchPoint Γ z w) :
    (μH[1] (directedOpenArc Γ x y)).toReal ≤ 4 * r :=
  (minCtx_unthickened hE_ne hE hno hr hΓ).hausdorffMeasure_directedOpenArc_le
    (fun h0 h1 ↦ exists_chain_of_isMaxDistMinimizer hE hE_path hr hΓ h0 h1) hx hy hxy hsub hno_br
/-- Un-thickened `(P2)` for limbs outside `Metric.cthickening (6 * r) E`. -/
theorem hausdorffMeasure_limb_le_four_mul_of_isMaxDistMinimizer (hE_ne : E.Nonempty)
    (hE : IsCompact E) (hE_path : IsPathConnected E) (hno : ¬ ∃ Γ₀, IsRectifiableCurve Γ₀ ∧ E ⊆ Γ₀)
    (hr : 0 < r) (hΓ : IsMaxDistMinimizer E r Γ) (hlimb : IsLimb Γ z x y η)
    (hsub : η ⊆ Γ \ Metric.cthickening (6 * r) E) : (μH[1] η).toReal ≤ 4 * r :=
  hlimb.2.2.2.2.2.2.symm ▸ hausdorffMeasure_directedOpenArc_le_four_mul_of_isMaxDistMinimizer
    hE_ne hE hE_path hno hr hΓ hlimb.1 hlimb.2.1 hlimb.2.2.1 (hlimb.2.2.2.2.2.2 ▸ hsub)
    hlimb.2.2.2.2.2.1
/-- Un-thickened `(P3)` outside `Metric.cthickening (6 * r) E`. -/
theorem finite_branchPoints_diff_cthickening_of_isMaxDistMinimizer (hE_ne : E.Nonempty)
    (hE : IsCompact E) (hno : ¬ ∃ Γ₀, IsRectifiableCurve Γ₀ ∧ E ⊆ Γ₀) (hr : 0 < r)
    (hΓ : IsMaxDistMinimizer E r Γ) (z : EuclideanSpace ℝ (Fin n)) :
    {x ∈ Γ \ Metric.cthickening (6 * r) E | IsBranchPoint Γ z x}.Finite :=
  (minCtx_unthickened hE_ne hE hno hr hΓ).finite_branchPoints_diff_cthickening z
/-- Un-thickened `(P3)` restricted to any subtree `T ⊆ Γ`. -/
theorem IsSubtree.finite_branchPoints_of_isMaxDistMinimizer (hE_ne : E.Nonempty) (hE : IsCompact E)
    (hno : ¬ ∃ Γ₀, IsRectifiableCurve Γ₀ ∧ E ⊆ Γ₀) (hr : 0 < r) (hΓ : IsMaxDistMinimizer E r Γ)
    (hT : IsSubtree Γ T) (z : EuclideanSpace ℝ (Fin n)) :
    {x ∈ T \ Metric.cthickening (6 * r) E | IsBranchPoint Γ z x}.Finite :=
  (finite_branchPoints_diff_cthickening_of_isMaxDistMinimizer hE_ne hE hno hr hΓ z).subset
    fun _ hx ↦ ⟨⟨hT.subset hx.1.1, hx.1.2⟩, hx.2⟩
/-- Un-thickened branch-point equivalence outside `Metric.cthickening (6 * r) E`. -/
theorem isBranchPoint_iff_isTopBranchPoint_of_isMaxDistMinimizer (hE_ne : E.Nonempty)
    (hE : IsCompact E) (hno : ¬ ∃ Γ₀, IsRectifiableCurve Γ₀ ∧ E ⊆ Γ₀) (hr : 0 < r)
    (hΓ : IsMaxDistMinimizer E r Γ) (hx : x ∈ Γ \ Metric.cthickening (6 * r) E) :
    IsBranchPoint Γ z x ↔ IsTopBranchPoint Γ z x :=
  (minCtx_unthickened hE_ne hE hno hr hΓ).isBranchPoint_iff_isTopBranchPoint hx
/-- Un-thickened two-component separation outside `Metric.cthickening (6 * r) E`. -/
theorem two_le_enatCard_connectedComponents_of_isMaxDistMinimizer (hE_ne : E.Nonempty)
    (hE : IsCompact E) (hno : ¬ ∃ Γ₀, IsRectifiableCurve Γ₀ ∧ E ⊆ Γ₀) (hr : 0 < r)
    (hΓ : IsMaxDistMinimizer E r Γ) (hx : x ∈ Γ \ Metric.cthickening (6 * r) E) :
    2 ≤ ENat.card (ConnectedComponents ↥(Γ \ {x})) :=
  (minCtx_unthickened hE_ne hE hno hr hΓ).two_le_enatCard_sdiff_singleton hx

/-- `descendantPath Γ z x x'` is contained in `connectedComponentIn (Γ \ {x}) x'`. -/
theorem descendantPath_subset_connectedComponentIn {x' : EuclideanSpace ℝ (Fin n)}
    (hTree : IsRectifiableTree Γ) (hchild : IsChild Γ z x x') :
    descendantPath Γ z x x' ⊆ connectedComponentIn (Γ \ {x}) x' := by
  have hxΓ := hchild.1.1.mem; have hx'Γ := hchild.1.2.1.mem; have hxx' := hchild.1.2.2.1
  have hzΓ : z ∈ Γ := by_contra fun hz_not ↦ by
    by_cases hex : ∃ α : Path z x', Injective α ∧ range α ⊆ Γ
    · exact hz_not (hex.choose_spec.2 hex.choose.source_mem_range)
    · have hm := hchild.1.2.2.2; rw [treeArc_def, dite_eq_right_of_eq_false (eq_false hex)] at hm
      split_ifs at hm <;> [exact hz_not (hm ▸ hxΓ); exact hm]
  let C := connectedComponentIn (Γ \ {x}) x'
  have hC_arc : ∀ {a b}, a ∈ C → b ∈ C → treeArc Γ a b ⊆ C := fun {a b} haC hbC ↦ by
    have ha := connectedComponentIn_subset _ _ haC; have hb := connectedComponentIn_subset _ _ hbC
    have hax : x ≠ a := fun h ↦ ha.2 h.symm; have hbx : x ≠ b := fun h ↦ hb.2 h.symm
    have hx_not : x ∉ treeArc Γ a b := (eq_or_ne a b).elim (fun h ↦ by
      rw [← h, IsRectifiableTree.treeArc_self ha.1]; exact fun h' ↦ hax h') fun hab hx_ab ↦
        (hTree.mem_directedOpenArc_iff_connectedComponentIn_ne ha.1 hb.1 hab hxΓ hax hbx).mp
          (mem_directedOpenArc_iff.mpr ⟨hx_ab, hax, hbx⟩)
          ((connectedComponentIn_eq haC).symm.trans (connectedComponentIn_eq hbC))
    change treeArc Γ a b ⊆ connectedComponentIn (Γ \ {x}) x'
    rw [connectedComponentIn_eq haC]; exact (hTree.isConnected_treeArc ha.1 hb.1).isPreconnected
      |>.subset_connectedComponentIn (hTree.left_mem_treeArc ha.1 hb.1)
      (show treeArc Γ a b ⊆ Γ \ {x} from
        fun u hu ↦ ⟨hTree.treeArc_subset ha.1 hb.1 hu, fun hux ↦ hx_not (hux ▸ hu)⟩)
  have hdesc_C : ∀ {d}, IsDescendant Γ z x' d → d ∈ C := fun {d} hd ↦
    (hTree.isConnected_treeArc hx'Γ hd.2.1.mem).isPreconnected
      |>.subset_connectedComponentIn (hTree.left_mem_treeArc hx'Γ hd.2.1.mem)
      (show treeArc Γ x' d ⊆ Γ \ {x} from fun u hu ↦ ⟨hTree.treeArc_subset hx'Γ hd.2.1.mem hu,
        fun hux ↦ hxx' (mem_singleton_iff.mp ((hTree.treeArc_eq_union_of_mem hzΓ hd.2.1.mem
          hd.2.2.2).2 ▸ ⟨hchild.1.2.2.2, hux ▸ hu⟩))⟩) (hTree.right_mem_treeArc hx'Γ hd.2.1.mem)
  intro p hp; rcases mem_descendantPath_iff.mp hp with
    ((hp_arc | rfl) | hp_desc) | ⟨u, d, hd_desc, hchild_ud, hp_ud⟩
  · obtain ⟨α, hα_inj, _, heq_xx'⟩ := hTree.exists_injective_path_treeArc hxΓ hx'Γ hxx'
    exact (heq_xx' ▸ Path.isConnected_range_sdiff_source hα_inj).isPreconnected
      |>.subset_connectedComponentIn ⟨hTree.right_mem_treeArc hxΓ hx'Γ, hxx'.symm⟩
        (sdiff_subset_sdiff_left (hTree.treeArc_subset hxΓ hx'Γ))
        ⟨(mem_directedOpenArc_iff.mp hp_arc).1, (mem_directedOpenArc_iff.mp hp_arc).2.1⟩
  · exact mem_connectedComponentIn ⟨hx'Γ, hxx'.symm⟩
  · exact hdesc_C hp_desc
  · have hdC := hdesc_C hd_desc; have huΓ := hchild_ud.1.1.mem; have hdΓ := hd_desc.2.1.mem
    have hsplit_zd := (hTree.treeArc_eq_union_of_mem hzΓ hdΓ hd_desc.2.2.2).1
    refine hC_arc ?_ hdC (mem_directedOpenArc_iff.mp hp_ud).1
    rcases hsplit_zd ▸ hchild_ud.1.2.2.2 with hu_zx' | hu_x'd
    · by_cases hux' : u = x'; · exact hux' ▸ mem_connectedComponentIn ⟨hx'Γ, hxx'.symm⟩
      exfalso; have hx_zd : x ∈ treeArc Γ z d := hsplit_zd ▸ Or.inl hchild.1.2.2.2
      by_cases hux : u = x
      · have hx'_zd : x' ∈ treeArc Γ z d := hsplit_zd ▸ Or.inl (hTree.right_mem_treeArc hzΓ hx'Γ)
        rw [(hTree.treeArc_eq_union_of_mem hzΓ hdΓ hx_zd).1] at hx'_zd
        exact hchild_ud.2 x' (mem_directedOpenArc_iff.mpr ⟨hux.symm ▸ hx'_zd.resolve_left fun h ↦
          hxx' (mem_singleton_iff.mp ((hTree.treeArc_eq_union_of_mem hzΓ hx'Γ
            hchild.1.2.2.2).2 ▸ ⟨h, hTree.right_mem_treeArc hxΓ hx'Γ⟩)).symm,
          fun h ↦ hxx' (h.trans hux).symm, hd_desc.2.2.1⟩) hd_desc.1
      · have hu_zx : u ∈ treeArc Γ z x :=
          (hTree.treeArc_eq_union_of_mem hzΓ hx'Γ hchild.1.2.2.2).1 ▸ hu_zx' |>.resolve_right
            fun h ↦ hchild.2 u (mem_directedOpenArc_iff.mpr ⟨h, hux, hux'⟩) hchild_ud.1.1
        rw [(hTree.treeArc_eq_union_of_mem hzΓ hdΓ hchild_ud.1.2.2.2).1] at hx_zd
        exact hchild_ud.2 x (mem_directedOpenArc_iff.mpr ⟨hx_zd.resolve_left fun hx_zu ↦
          hux (mem_singleton_iff.mp ((hTree.treeArc_eq_union_of_mem hzΓ hxΓ hu_zx).2 ▸
            ⟨hx_zu, hTree.right_mem_treeArc huΓ hxΓ⟩)).symm,
          fun h ↦ hux h.symm, fun h ↦ (connectedComponentIn_subset _ _ hdC).2 h.symm⟩) hchild.1.1
    · exact (hC_arc (mem_connectedComponentIn ⟨hx'Γ, hxx'.symm⟩) hdC) hu_x'd

end PublicTheorems
end Papers.arxiv_2309_08055
