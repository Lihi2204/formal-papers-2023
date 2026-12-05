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

public import Papers.arxiv_2309_08055.Defs
public import TauCeti.Topology.JordanCurve.Basic

import PaperLib.MeasureTheory.Geometric.WazewskiContinuum
import PaperLib.Topology.Path.ArcConnected
import PaperLib.Topology.Path.Variation
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.MutuallySingular
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.JordanCurve.Interval

/-!
# Chain Construction and Acyclicity (No-Loops Theorem) for Maximum Distance Minimizers

This module formalizes the `4r`-step chain construction along path-connected targets, the
topological structure and unique arcwise connectivity of rectifiable trees (`IsRectifiableTree`,
`treeArc`), and the acyclicity theorem proving that every `r`-maximum distance minimizer `Γ` of a
compact set `E ⊆ ℝⁿ` with positive directed excess `0 < Metric.directedHausdorffDist E Γ` contains
no topological Jordan curve (Paolini–Stepanov 2004), together with its specialization to
`r`-neighborhood minimizers `IsMaxDistMinimizer (Metric.cthickening r E) r Γ`.

## Main declarations

- `Papers.arxiv_2309_08055.IsRectifiableCurve.isPathConnected`,
  `Papers.arxiv_2309_08055.IsRectifiableCurve.locallyConnectedSpace`: path-connectedness and
  local connectedness of rectifiable curves via Ważewski's theorem.
- `Papers.arxiv_2309_08055.exists_chain_of_subset_cthickening`,
  `Papers.arxiv_2309_08055.exists_chain_of_isMaxDistMinimizer_cthickening`,
  `Papers.arxiv_2309_08055.exists_chain_of_isMaxDistMinimizer`: finite `4r`-step chains in
  `Γ ∩ Metric.cthickening (2 * r) E` joining any two points of `Γ ∩ Metric.cthickening (2 * r) E`.
- `Papers.arxiv_2309_08055.IsRectifiableTree`, `Papers.arxiv_2309_08055.treeArc`: rectifiable
  trees and the canonical unique simple arc joining any two points of a rectifiable tree.
- `Papers.arxiv_2309_08055.isRectifiableTree_of_isMaxDistMinimizer`,
  `Papers.arxiv_2309_08055.directedHausdorffDist_cthickening_pos_of_isRectifiableCurve`,
  `Papers.arxiv_2309_08055.isRectifiableTree_of_isMaxDistMinimizer_cthickening`,
  `Papers.arxiv_2309_08055.isRectifiableTree_of_not_exists_isRectifiableCurve_subset`: acyclicity
  (no-loops) theorem and automatic positivity of directed excess for `r`-neighborhood minimizers.

## Source correspondence

Formalizes Section 4 chain and tree-structure results from `arXiv:2309.08055`
(`AsymptoticsPaper.tex`):
- Section 4 (`\label{chain}`, lines 849–867): `exists_chain_of_subset_cthickening`,
  `exists_chain_of_isMaxDistMinimizer_cthickening`, `exists_chain_of_isMaxDistMinimizer`.
- Section 4 (`\label{no loops theorem}`, lines 871–874 and line 884; Paolini–Stepanov 2004,
  Theorem 5.5): `IsRectifiableTree`, `treeArc`, `isRectifiableTree_of_isMaxDistMinimizer`,
  `directedHausdorffDist_cthickening_pos_of_isRectifiableCurve`,
  `isRectifiableTree_of_isMaxDistMinimizer_cthickening`,
  `isRectifiableTree_of_not_exists_isRectifiableCurve_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_08055

open Filter Function Metric MeasureTheory MeasureTheory.Measure Set Bornology Module
open scoped ENNReal NNReal Topology unitInterval RealInnerProductSpace

/-! ### Path-connectedness and local connectedness of rectifiable curves -/

namespace IsRectifiableCurve

/-- Every rectifiable curve `Γ ⊆ ℝⁿ` is path-connected. -/
theorem isPathConnected {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))} (hΓ : IsRectifiableCurve Γ) :
    IsPathConnected Γ :=
  MeasureTheory.isPathConnected_of_isCompact_isConnected_of_hausdorffMeasure_ne_top
    hΓ.isCompact hΓ.isConnected hΓ.hausdorffMeasure_ne_top

/-- Every rectifiable curve `Γ ⊆ ℝⁿ` is locally connected in the subspace topology. -/
theorem locallyConnectedSpace {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : IsRectifiableCurve Γ) : LocallyConnectedSpace Γ :=
  MeasureTheory.locallyConnectedSpace_of_isCompact_isConnected_of_hausdorffMeasure_ne_top
    hΓ.isCompact hΓ.isConnected hΓ.hausdorffMeasure_ne_top

end IsRectifiableCurve

/-! ### Finite `4r`-step chains along path-connected targets -/

/-- If `E ⊆ ℝⁿ` is compact and path-connected, `Γ ⊆ ℝⁿ` is compact with
`E ⊆ Metric.cthickening r Γ` (`0 < r`), and `x₀, x₁ ∈ Γ ∩ Metric.cthickening (2 * r) E`, then
there exist `N ≥ 2` and a finite sequence `x : ℕ → ℝⁿ` with `x 0 = x₀`, `x 1 = x₁`,
`x (N + 1) = x₀`, `x i ∈ Γ ∩ Metric.cthickening (2 * r) E` for `2 ≤ i ≤ N`, and
`dist (x j) (x (j + 1)) ≤ 4 * r` for `1 ≤ j ≤ N`. -/
theorem exists_chain_of_subset_cthickening {n : ℕ} {E Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hE : IsCompact E) (hE_path : IsPathConnected E) (hΓ : IsCompact Γ) {r : ℝ} (hr : 0 < r)
    (hcov : E ⊆ Metric.cthickening r Γ) {x₀ x₁ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ Γ ∩ Metric.cthickening (2 * r) E) (hx₁ : x₁ ∈ Γ ∩ Metric.cthickening (2 * r) E) :
    ∃ (N : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)),
      2 ≤ N ∧ x 0 = x₀ ∧ x 1 = x₁ ∧ x (N + 1) = x₀ ∧
      (∀ i ∈ Finset.Icc 2 N, x i ∈ Γ ∩ Metric.cthickening (2 * r) E) ∧
      ∀ j ∈ Finset.Icc 1 N, dist (x j) (x (j + 1)) ≤ 4 * r := by
  have h2r : 0 ≤ 2 * r := by positivity
  obtain ⟨y₀, hy₀E, hx₀y₀⟩ : ∃ y₀ ∈ E, dist x₀ y₀ ≤ 2 * r := by
    simpa [cthickening_eq_setOf_exists_dist_le hE h2r] using hx₀.2
  obtain ⟨y₁, hy₁E, hx₁y₁⟩ : ∃ y₁ ∈ E, dist x₁ y₁ ≤ 2 * r := by
    simpa [cthickening_eq_setOf_exists_dist_le hE h2r] using hx₁.2
  let hjoin := hE_path.joinedIn y₁ hy₁E y₀ hy₀E; let α : Path y₁ y₀ := hjoin.somePath
  have hα_mem : ∀ u : I, α u ∈ E := JoinedIn.somePath_mem hjoin
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous α.continuous) r hr
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := max M 2; have hN2 : 2 ≤ N := le_max_right M 2; have hN_pos : (0 : ℝ) < N := by
    positivity
  have hinv_lt : 1 / (N : ℝ) < δ := (div_lt_iff₀ hN_pos).mpr
    ((div_lt_iff₀ hδ_pos).mp (hM.trans_le (Nat.cast_le.mpr (le_max_left M 2))) |>.trans_eq
      (mul_comm _ _))
  let t : ℕ → I := fun j ↦ projIcc 0 1 zero_le_one (((j - 1 : ℕ) : ℝ) / N)
  let y : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ α (t j)
  have hy_mem : ∀ j, y j ∈ E := fun j ↦ hα_mem (t j)
  have hy1 : y 1 = y₁ := by change α (projIcc 0 1 zero_le_one (((1 - 1 : ℕ) : ℝ) / N)) = y₁; simp
  have hyN1 : y (N + 1) = y₀ := by
    have htN1 : t (N + 1) = (1 : I) := by
      dsimp [t]; rw [div_self hN_pos.ne']; exact projIcc_right zero_le_one
    dsimp [y]; rw [htN1, α.target]
  have hy_step : ∀ j ∈ Finset.Icc 1 N, dist (y j) (y (j + 1)) ≤ r := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjN⟩
    have hj_sub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hj1
    have h0a : ((j - 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
        (div_le_one hN_pos).mpr (Nat.cast_le.mpr ((Nat.sub_le j 1).trans hjN))⟩
    have h0b : ((j : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hjN)⟩
    have hdt : dist (t j) (t (j + 1)) = 1 / (N : ℝ) := by
      dsimp [t]; rw [Subtype.dist_eq, projIcc_of_mem zero_le_one h0a,
        projIcc_of_mem zero_le_one h0b, Real.dist_eq]
      change |(((j - 1 : ℕ) : ℝ) / N) - ((j : ℝ) / N)| = 1 / (N : ℝ)
      rw [hj_sub, show ((j : ℝ) - 1) / N - (j : ℝ) / N = -(1 / (N : ℝ)) by ring,
        abs_neg, abs_of_pos (div_pos one_pos hN_pos)]
    exact (hδ (hdt.trans_lt hinv_lt)).le
  choose z hzΓ hyz using fun j : ℕ ↦ (by
    have hmem := hcov (hy_mem j); rwa [cthickening_eq_setOf_exists_dist_le hΓ hr.le] at hmem :
    ∃ z ∈ Γ, dist (y j) z ≤ r)
  let x : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦
    if j = 0 then x₀ else if j = 1 then x₁ else if j = N + 1 then x₀ else z j
  have hxN1_eq : x (N + 1) = x₀ := by dsimp [x]; split_ifs <;> first | rfl | omega
  have hxi_eq : ∀ i, 2 ≤ i → i ≤ N → x i = z i := fun i _ _ ↦ by
    dsimp [x]; split_ifs <;> first | rfl | omega
  refine ⟨N, x, hN2, by simp [x], by simp [x], hxN1_eq, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rcases Finset.mem_Icc.mp hi with ⟨hi2, hiN⟩; rw [hxi_eq i hi2 hiN]
    exact ⟨hzΓ i, mem_cthickening_of_dist_le (z i) (y i) (2 * r) E (hy_mem i)
      (by linarith [hyz i, dist_comm (z i) (y i)])⟩
  · rcases Finset.mem_Icc.mp hj with ⟨hj1, hjN⟩; have hstep := hy_step j hj
    by_cases hjeq1 : j = 1
    · subst hjeq1; rw [show x 1 = x₁ by simp [x], hxi_eq 2 le_rfl hN2]
      have htri := dist_triangle4 x₁ (y 1) (y 2) (z 2); rw [hy1] at htri hstep; linarith [hyz 2]
    · have hxj : x j = z j := hxi_eq j (by omega) hjN
      by_cases hjeqN : j = N
      · rw [hjeqN] at hxj hstep ⊢; rw [hxj, hxN1_eq]
        have htri := dist_triangle4 (z N) (y N) (y (N + 1)) x₀
        rw [hyN1] at htri hstep; rw [dist_comm (z N) (y N), dist_comm y₀ x₀] at htri
        linarith [hyz N]
      · rw [hxj, hxi_eq (j + 1) (by omega) (by omega)]
        have htri := dist_triangle4 (z j) (y j) (y (j + 1)) (z (j + 1))
        rw [dist_comm (z j) (y j)] at htri; linarith [hyz j, hyz (j + 1)]

/-- Chain construction for `r`-neighborhood minimizers: if `E ⊆ ℝⁿ` is compact and path-connected,
`0 < r`, `Γ` is an `r`-maximum distance minimizer of `Metric.cthickening r E`, and
`x₀, x₁ ∈ Γ ∩ Metric.cthickening (2 * r) E`, then there exists a finite chain `x₂, ..., x_N` in
`Γ ∩ Metric.cthickening (2 * r) E` (`2 ≤ N`) with `dist (x j) (x (j + 1)) ≤ 4 * r` for
`1 ≤ j ≤ N` where `x 1 = x₁` and `x (N + 1) = x₀`. -/
theorem exists_chain_of_isMaxDistMinimizer_cthickening {n : ℕ}
    {E Γ : Set (EuclideanSpace ℝ (Fin n))} (hE : IsCompact E) (hE_path : IsPathConnected E)
    {r : ℝ} (hr : 0 < r) (hΓ : IsMaxDistMinimizer (Metric.cthickening r E) r Γ)
    {x₀ x₁ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Γ ∩ Metric.cthickening (2 * r) E)
    (hx₁ : x₁ ∈ Γ ∩ Metric.cthickening (2 * r) E) :
    ∃ (N : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)),
      2 ≤ N ∧ x 0 = x₀ ∧ x 1 = x₁ ∧ x (N + 1) = x₀ ∧
      (∀ i ∈ Finset.Icc 2 N, x i ∈ Γ ∩ Metric.cthickening (2 * r) E) ∧
      ∀ j ∈ Finset.Icc 1 N, dist (x j) (x (j + 1)) ≤ 4 * r :=
  exists_chain_of_subset_cthickening hE hE_path hΓ.isRectifiableCurve.isCompact hr
    ((self_subset_cthickening E).trans hΓ.subset_cthickening) hx₀ hx₁

/-- Chain construction for un-thickened `r`-maximum distance minimizers `IsMaxDistMinimizer E r Γ`
of a compact path-connected set `E ⊆ ℝⁿ`. -/
theorem exists_chain_of_isMaxDistMinimizer {n : ℕ}
    {E Γ : Set (EuclideanSpace ℝ (Fin n))} (hE : IsCompact E) (hE_path : IsPathConnected E)
    {r : ℝ} (hr : 0 < r) (hΓ : IsMaxDistMinimizer E r Γ)
    {x₀ x₁ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Γ ∩ Metric.cthickening (2 * r) E)
    (hx₁ : x₁ ∈ Γ ∩ Metric.cthickening (2 * r) E) :
    ∃ (N : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)),
      2 ≤ N ∧ x 0 = x₀ ∧ x 1 = x₁ ∧ x (N + 1) = x₀ ∧
      (∀ i ∈ Finset.Icc 2 N, x i ∈ Γ ∩ Metric.cthickening (2 * r) E) ∧
      ∀ j ∈ Finset.Icc 1 N, dist (x j) (x (j + 1)) ≤ 4 * r :=
  exists_chain_of_subset_cthickening hE hE_path hΓ.isRectifiableCurve.isCompact hr
    hΓ.subset_cthickening hx₀ hx₁

/-! ### Rectifiable trees and canonical unique simple arcs -/

/-- A subset `Γ ⊆ ℝⁿ` is a rectifiable tree (acyclic continuum of finite length) if it is a
rectifiable curve containing no topological Jordan curve `J ⊆ Γ`. -/
def IsRectifiableTree {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsRectifiableCurve Γ ∧ ∀ J, J ⊆ Γ → ¬ TauCeti.IsJordanCurve J

/-- Definitional unfolding of `IsRectifiableTree`. -/
theorem isRectifiableTree_def {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n))) :
    IsRectifiableTree Γ = (IsRectifiableCurve Γ ∧ ∀ J, J ⊆ Γ → ¬ TauCeti.IsJordanCurve J) := by rfl

@[simp, grind =]
theorem isRectifiableTree_iff {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))} :
    IsRectifiableTree Γ ↔ IsRectifiableCurve Γ ∧ ∀ J, J ⊆ Γ → ¬ TauCeti.IsJordanCurve J := by rfl

/-- The canonical simple arc in `Γ ⊆ ℝⁿ` between `x` and `y`: the trace `Set.range α` when an
injective path `α : Path x y` in `Γ` exists, `{x}` when `x = y ∈ Γ`, and `∅` otherwise. On a
rectifiable tree `Γ`, this coincides with the unique simple arc in `Γ` joining `x` and `y`. -/
noncomputable def treeArc {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  @dite _ (∃ α : Path x y, Injective α ∧ range α ⊆ Γ) (Classical.propDecidable _)
    (fun h ↦ range h.choose)
    (fun _ ↦ @ite _ (x = y ∧ x ∈ Γ) (Classical.propDecidable _) {x} ∅)

/-- Definitional unfolding of `treeArc`. -/
theorem treeArc_def {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) :
    treeArc Γ x y = @dite _ (∃ α : Path x y, Injective α ∧ range α ⊆ Γ) (Classical.propDecidable _)
      (fun h ↦ range h.choose)
      (fun _ ↦ @ite _ (x = y ∧ x ∈ Γ) (Classical.propDecidable _) {x} ∅) := by rfl

namespace IsRectifiableTree

section
variable {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))}

theorem isRectifiableCurve (h : IsRectifiableTree Γ) : IsRectifiableCurve Γ := h.1
theorem not_isJordanCurve (h : IsRectifiableTree Γ) {J : Set (EuclideanSpace ℝ (Fin n))}
    (hJ : J ⊆ Γ) : ¬ TauCeti.IsJordanCurve J := h.2 J hJ
theorem nonempty (h : IsRectifiableTree Γ) : Γ.Nonempty := h.1.nonempty
theorem isCompact (h : IsRectifiableTree Γ) : IsCompact Γ := h.1.isCompact
theorem isConnected (h : IsRectifiableTree Γ) : IsConnected Γ := h.1.isConnected
theorem isPreconnected (h : IsRectifiableTree Γ) : IsPreconnected Γ := h.1.isPreconnected
theorem isClosed (h : IsRectifiableTree Γ) : IsClosed Γ := h.1.isClosed
theorem isBounded (h : IsRectifiableTree Γ) : IsBounded Γ := h.1.isBounded
theorem hausdorffMeasure_lt_top (h : IsRectifiableTree Γ) : μH[1] Γ < ⊤ :=
  h.1.hausdorffMeasure_lt_top
theorem hausdorffMeasure_ne_top (h : IsRectifiableTree Γ) : μH[1] Γ ≠ ⊤ :=
  h.1.hausdorffMeasure_ne_top
theorem isPathConnected (h : IsRectifiableTree Γ) : IsPathConnected Γ := h.1.isPathConnected
theorem locallyConnectedSpace (h : IsRectifiableTree Γ) : LocallyConnectedSpace Γ :=
  h.1.locallyConnectedSpace

/-- Any two distinct points `x, y ∈ Γ` of a rectifiable tree are joined by an injective continuous
path in `Γ`. -/
theorem exists_injective_path (h : IsRectifiableTree Γ) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Γ) (hy : y ∈ Γ) (hxy : x ≠ y) :
    ∃ α : Path x y, Injective α ∧ range α ⊆ Γ :=
  h.isPathConnected.exists_injective_path hx hy hxy

/-- Uniqueness of simple arcs in a rectifiable tree: any two injective paths `α₁, α₂ : Path x y`
contained in `Γ` have identical range. -/
theorem range_eq_of_injective_path (h : IsRectifiableTree Γ) {x y : EuclideanSpace ℝ (Fin n)}
    {α₁ α₂ : Path x y} (h₁ : Injective α₁) (h₂ : Injective α₂) (hΓ₁ : range α₁ ⊆ Γ)
    (hΓ₂ : range α₂ ⊆ Γ) : range α₁ = range α₂ :=
  Path.range_eq_of_no_isJordanCurve h.2 h₁ h₂ hΓ₁ hΓ₂

/-- For any injective path `α : Path x y` contained in a rectifiable tree `Γ`,
`range α = treeArc Γ x y`. -/
theorem range_eq_treeArc (h : IsRectifiableTree Γ) {x y : EuclideanSpace ℝ (Fin n)}
    {α : Path x y} (hα : Injective α) (hαΓ : range α ⊆ Γ) : range α = treeArc Γ x y := by
  have hex : ∃ β : Path x y, Injective β ∧ range β ⊆ Γ := ⟨α, hα, hαΓ⟩
  rw [treeArc_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact h.range_eq_of_injective_path hα hex.choose_spec.1 hαΓ hex.choose_spec.2

/-- For distinct `x, y ∈ Γ` on a rectifiable tree, `treeArc Γ x y` is the trace of an injective
path `α : Path x y` in `Γ`. -/
theorem exists_injective_path_treeArc (h : IsRectifiableTree Γ) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Γ) (hy : y ∈ Γ) (hxy : x ≠ y) :
    ∃ α : Path x y, Injective α ∧ range α ⊆ Γ ∧ treeArc Γ x y = range α := by
  obtain ⟨α, hα, hαΓ⟩ := h.exists_injective_path hx hy hxy
  exact ⟨α, hα, hαΓ, (h.range_eq_treeArc hα hαΓ).symm⟩

/-- At a single point `x ∈ Γ`, `treeArc Γ x x = {x}`. -/
theorem treeArc_self {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Γ) : treeArc Γ x x = {x} := by
  have hno : ¬ ∃ α : Path x x, Injective α ∧ range α ⊆ Γ := fun ⟨α, hα, _⟩ ↦
    zero_ne_one (congrArg Subtype.val (hα (α.source.trans α.target.symm)))
  rw [treeArc_def, dite_eq_right_of_eq_false (eq_false hno)]; simp [hx]

/-- Symmetry of `treeArc` on a rectifiable tree: `treeArc Γ x y = treeArc Γ y x`. -/
theorem treeArc_comm (h : IsRectifiableTree Γ) (x y : EuclideanSpace ℝ (Fin n)) :
    treeArc Γ x y = treeArc Γ y x := by
  by_cases hex : ∃ α : Path x y, Injective α ∧ range α ⊆ Γ
  · obtain ⟨α, hα, hαΓ⟩ := hex
    have hsymm_inj : Injective α.symm := fun s t hst ↦ by simpa using congrArg σ (hα hst)
    have hsymm_sub : range α.symm ⊆ Γ := by rwa [α.symm_range]
    rw [← h.range_eq_treeArc hα hαΓ, ← h.range_eq_treeArc hsymm_inj hsymm_sub, α.symm_range]
  · have hex' : ¬ ∃ β : Path y x, Injective β ∧ range β ⊆ Γ := fun ⟨β, hβ, hβΓ⟩ ↦
      hex ⟨β.symm, fun s t hst ↦ by simpa using congrArg σ (hβ hst), by rwa [β.symm_range]⟩
    rw [treeArc_def, dite_eq_right_of_eq_false (eq_false hex),
      treeArc_def, dite_eq_right_of_eq_false (eq_false hex')]
    by_cases hxy : x = y ∧ x ∈ Γ
    · rcases hxy with ⟨rfl, hx⟩; simp [hx]
    · simp [hxy, show ¬ (y = x ∧ y ∈ Γ) from fun ⟨hyx, hy⟩ ↦ hxy ⟨hyx.symm, hyx ▸ hy⟩]

/-- For `x, y ∈ Γ`, `treeArc Γ x y ⊆ Γ`. -/
theorem treeArc_subset (h : IsRectifiableTree Γ) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Γ) (hy : y ∈ Γ) : treeArc Γ x y ⊆ Γ := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [treeArc_self hx]; exact singleton_subset_iff.mpr hx
  · obtain ⟨α, -, hαΓ, heq⟩ := h.exists_injective_path_treeArc hx hy hxy; exact heq ▸ hαΓ

/-- For `x, y ∈ Γ`, `x ∈ treeArc Γ x y`. -/
theorem left_mem_treeArc (h : IsRectifiableTree Γ) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Γ) (hy : y ∈ Γ) : x ∈ treeArc Γ x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [treeArc_self hx]
  · obtain ⟨α, -, -, heq⟩ := h.exists_injective_path_treeArc hx hy hxy
    exact heq ▸ α.source_mem_range

/-- For `x, y ∈ Γ`, `y ∈ treeArc Γ x y`. -/
theorem right_mem_treeArc (h : IsRectifiableTree Γ) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Γ) (hy : y ∈ Γ) : y ∈ treeArc Γ x y :=
  h.treeArc_comm x y ▸ h.left_mem_treeArc hy hx

/-- For `x, y ∈ Γ`, `treeArc Γ x y` is itself a rectifiable curve (and a rectifiable tree). -/
theorem isRectifiableTree_treeArc (h : IsRectifiableTree Γ) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Γ) (hy : y ∈ Γ) : IsRectifiableTree (treeArc Γ x y) := by
  have hsub := h.treeArc_subset hx hy
  refine ⟨?_, fun J hJ ↦ h.not_isJordanCurve (hJ.trans hsub)⟩
  rcases eq_or_ne x y with rfl | hxy
  · rw [treeArc_self hx]; exact isRectifiableCurve_singleton x
  · obtain ⟨α, -, _, heq⟩ := h.exists_injective_path_treeArc hx hy hxy
    exact isRectifiableCurve_iff.mpr ⟨heq ▸ ⟨x, α.source_mem_range⟩,
      heq ▸ isCompact_range α.continuous,
      heq ▸ (image_univ ▸ isConnected_univ.image α α.continuous.continuousOn),
      (measure_mono hsub).trans_lt h.hausdorffMeasure_lt_top⟩

theorem isRectifiableCurve_treeArc (h : IsRectifiableTree Γ) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Γ) (hy : y ∈ Γ) : IsRectifiableCurve (treeArc Γ x y) :=
  (h.isRectifiableTree_treeArc hx hy).isRectifiableCurve

theorem isCompact_treeArc (h : IsRectifiableTree Γ) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Γ) (hy : y ∈ Γ) : IsCompact (treeArc Γ x y) :=
  (h.isRectifiableCurve_treeArc hx hy).isCompact

theorem isConnected_treeArc (h : IsRectifiableTree Γ) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Γ) (hy : y ∈ Γ) : IsConnected (treeArc Γ x y) :=
  (h.isRectifiableCurve_treeArc hx hy).isConnected

end
end IsRectifiableTree

/-! ### Low-dimensional acyclicity (`n ≤ 1`) and segment/singleton trees -/

private theorem not_isJordanCurve_real_set (C : Set ℝ) : ¬ TauCeti.IsJordanCurve C := fun hC ↦ by
  obtain ⟨a, haC, ha_le⟩ := hC.isCompact.exists_isLeast hC.nonempty
  obtain ⟨b, hbC, hb_ge⟩ := hC.isCompact.exists_isGreatest hC.nonempty
  have hab : a < b := lt_of_le_of_ne (ha_le hbC) fun heq ↦ hC.not_subsingleton fun x hx y hy ↦
    (le_antisymm ((hb_ge hx).trans_eq heq.symm) (ha_le hx)).trans
      (le_antisymm ((hb_ge hy).trans_eq heq.symm) (ha_le hy)).symm
  have hd_pos : 0 < b - a := sub_pos.mpr hab
  let e : ℝ ≃ₜ ℝ :=
    { toFun := fun x ↦ (x - a) / (b - a), invFun := fun y ↦ y * (b - a) + a
      left_inv := fun x ↦ by have := hd_pos.ne'; field_simp; ring
      right_inv := fun y ↦ by have := hd_pos.ne'; field_simp; ring
      continuous_toFun := (continuous_id.sub continuous_const).div_const _
      continuous_invFun := (continuous_id.mul continuous_const).add continuous_const }
  have hsub : e '' C ⊆ Icc 0 1 := fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸
    ⟨div_nonneg (sub_nonneg.mpr (ha_le hx)) hd_pos.le,
      (div_le_one hd_pos).mpr (sub_le_sub_right (hb_ge hx) a)⟩
  exact Path.no_isJordanCurve_Icc_and_unique_arc_real.1 (e '' C) hsub (hC.image_homeomorph e)

/-- In `EuclideanSpace ℝ (Fin n)` with `n ≤ 1`, no topological Jordan curve exists. -/
theorem not_isJordanCurve_of_le_one {n : ℕ} (hn : n ≤ 1) (J : Set (EuclideanSpace ℝ (Fin n))) :
    ¬ TauCeti.IsJordanCurve J := fun hJ ↦ by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact hJ.not_subsingleton fun x _ y _ ↦ Subsingleton.elim x y
  · let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
      ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph).trans (Homeomorph.funUnique (Fin 1) ℝ)
    exact not_isJordanCurve_real_set (e '' J) (hJ.image_homeomorph e)

/-- Every rectifiable curve in `EuclideanSpace ℝ (Fin n)` for `n ≤ 1` is a rectifiable tree. -/
theorem IsRectifiableCurve.isRectifiableTree_of_le_one {n : ℕ} (hn : n ≤ 1)
    {Γ : Set (EuclideanSpace ℝ (Fin n))} (hΓ : IsRectifiableCurve Γ) : IsRectifiableTree Γ :=
  ⟨hΓ, fun J _ ↦ not_isJordanCurve_of_le_one hn J⟩

/-- Every singleton `{x}` in `ℝⁿ` is a rectifiable tree. -/
theorem isRectifiableTree_singleton {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    IsRectifiableTree ({x} : Set (EuclideanSpace ℝ (Fin n))) :=
  ⟨isRectifiableCurve_singleton x, fun _ hJ hJ_jord ↦
    hJ_jord.not_subsingleton (subsingleton_singleton.anti hJ)⟩

/-- Every closed line segment `segment ℝ a b` in `ℝⁿ` is a rectifiable tree. -/
theorem isRectifiableTree_segment {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    IsRectifiableTree (segment ℝ a b) := by
  refine ⟨isRectifiableCurve_segment a b, fun J hJ hJ_jord ↦ ?_⟩
  rcases eq_or_ne a b with rfl | hab
  · rw [segment_same] at hJ; exact hJ_jord.not_subsingleton (subsingleton_singleton.anti hJ)
  · have hd_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪z - a, ‖b - a‖⁻¹ • (b - a)⟫
    have hf_inj : InjOn f (segment ℝ a b) := by
      rintro x ⟨s₁, t₁, _, _, hst₁, rfl⟩ y ⟨s₂, t₂, _, _, hst₂, rfl⟩ hxy
      have hcalc : ∀ s t : ℝ, s + t = 1 → f (s • a + t • b) = t * ‖b - a‖ := fun s t hst ↦ by
        have hdiff : (s • a + t • b) - a = t • (b - a) := by
          rw [show s = 1 - t by linarith, sub_smul, one_smul, smul_sub]; abel
        dsimp [f]; rw [hdiff, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq]; field_simp [hd_pos.ne']
      have ht_eq : t₁ = t₂ := mul_right_cancel₀ hd_pos.ne'
        ((hcalc s₁ t₁ hst₁).symm.trans (hxy.trans (hcalc s₂ t₂ hst₂)))
      rw [show s₁ = s₂ by linarith, ht_eq]
    exact not_isJordanCurve_real_set (f '' J)
      (hJ_jord.image ((continuous_id.sub continuous_const).inner continuous_const).continuousOn
        (hf_inj.mono hJ))

/-! ### Positivity of directed excess for `r`-neighborhoods in dimension `n ≥ 2` -/

/-- In `EuclideanSpace ℝ (Fin n)` with `2 ≤ n`, for any nonempty compact set `E`, `0 < r`, and any
rectifiable curve `Γ`, the closed `r`-neighborhood `Metric.cthickening r E` has strictly positive
directed Hausdorff excess `0 < Metric.directedHausdorffDist (Metric.cthickening r E) Γ` over `Γ`
(since `Metric.cthickening r E` contains an `n`-dimensional closed `r`-ball of infinite
`1`-dimensional Hausdorff measure). -/
theorem directedHausdorffDist_cthickening_pos_of_isRectifiableCurve {n : ℕ} (hn : 2 ≤ n)
    {E Γ : Set (EuclideanSpace ℝ (Fin n))} (hE_ne : E.Nonempty) (hE : IsCompact E)
    {r : ℝ} (hr : 0 < r) (hΓ : IsRectifiableCurve Γ) :
    0 < Metric.directedHausdorffDist (Metric.cthickening r E) Γ := by
  by_contra hnot
  have hzero : Metric.directedHausdorffDist (Metric.cthickening r E) Γ = 0 :=
    le_antisymm (not_lt.mp hnot) Metric.directedHausdorffDist_nonneg
  have hcomp_cth : IsCompact (Metric.cthickening r E) :=
    hE.isBounded.cthickening.isCompact_closure.of_isClosed_subset isClosed_cthickening
      subset_closure
  have hsub_Γ : Metric.cthickening r E ⊆ Γ :=
    (Metric.directedHausdorffDist_eq_zero_iff_subset hcomp_cth hΓ.isClosed hΓ.nonempty).mp hzero
  obtain ⟨x₀, hx₀E⟩ := hE_ne
  have hball_sub : Metric.closedBall x₀ r ⊆ Γ := (closedBall_subset_cthickening hx₀E r).trans hsub_Γ
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let bE := EuclideanSpace.basisFun (Fin n) ℝ
  let e₀ : EuclideanSpace ℝ (Fin n) := bE i₀; let e₁ : EuclideanSpace ℝ (Fin n) := bE i₁
  have he₀_norm : ‖e₀‖ = 1 := bE.orthonormal.1 i₀; have he₁_norm : ‖e₁‖ = 1 := bE.orthonormal.1 i₁
  have he₀₁_ortho : ⟪e₀, e₁⟫ = 0 := bE.orthonormal.2 hi01
  have he₁₁_inner : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
  have hr2 : 0 < r / 2 := half_pos hr
  obtain ⟨m, hm⟩ := exists_nat_gt ((μH[1] Γ).toReal / (r / 2))
  let M : ℕ := m + 1; have hM_pos : (0 : ℝ) < M := by positivity
  let y_val : ℕ → ℝ := fun k ↦ ((k : ℝ) / M) * (r / 2)
  let f : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun k t ↦ x₀ + t • e₀ + (y_val k) • e₁
  let S : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ f k '' Icc 0 (r / 2)
  have hf_isom : ∀ k, Isometry (f k) := fun k ↦ Isometry.of_dist_eq fun s t ↦ by
    rw [dist_eq_norm, show f k s - f k t = (s - t) • e₀ by dsimp [f]; rw [sub_smul]; abel,
      norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, ← Real.dist_eq]
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    (isCompact_Icc.image (hf_isom k).continuous).isClosed.measurableSet
  have hS_haus : ∀ k, μH[1] (S k) = ENNReal.ofReal (r / 2) := fun k ↦ by
    rw [(hf_isom k).hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real, Real.volume_Icc, sub_zero]
  have hS_sub : ∀ k ∈ Finset.range M, S k ⊆ Γ := by
    rintro k hk _ ⟨t, ⟨ht0, htr⟩, rfl⟩; refine hball_sub (mem_closedBall.mpr ?_)
    have hk_le : (k : ℝ) ≤ M := Nat.cast_le.mpr (Finset.mem_range.mp hk).le
    have hy0 : 0 ≤ y_val k := mul_nonneg (div_nonneg (Nat.cast_nonneg _) hM_pos.le) hr2.le
    have hyr : y_val k ≤ r / 2 := mul_le_of_le_one_left hr2.le ((div_le_one hM_pos).mpr hk_le)
    rw [dist_eq_norm, show f k t - x₀ = t • e₀ + (y_val k) • e₁ by dsimp [f]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, he₀_norm, he₁_norm, mul_one, mul_one,
      Real.norm_of_nonneg ht0, Real.norm_of_nonneg hy0]; linarith
  have hS_disj : (Finset.range M : Set ℕ).PairwiseDisjoint S := by
    intro k₁ _ k₂ _ hk12; rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨t₁, _, rfl⟩ ⟨t₂, _, heq⟩
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪v, e₁⟫) heq
    simp only [f, inner_add_left, real_inner_smul_left, he₀₁_ortho, he₁₁_inner,
      mul_zero, add_zero, mul_one] at hcoord
    have hdiv : (k₁ : ℝ) / M = (k₂ : ℝ) / M :=
      mul_right_cancel₀ hr2.ne' (show y_val k₁ = y_val k₂ by linarith)
    exact hk12 (Nat.cast_injective ((div_left_inj₀ hM_pos.ne').mp hdiv))
  have hsum_le : (M : ℝ≥0∞) * ENNReal.ofReal (r / 2) ≤ μH[1] Γ :=
    calc (M : ℝ≥0∞) * ENNReal.ofReal (r / 2)
        = ∑ _k ∈ Finset.range M, ENNReal.ofReal (r / 2) := by simp
      _ = ∑ k ∈ Finset.range M, μH[1] (S k) := Finset.sum_congr rfl fun k _ ↦ (hS_haus k).symm
      _ = μH[1] (⋃ k ∈ Finset.range M, S k) :=
          (measure_biUnion_finset hS_disj fun k _ ↦ hS_meas k).symm
      _ ≤ μH[1] Γ := measure_mono (iUnion₂_subset hS_sub)
  have hreal : (M : ℝ) * (r / 2) ≤ (μH[1] Γ).toReal := by
    have h1 := ENNReal.toReal_mono hΓ.hausdorffMeasure_ne_top hsum_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hr2.le] at h1
  have hm' : (μH[1] Γ).toReal < (m : ℝ) * (r / 2) := (div_lt_iff₀ hr2).mp hm
  linarith [mul_lt_mul_of_pos_right (show (m : ℝ) < M by exact_mod_cast Nat.lt_succ_self m) hr2]

/-! ### Helper lemmas for the No-Loops Theorem in dimension `n ≥ 2` -/

private lemma lipschitzWith_projIcc_zero_one : LipschitzWith 1 (projIcc (0 : ℝ) 1 zero_le_one) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, coe_projIcc, coe_projIcc]
    simpa using (((LipschitzWith.const 1).min LipschitzWith.id).const_max (0 : ℝ)).dist_le_mul x y

/-- Constant-speed Lipschitz parameterization of half of a Jordan curve `J` of finite `μH[1]`,
such that removing any open subarc `γ '' Ioo a b` (`0 < a < b < 1`) leaves a compact connected
complement in `J`. -/
private lemma jordan_semicircle_lipschitz_param {n : ℕ} {J : Set (EuclideanSpace ℝ (Fin n))}
    (hJ : TauCeti.IsJordanCurve J) (hJ_fin : μH[1] J ≠ ⊤) :
    ∃ (L_c : ℝ≥0) (γ : ℝ → EuclideanSpace ℝ (Fin n)),
      LipschitzWith L_c γ ∧ InjOn γ (Icc 0 1) ∧ γ 0 ≠ γ 1 ∧ γ '' Icc 0 1 ⊆ J ∧
      ∀ ⦃a b : ℝ⦄, 0 < a → a < b → b < 1 →
        IsCompact (J \ (γ '' Ioo a b)) ∧ IsConnected (J \ (γ '' Ioo a b)) ∧
        ∀ ⦃t : ℝ⦄, t ∈ Icc 0 1 → t ∉ Ioo a b → γ t ∈ J \ (γ '' Ioo a b) := by
  obtain ⟨φ, hφ_cont, hφ_closed, hφ_inj, hφ_img⟩ :=
    hJ.exists_continuous_injOn_Ico (zero_lt_two : (0 : ℝ) < 2)
  let α₀ : Path (φ 0) (φ 1) :=
    { toFun := fun t : I ↦ φ t, continuous_toFun := hφ_cont.comp continuous_subtype_val,
      source' := rfl, target' := rfl }
  have hα₀_inj : Injective α₀ := fun s t hst ↦ Subtype.ext <|
    hφ_inj ⟨s.2.1, s.2.2.trans_lt one_lt_two⟩ ⟨t.2.1, t.2.2.trans_lt one_lt_two⟩ hst
  have hα₀_sub : range α₀ ⊆ J := fun _ ⟨t, hxt⟩ ↦
    hxt ▸ hφ_img ▸ ⟨t.1, ⟨t.2.1, t.2.2.trans one_le_two⟩, rfl⟩
  have hbv : BoundedVariationOn α₀ univ :=
    (Path.boundedVariationOn_iff_hausdorffMeasure_range_lt_top hα₀_inj).mpr
      ((measure_mono hα₀_sub).trans_lt hJ_fin.lt_top)
  let c : Path (φ 0) (φ 1) := α₀.constantSpeed hbv; let ψ : I → I := α₀.normalizedArclength hbv
  have hψ0 : ψ 0 = 0 := α₀.normalizedArclength_zero hbv
  have hψ1 : ψ 1 = 1 := α₀.normalizedArclength_one hbv
  have hψ_surj : Surjective ψ := fun u ↦
    let ⟨s, _, hs⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1)
      (α₀.continuous_normalizedArclength hbv).continuousOn
      (by rw [hψ0, hψ1]; exact ⟨u.2.1, u.2.2⟩ : u ∈ Icc (ψ 0) (ψ 1)); ⟨s, hs⟩
  have hψ_strict : StrictMono ψ := (α₀.monotone_normalizedArclength hbv).strictMono_of_injective <|
    fun s t hst ↦ hα₀_inj <| by
      rw [← α₀.constantSpeed_normalizedArclength hbv s,
        ← α₀.constantSpeed_normalizedArclength hbv t]; exact congrArg c hst
  have hc_inj : Injective c := fun u₁ u₂ h12 ↦ by
    obtain ⟨s₁, rfl⟩ := hψ_surj u₁; obtain ⟨s₂, rfl⟩ := hψ_surj u₂
    rw [α₀.constantSpeed_normalizedArclength hbv, α₀.constantSpeed_normalizedArclength hbv] at h12
    rw [hα₀_inj h12]
  let L_c : ℝ≥0 := Real.toNNReal (eVariationOn α₀ univ).toReal
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := c ∘ projIcc 0 1 zero_le_one
  have hγ_lip : LipschitzWith L_c γ := by
    simpa [γ, L_c] using (α₀.lipschitzWith_constantSpeed hbv).comp lipschitzWith_projIcc_zero_one
  have hγ_inj : InjOn γ (Icc 0 1) := fun s hs t ht hst ↦ by
    have heq := hc_inj hst
    rwa [projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht, Subtype.mk_eq_mk] at heq
  have hγ_ne : γ 0 ≠ γ 1 := by
    dsimp [γ]; rw [projIcc_left zero_le_one, projIcc_right zero_le_one]; change c 0 ≠ c 1
    rw [c.source, c.target]
    exact fun h01 ↦ zero_ne_one (hφ_inj ⟨le_rfl, zero_lt_two⟩ ⟨zero_le_one, one_lt_two⟩ h01)
  have hγ_sub : γ '' Icc 0 1 ⊆ J := by
    rintro _ ⟨_, _, rfl⟩; exact hα₀_sub (α₀.range_constantSpeed hbv ▸ mem_range_self _)
  refine ⟨L_c, γ, hγ_lip, hγ_inj, hγ_ne, hγ_sub, fun a b ha hab hb1 ↦ ?_⟩
  let ua : I := ⟨a, ha.le, (hab.trans hb1).le⟩; let ub : I := ⟨b, (ha.trans hab).le, hb1.le⟩
  obtain ⟨sa, hsa⟩ := hψ_surj ua; obtain ⟨sb, hsb⟩ := hψ_surj ub
  have hsa_pos : (0 : ℝ) < sa := Subtype.coe_lt_coe.mpr <| hψ_strict.lt_iff_lt.mp
    (show ψ 0 < ψ sa by rw [hψ0, hsa]; exact Subtype.coe_lt_coe.mp ha)
  have hsab : (sa : ℝ) < sb := Subtype.coe_lt_coe.mpr <| hψ_strict.lt_iff_lt.mp
    (show ψ sa < ψ sb by rw [hsa, hsb]; exact Subtype.coe_lt_coe.mp hab)
  have hsb1 : (sb : ℝ) < 1 := Subtype.coe_lt_coe.mpr <| hψ_strict.lt_iff_lt.mp
    (show ψ sb < ψ 1 by rw [hsb, hψ1]; exact Subtype.coe_lt_coe.mp hb1)
  have himg_open : γ '' Ioo a b = φ '' Ioo (sa : ℝ) sb := by
    ext x; simp only [mem_image, mem_Ioo]; constructor
    · rintro ⟨t, ⟨hta, htb⟩, rfl⟩
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨(ha.trans hta).le, (htb.trans hb1).le⟩
      obtain ⟨s, hs⟩ := hψ_surj ⟨t, htI⟩
      refine ⟨s.1, ⟨Subtype.coe_lt_coe.mpr (hψ_strict.lt_iff_lt.mp
        (by rw [hsa, hs]; exact Subtype.coe_lt_coe.mp hta)),
        Subtype.coe_lt_coe.mpr (hψ_strict.lt_iff_lt.mp
          (by rw [hsb, hs]; exact Subtype.coe_lt_coe.mp htb))⟩, ?_⟩
      dsimp [γ]; rw [projIcc_of_mem zero_le_one htI, ← hs]
      exact (α₀.constantSpeed_normalizedArclength hbv s).symm
    · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
      let s : I := ⟨r, (hsa_pos.trans hr1).le, (hr2.trans hsb1).le⟩
      refine ⟨(ψ s : ℝ), ⟨(congrArg Subtype.val hsa).symm.trans_lt
        (Subtype.coe_lt_coe.mpr (hψ_strict (Subtype.coe_lt_coe.mp hr1))),
        (Subtype.coe_lt_coe.mpr (hψ_strict (Subtype.coe_lt_coe.mp hr2))).trans_eq
          (congrArg Subtype.val hsb)⟩, ?_⟩
      dsimp [γ]; rw [projIcc_of_mem zero_le_one (ψ s).2]
      exact α₀.constantSpeed_normalizedArclength hbv s
  have hdiff_eq : J \ (φ '' Ioo (sa : ℝ) sb) = (φ '' Icc 0 (sa : ℝ)) ∪ (φ '' Icc (sb : ℝ) 2) := by
    rw [← hφ_img]; ext y; simp only [Set.mem_sdiff, mem_image, mem_Icc, mem_Ioo, mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨t, ⟨ht0, ht2⟩, rfl⟩, hnot⟩; rcases le_or_gt t (sa : ℝ) with htsa | htsa
      · exact Or.inl ⟨t, ⟨ht0, htsa⟩, rfl⟩
      · rcases le_or_gt (sb : ℝ) t with hsbt | hsbt
        exacts [Or.inr ⟨t, ⟨hsbt, ht2⟩, rfl⟩, (hnot ⟨t, ⟨htsa, hsbt⟩, rfl⟩).elim]
    · have hnot_in : ∀ t : ℝ, (0 ≤ t ∧ t ≤ (sa : ℝ) ∨ (sb : ℝ) ≤ t ∧ t ≤ 2) →
          ¬ ∃ r : ℝ, ((sa : ℝ) < r ∧ r < (sb : ℝ)) ∧ φ r = φ t := by
        rintro t ht ⟨r, ⟨hr1, hr2⟩, hrt⟩
        have hr_Ico : r ∈ Ico (0 : ℝ) 2 :=
          ⟨(hsa_pos.trans hr1).le, hr2.trans (hsb1.trans one_lt_two)⟩
        rcases ht with ⟨ht0, htsa⟩ | ⟨hsbt, ht2⟩
        · linarith [hφ_inj hr_Ico ⟨ht0, htsa.trans_lt (hsab.trans (hsb1.trans one_lt_two))⟩ hrt]
        · rcases eq_or_lt_of_le ht2 with hteq2 | ht_lt2
          · rw [hteq2, ← hφ_closed] at hrt; linarith [hφ_inj hr_Ico ⟨le_rfl, zero_lt_two⟩ hrt]
          · linarith [hφ_inj hr_Ico ⟨(hsa_pos.trans (hsab.trans_le hsbt)).le, ht_lt2⟩ hrt]
      rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      exacts [⟨⟨t, ⟨ht.1, ht.2.trans (hsab.le.trans (hsb1.le.trans one_le_two))⟩, rfl⟩,
        hnot_in t (Or.inl ht)⟩,
        ⟨⟨t, ⟨hsa_pos.le.trans (hsab.le.trans ht.1), ht.2⟩, rfl⟩, hnot_in t (Or.inr ht)⟩]
  refine ⟨himg_open.symm ▸ hdiff_eq.symm ▸ (isCompact_Icc.image hφ_cont).union
    (isCompact_Icc.image hφ_cont), himg_open.symm ▸ hdiff_eq.symm ▸
    ((isConnected_Icc hsa_pos.le).image φ hφ_cont.continuousOn).union
      ⟨φ 0, ⟨0, ⟨le_rfl, hsa_pos.le⟩, rfl⟩, ⟨2, ⟨hsb1.le.trans one_le_two, le_rfl⟩, hφ_closed.symm⟩⟩
      ((isConnected_Icc (hsb1.le.trans one_le_two)).image φ hφ_cont.continuousOn),
    fun t ht htn ↦ ⟨hγ_sub ⟨t, ht, rfl⟩, fun ⟨u, hu, hut⟩ ↦
      htn (hγ_inj ⟨(ha.trans hu.1).le, (hu.2.trans hb1).le⟩ ht hut ▸ hu)⟩⟩

/-- Simultaneous Rademacher differentiability with nonzero derivative and zero right-interval
density of a finite atomic measure on `(0, 1)`. -/
private lemma exists_good_deriv_and_zero_density_point {n : ℕ} {L_c : ℝ≥0}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ_lip : LipschitzWith L_c γ) (hγ_ne : γ 0 ≠ γ 1)
    {ι : Type*} [Countable ι] (w : ι → ℝ≥0∞) (htsum : (∑' i : ι, w i) ≠ ⊤) (t_att : ι → ℝ) :
    ∃ (t₀ : ℝ) (v : EuclideanSpace ℝ (Fin n)) (m : ℝ → ℝ),
      t₀ ∈ Ioo (0 : ℝ) 1 ∧ v ≠ 0 ∧ HasDerivAt γ v t₀ ∧
      (∀ τ > 0, 0 ≤ m τ) ∧ Tendsto (fun τ ↦ m τ / τ) (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ > 0, ∀ i : ι, t_att i ∈ Ioo t₀ (t₀ + τ) → (w i).toReal ≤ m τ := by
  let D_pos : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | DifferentiableAt ℝ γ t ∧ deriv γ t ≠ 0}
  have hD_pos : volume D_pos ≠ 0 := fun hvol0 ↦ by
    have hae_zero : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → HasDerivAt γ 0 t := by
      filter_upwards [hγ_lip.ae_differentiableAt_real, compl_mem_ae_iff.mpr hvol0,
        compl_mem_ae_iff.mpr ((Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume)] with
        t hdiff hnotD hnot01 ht
      rw [uIcc_of_le zero_le_one] at ht
      have ht_Ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 fun h ↦ hnot01 (by simp [h.symm]),
        lt_of_le_of_ne ht.2 fun h ↦ hnot01 (by simp [h])⟩
      have hd0 : deriv γ t = 0 := by by_contra hne; exact hnotD ⟨ht_Ioo, hdiff, hne⟩
      simpa [hd0] using hdiff.hasDerivAt
    obtain ⟨c₀, hc₀⟩ := ((hγ_lip.lipschitzOnWith (s := uIcc 0 1)).absolutelyContinuousOnInterval
      |>.const_of_ae_hasDerivAt_zero hae_zero)
    exact hγ_ne ((hc₀ 0 left_mem_uIcc).trans (hc₀ 1 right_mem_uIcc).symm)
  let ρ : Measure ℝ := Measure.sum (fun i : ι ↦ w i • Measure.dirac (t_att i))
  have _ : IsFiniteMeasure ρ := ⟨(by simp [ρ, Measure.sum_apply _ MeasurableSet.univ] :
    ρ univ = ∑' i : ι, w i).trans_lt htsum.lt_top⟩
  have hρ_sing : ρ ⟂ₘ (volume : Measure ℝ) :=
    MutuallySingular.sum_left.mpr fun i ↦ MutuallySingular.smul (w i) <|
      MutuallySingular.mk (s := ({t_att i} : Set ℝ)ᶜ) (t := {t_att i})
        (by simp) (measure_singleton _) fun x _ ↦ by
          by_cases hx : x = t_att i; exacts [Or.inr hx, Or.inl hx]
  have hae_sing :=
    (Besicovitch.vitaliFamily (volume : Measure ℝ)).ae_eventually_measure_zero_of_singular hρ_sing
  obtain ⟨t₀, ht₀D, ht₀_sing⟩ : ∃ t₀ ∈ D_pos, Tendsto (fun a ↦ ρ a / volume a)
      ((Besicovitch.vitaliFamily (volume : Measure ℝ)).filterAt t₀) (𝓝 0) := by
    by_contra hno; push Not at hno
    exact hD_pos (measure_mono_null (s := D_pos)
      (t := {x | ¬ Tendsto (fun a ↦ ρ a / volume a)
        ((Besicovitch.vitaliFamily (volume : Measure ℝ)).filterAt x) (𝓝 0)})
      (fun x hx ↦ hno x hx) (ae_iff.mp hae_sing))
  have htend_cb := ht₀_sing.comp (Besicovitch.tendsto_filterAt (volume : Measure ℝ) t₀)
  have htend_real2 :
      Tendsto (fun τ ↦ 2 * (ρ (closedBall t₀ τ) / volume (closedBall t₀ τ)).toReal)
        (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun τ ↦ (ρ (closedBall t₀ τ) / volume (closedBall t₀ τ)).toReal)
        (𝓝[>] 0) (𝓝 0) :=
      ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_cb
    simpa using h0.const_mul 2
  let m : ℝ → ℝ := fun τ ↦ (ρ (Ioo t₀ (t₀ + τ))).toReal
  have hm_tend : Tendsto (fun τ ↦ m τ / τ) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun τ hτ ↦
      div_nonneg ENNReal.toReal_nonneg (mem_Ioi.mp hτ).le)
      (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun τ hτ ↦ ?_) htend_real2
    have hτ_pos : 0 < τ := mem_Ioi.mp hτ
    have hsub_cb : Ioo t₀ (t₀ + τ) ⊆ closedBall t₀ τ := fun s ⟨hs1, hs2⟩ ↦ by
      rw [mem_closedBall, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    rw [ENNReal.toReal_div, Real.volume_closedBall t₀ τ, ENNReal.toReal_ofReal (by positivity),
      show 2 * ((ρ (closedBall t₀ τ)).toReal / (2 * τ)) = (ρ (closedBall t₀ τ)).toReal / τ by ring]
    exact div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (measure_ne_top ρ _) (measure_mono hsub_cb)) hτ_pos.le
  refine ⟨t₀, deriv γ t₀, m, ht₀D.1, ht₀D.2.2, ht₀D.2.1.hasDerivAt,
    fun _ _ ↦ ENNReal.toReal_nonneg, hm_tend, fun τ _ i hi ↦ ?_⟩
  have heval : (w i • Measure.dirac (t_att i)) (Ioo t₀ (t₀ + τ)) = w i := by
    simp [Measure.dirac_apply' _ isOpen_Ioo.measurableSet, Set.indicator_of_mem hi]
  exact ENNReal.toReal_mono (measure_ne_top ρ _)
    (heval ▸ le_sum (fun j : ι ↦ w j • Measure.dirac (t_att j)) i (Ioo t₀ (t₀ + τ)))

/-- Orthonormal basis arms in `(ℝ ∙ e_tan)ᗮ` (`2 ≤ n`) giving coordinate alignment `≥ ‖w‖ / √d`. -/
private lemma exists_orthogonal_star_arms {n : ℕ} (hn : 2 ≤ n)
    {e_tan : EuclideanSpace ℝ (Fin n)} (he_norm : ‖e_tan‖ = 1) :
    ∃ (d : ℕ) (u : Fin d → EuclideanSpace ℝ (Fin n)),
      1 ≤ d ∧ (∀ i : Fin d, ‖u i‖ = 1 ∧ ⟪e_tan, u i⟫ = 0) ∧
      ∀ w : EuclideanSpace ℝ (Fin n), ⟪e_tan, w⟫ = 0 →
        ∃ (i : Fin d) (z_arm : EuclideanSpace ℝ (Fin n)),
          (z_arm = u i ∨ z_arm = -u i) ∧ ‖z_arm‖ = 1 ∧ ⟪e_tan, z_arm⟫ = 0 ∧
          ‖w‖ / Real.sqrt d ≤ ⟪w, z_arm⟫ := by
  have he_ne : e_tan ≠ 0 := fun h0 ↦ by simp [h0] at he_norm
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ e_tan)ᗮ
  have hdim_sum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e_tan)
  rw [finrank_span_singleton he_ne, finrank_euclideanSpace_fin] at hdim_sum
  let d : ℕ := finrank ℝ W; have hd_add : 1 + d = n := hdim_sum; have hd1 : 1 ≤ d := by omega
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let b : OrthonormalBasis (Fin d) ℝ W := stdOrthonormalBasis ℝ W
  let u : Fin d → EuclideanSpace ℝ (Fin n) := fun i ↦ (b i : EuclideanSpace ℝ (Fin n))
  have hu_prop : ∀ i : Fin d, ‖u i‖ = 1 ∧ ⟪e_tan, u i⟫ = 0 := fun i ↦
    ⟨b.orthonormal.1 i, Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).2⟩
  refine ⟨d, u, hd1, hu_prop, fun w hw ↦ ?_⟩
  let wW : W := ⟨w, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw⟩
  have hparseval : ∑ i : Fin d, ⟪w, u i⟫ ^ 2 = ‖w‖ ^ 2 := by
    have hsum := b.sum_inner_mul_inner wW wW
    rw [show ⟪wW, wW⟫ = ‖w‖ ^ 2 from real_inner_self_eq_norm_sq w] at hsum
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum
    change ⟪w, u i⟫ ^ 2 = ⟪w, u i⟫ * ⟪u i, w⟫; rw [real_inner_comm (u i) w, sq]
  obtain ⟨i, -, hi_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin d ↦ ⟪w, u j⟫ ^ 2) Finset.univ_nonempty
  have hsq_le : ‖w‖ ^ 2 ≤ (d : ℝ) * ⟪w, u i⟫ ^ 2 := hparseval ▸
    (Finset.sum_le_sum fun j _ ↦ hi_max j (Finset.mem_univ j)).trans_eq (by simp)
  have hd_pos : (0 : ℝ) < d := by positivity
  have habs_ge : ‖w‖ / Real.sqrt d ≤ |⟪w, u i⟫| := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hd_pos)]; have h1 := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg w), Real.sqrt_mul hd_pos.le, Real.sqrt_sq_eq_abs, mul_comm] at h1
  rcases le_or_gt 0 ⟪w, u i⟫ with hnonneg | hneg
  · exact ⟨i, u i, Or.inl rfl, (hu_prop i).1, (hu_prop i).2, abs_of_nonneg hnonneg ▸ habs_ge⟩
  · exact ⟨i, -u i, Or.inr rfl, by simp [(hu_prop i).1], by simp [(hu_prop i).2],
      by rwa [inner_neg_right, ← abs_of_neg hneg]⟩

private def orthoStar {n d : ℕ} (p : EuclideanSpace ℝ (Fin n))
    (u : Fin d → EuclideanSpace ℝ (Fin n)) (h : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ i : Fin d, (segment ℝ p (p + h • u i) ∪ segment ℝ p (p - h • u i))

private lemma star_union_isRectifiableCurve_and_measure_le {n d : ℕ}
    {Γ₀ : Set (EuclideanSpace ℝ (Fin n))} (hΓ₀ : IsRectifiableCurve Γ₀)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ Γ₀) {u : Fin d → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i : Fin d, ‖u i‖ = 1) {h : ℝ} (hh : 0 ≤ h) :
    IsRectifiableCurve (Γ₀ ∪ orthoStar p u h) ∧
      (∀ i : Fin d, p + h • u i ∈ orthoStar p u h ∧ p - h • u i ∈ orthoStar p u h) ∧
      (μH[1] (Γ₀ ∪ orthoStar p u h)).toReal ≤ (μH[1] Γ₀).toReal + 2 * (d : ℝ) * h := by
  classical
  have hmem_arms : ∀ i : Fin d, p + h • u i ∈ orthoStar p u h ∧ p - h • u i ∈ orthoStar p u h :=
    fun i ↦ ⟨mem_iUnion.mpr ⟨i, Or.inl (right_mem_segment ℝ p _)⟩,
      mem_iUnion.mpr ⟨i, Or.inr (right_mem_segment ℝ p _)⟩⟩
  let armPair : Fin d → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦
    segment ℝ p (p + h • u i) ∪ segment ℝ p (p - h • u i)
  have harm_curve : ∀ i : Fin d, IsRectifiableCurve (armPair i) := fun i ↦
    (isRectifiableCurve_segment p _).union (isRectifiableCurve_segment p _)
      ⟨p, left_mem_segment ℝ p _, left_mem_segment ℝ p _⟩
  have harm_meas : ∀ i : Fin d, μH[1] (armPair i) ≤ ENNReal.ofReal (2 * h) := fun i ↦ by
    have hd1 : edist p (p + h • u i) = ENNReal.ofReal h := by
      rw [edist_dist, dist_eq_norm, show p - (p + h • u i) = -(h • u i) by abel,
        norm_neg, norm_smul, hu i, mul_one, Real.norm_of_nonneg hh]
    have hd2 : edist p (p - h • u i) = ENNReal.ofReal h := by
      rw [edist_dist, dist_eq_norm, show p - (p - h • u i) = h • u i by abel,
        norm_smul, hu i, mul_one, Real.norm_of_nonneg hh]
    refine (measure_union_le _ _).trans ?_; rw [hausdorffMeasure_segment, hausdorffMeasure_segment,
      hd1, hd2, ← ENNReal.ofReal_add hh hh, two_mul]
  have hfin_step : ∀ S : Finset (Fin d), IsRectifiableCurve (Γ₀ ∪ ⋃ i ∈ S, armPair i) ∧
      μH[1] (Γ₀ ∪ ⋃ i ∈ S, armPair i) ≤ μH[1] Γ₀ + (S.card : ℝ≥0∞) * ENNReal.ofReal (2 * h) :=
    fun S ↦ by
      induction S using Finset.induction_on with
      | empty => exact ⟨by simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty,
          union_empty] using hΓ₀, by simp⟩
      | @insert a S haS ih =>
        rw [show (Γ₀ ∪ ⋃ i ∈ insert a S, armPair i) = (Γ₀ ∪ ⋃ i ∈ S, armPair i) ∪ armPair a by
          rw [Finset.set_biUnion_insert]; ac_rfl]
        refine ⟨ih.1.union (harm_curve a) ⟨p, Or.inl hp, Or.inl (left_mem_segment ℝ p _)⟩, ?_⟩
        refine (measure_union_le _ _).trans ((add_le_add ih.2 (harm_meas a)).trans_eq ?_)
        rw [Finset.card_insert_of_notMem haS, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
          add_assoc]
  have huniv : orthoStar p u h = ⋃ i ∈ (Finset.univ : Finset (Fin d)), armPair i := by
    ext z; simp [orthoStar, armPair]
  obtain ⟨hcurve, hmeas_le⟩ := hfin_step Finset.univ
  rw [← huniv] at hcurve hmeas_le; simp only [Finset.card_univ, Fintype.card_fin] at hmeas_le
  have hd_fin : (d : ℝ≥0∞) * ENNReal.ofReal (2 * h) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hΓ₀.hausdorffMeasure_ne_top, hd_fin⟩) hmeas_le
  rw [ENNReal.toReal_add hΓ₀.hausdorffMeasure_ne_top hd_fin, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hreal
  exact ⟨hcurve, hmem_arms, by linarith⟩

/-- Euclidean `r`-coverage check along the excised short arc using `{p₀, q_left, q_right}` and the
two endpoint orthogonal stars `orthoStar p₀ u h`, `orthoStar p₁ u h`. -/
private lemma exists_covering_point_in_cut_with_stars {n d : ℕ}
    {r L_τ h C_τ δ_e t_s : ℝ} (hr : 0 < r) (hL_pos : 0 < L_τ) (hh_pos : 0 < h)
    (hC_pos : 0 < C_τ) (hδ_e_pos : 0 < δ_e) (ht_s0 : 0 ≤ t_s) (ht_sL : t_s ≤ L_τ)
    (hL_le : L_τ ≤ r / 16) (hδ_e_L : δ_e ≤ L_τ / 16) (hδ_e_C : δ_e ≤ C_τ / (16 * r))
    (hquad_le : L_τ ^ 2 / 4 + h ^ 2 ≤ C_τ / 4) (hC_eq : C_τ = 2 * h * (r / 2 / Real.sqrt d))
    {e_tan : EuclideanSpace ℝ (Fin n)} (he_norm : ‖e_tan‖ = 1)
    {u : Fin d → EuclideanSpace ℝ (Fin n)} {p₀ p₁ q_left q_right y z : EuclideanSpace ℝ (Fin n)}
    (hu_arms : ∀ i : Fin d, p₀ + h • u i ∈ orthoStar p₀ u h ∧ p₀ - h • u i ∈ orthoStar p₀ u h)
    (hu_arms₁ : ∀ i : Fin d, p₁ + h • u i ∈ orthoStar p₁ u h ∧ p₁ - h • u i ∈ orthoStar p₁ u h)
    (hu_align : ∀ w : EuclideanSpace ℝ (Fin n), ⟪e_tan, w⟫ = 0 →
      ∃ (i : Fin d) (z_arm : EuclideanSpace ℝ (Fin n)),
        (z_arm = u i ∨ z_arm = -u i) ∧ ‖z_arm‖ = 1 ∧ ⟪e_tan, z_arm⟫ = 0 ∧
        ‖w‖ / Real.sqrt d ≤ ⟪w, z_arm⟫)
    (hyz : dist y z ≤ r) (hp₁ : ‖p₁ - p₀ - L_τ • e_tan‖ ≤ δ_e)
    (hq_left : ‖q_left - p₀ - (-L_τ) • e_tan‖ ≤ δ_e)
    (hq_right : ‖q_right - p₀ - (2 * L_τ) • e_tan‖ ≤ δ_e)
    (hz_rem : ‖(z - p₀) - t_s • e_tan‖ ≤ 2 * δ_e) :
    ∃ w_cov ∈ ({p₀, q_left, q_right} : Set (EuclideanSpace ℝ (Fin n))) ∪
        orthoStar p₀ u h ∪ orthoStar p₁ u h, dist y w_cov ≤ r := by
  have he_inner : ⟪e_tan, e_tan⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have hpyth : ∀ (β : ℝ) (w' : EuclideanSpace ℝ (Fin n)), ⟪e_tan, w'⟫ = 0 →
      ‖β • e_tan + w'‖ ^ 2 = β ^ 2 + ‖w'‖ ^ 2 := fun β w' hw' ↦ by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm e_tan w', he_inner, hw', real_inner_self_eq_norm_sq]; ring
  let α : ℝ := ⟪y - p₀, e_tan⟫; let w : EuclideanSpace ℝ (Fin n) := (y - p₀) - α • e_tan
  have hw_ortho : ⟪e_tan, w⟫ = 0 := by
    dsimp [w, α]
    rw [inner_sub_right, real_inner_smul_right, he_inner, mul_one, real_inner_comm, sub_self]
  have h_base : (α - t_s) ^ 2 + ‖w‖ ^ 2 ≤ (r + 2 * δ_e) ^ 2 := by
    have heq1 : (α - t_s) • e_tan + w = (y - z) + ((z - p₀) - t_s • e_tan) := by
      dsimp [w]; rw [sub_smul]; abel
    have hnorm_le : ‖(α - t_s) • e_tan + w‖ ≤ r + 2 * δ_e :=
      heq1 ▸ (norm_add_le _ _).trans (add_le_add (dist_eq_norm y z ▸ hyz) hz_rem)
    exact hpyth (α - t_s) w hw_ortho ▸ pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have h_rad_shift : (r + 2 * δ_e) ^ 2 - r * L_τ ≤ (r - L_τ / 4) ^ 2 := by
    have hdiff : (r + 2 * δ_e) ^ 2 - (r - L_τ / 4) ^ 2 =
        (2 * r + 2 * δ_e - L_τ / 4) * (2 * δ_e + L_τ / 4) := by ring
    have hmul : (2 * r + 2 * δ_e - L_τ / 4) * (2 * δ_e + L_τ / 4) ≤ (2 * r) * (3 * L_τ / 8) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    linarith [show (2 * r) * (3 * L_τ / 8) = (3 / 4) * (r * L_τ) by ring, mul_pos hr hL_pos]
  rcases le_or_gt ‖w‖ (r / 2) with hw_small | hw_large
  · by_cases hα_mid : |α| ≤ 3 * r / 4
    · refine ⟨p₀, Or.inl (Or.inl (by simp)), ?_⟩
      have hsq : ‖y - p₀‖ ^ 2 ≤ r ^ 2 := by
        rw [show y - p₀ = α • e_tan + w by dsimp [w]; abel, hpyth α w hw_ortho]
        have hα2 : α ^ 2 ≤ (3 * r / 4) ^ 2 := sq_abs α ▸ pow_le_pow_left₀ (abs_nonneg α) hα_mid 2
        have hw2 : ‖w‖ ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw_small 2
        linarith [show (3 * r / 4) ^ 2 + (r / 2) ^ 2 = (13 / 16) * r ^ 2 by ring, sq_nonneg r]
      exact dist_eq_norm y p₀ ▸ (abs_le_of_sq_le_sq' hsq hr.le).2
    · push Not at hα_mid
      rcases lt_trichotomy α 0 with hα_neg | hα0 | hα_pos
      · have hα_lt : α < -(3 * r / 4) := by rw [abs_of_neg hα_neg] at hα_mid; linarith
        refine ⟨q_left, Or.inl (Or.inl (by simp)), ?_⟩
        let q_l0 : EuclideanSpace ℝ (Fin n) := p₀ + (-L_τ) • e_tan
        have hyq : y - q_l0 = (α + L_τ) • e_tan + w := by
          dsimp [q_l0, w]; rw [add_smul, neg_smul]; abel
        have hprod : r * L_τ ≤ (α - t_s) ^ 2 - (α + L_τ) ^ 2 := by
          rw [show (α - t_s) ^ 2 - (α + L_τ) ^ 2 = (L_τ + t_s) * (-(2 * α + L_τ - t_s)) by ring,
            mul_comm r L_τ]
          exact mul_le_mul (by linarith) (by linarith) hr.le (by linarith)
        have hsq : ‖y - q_l0‖ ^ 2 ≤ (r - L_τ / 4) ^ 2 := by
          rw [hyq, hpyth (α + L_τ) w hw_ortho]; linarith
        have hnorm1 : ‖y - q_l0‖ ≤ r - L_τ / 4 := (abs_le_of_sq_le_sq' hsq (by linarith)).2
        rw [dist_eq_norm, show y - q_left = (y - q_l0) - (q_left - p₀ - (-L_τ) • e_tan) by
          dsimp [q_l0]; abel]
        exact (norm_sub_le _ _).trans (by linarith [hq_left])
      · rw [hα0, abs_zero] at hα_mid; linarith
      · have hα_gt : 3 * r / 4 < α := by rwa [abs_of_pos hα_pos] at hα_mid
        refine ⟨q_right, Or.inl (Or.inl (by simp)), ?_⟩
        let q_r0 : EuclideanSpace ℝ (Fin n) := p₀ + (2 * L_τ) • e_tan
        have hyq : y - q_r0 = (α - 2 * L_τ) • e_tan + w := by dsimp [q_r0, w]; rw [sub_smul]; abel
        have hprod : r * L_τ ≤ (α - t_s) ^ 2 - (α - 2 * L_τ) ^ 2 := by
          rw [show (α - t_s) ^ 2 - (α - 2 * L_τ) ^ 2 = (2 * L_τ - t_s) * (2 * α - 2 * L_τ - t_s)
            by ring, mul_comm r L_τ]
          exact mul_le_mul (by linarith) (by linarith) hr.le (by linarith)
        have hsq : ‖y - q_r0‖ ^ 2 ≤ (r - L_τ / 4) ^ 2 := by
          rw [hyq, hpyth (α - 2 * L_τ) w hw_ortho]; linarith
        have hnorm1 : ‖y - q_r0‖ ≤ r - L_τ / 4 := (abs_le_of_sq_le_sq' hsq (by linarith)).2
        rw [dist_eq_norm, show y - q_right = (y - q_r0) - (q_right - p₀ - (2 * L_τ) • e_tan) by
          dsimp [q_r0]; abel]
        exact (norm_sub_le _ _).trans (by linarith [hq_right])
  · obtain ⟨i, z_arm, hz_choice, hz_norm, hz_ortho, hz_align⟩ := hu_align w hw_ortho
    have hw_z : C_τ ≤ 2 * h * ⟪w, z_arm⟫ := hC_eq ▸ mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hw_large.le (Real.sqrt_nonneg d)).trans hz_align) (by positivity)
    have hw_sub_ortho : ⟪e_tan, w - h • z_arm⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, hw_ortho, hz_ortho, mul_zero, sub_self]
    have hw_gen : ∀ w' : EuclideanSpace ℝ (Fin n),
        ‖w' - h • z_arm‖ ^ 2 = ‖w'‖ ^ 2 - 2 * h * ⟪w', z_arm⟫ + h ^ 2 := fun w' ↦ by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm w' z_arm, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hz_norm]; ring
    have hw_sub_sq := hw_gen w
    have hrem_sq : (r + 2 * δ_e) ^ 2 + L_τ ^ 2 / 4 - C_τ + h ^ 2 ≤ (r - δ_e) ^ 2 := by
      have hdiff1 : (r + 2 * δ_e) ^ 2 - (r - δ_e) ^ 2 = (2 * r + δ_e) * (3 * δ_e) := by ring
      have hprod : (2 * r + δ_e) * (3 * δ_e) ≤ (9 / 16) * C_τ :=
        (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity) :
          (2 * r + δ_e) * (3 * δ_e) ≤ (3 * r) * (3 * (C_τ / (16 * r)))).trans_eq
          (by have := hr.ne'; field_simp; ring)
      linarith
    rcases le_or_gt α (L_τ / 2) with hα_le | hα_gt
    · have hmem0 : p₀ + h • z_arm ∈ orthoStar p₀ u h := by
        rcases hz_choice with rfl | rfl
        exacts [(hu_arms i).1, by simpa [smul_neg, sub_eq_add_neg] using (hu_arms i).2]
      refine ⟨p₀ + h • z_arm, Or.inl (Or.inr hmem0), ?_⟩
      have hα_interp : α ^ 2 ≤ (α - t_s) ^ 2 + L_τ ^ 2 / 4 := by
        have hid : (α - t_s) ^ 2 + L_τ ^ 2 / 4 - α ^ 2 =
            (t_s - L_τ / 2) ^ 2 + t_s * (L_τ - 2 * α) := by ring
        linarith [sq_nonneg (t_s - L_τ / 2), mul_nonneg ht_s0 (show 0 ≤ L_τ - 2 * α by linarith)]
      have hsq : ‖y - (p₀ + h • z_arm)‖ ^ 2 ≤ r ^ 2 := by
        rw [show y - (p₀ + h • z_arm) = α • e_tan + (w - h • z_arm) by dsimp [w]; abel,
          hpyth α (w - h • z_arm) hw_sub_ortho, hw_sub_sq]
        linarith [pow_le_pow_left₀ (by linarith : 0 ≤ r - δ_e) (by linarith : r - δ_e ≤ r) 2]
      exact dist_eq_norm y (p₀ + h • z_arm) ▸ (abs_le_of_sq_le_sq' hsq hr.le).2
    · have hmem1 : p₁ + h • z_arm ∈ orthoStar p₁ u h := by
        rcases hz_choice with rfl | rfl
        exacts [(hu_arms₁ i).1, by simpa [smul_neg, sub_eq_add_neg] using (hu_arms₁ i).2]
      refine ⟨p₁ + h • z_arm, Or.inr hmem1, ?_⟩
      let q₁ : EuclideanSpace ℝ (Fin n) := p₀ + L_τ • e_tan
      have hα_interp : (α - L_τ) ^ 2 ≤ (α - t_s) ^ 2 + L_τ ^ 2 / 4 := by
        have hid : (α - t_s) ^ 2 + L_τ ^ 2 / 4 - (α - L_τ) ^ 2 =
            (t_s - L_τ / 2) ^ 2 + (L_τ - t_s) * (2 * α - L_τ) := by ring
        linarith [sq_nonneg (t_s - L_τ / 2),
          mul_nonneg (show 0 ≤ L_τ - t_s by linarith) (show 0 ≤ 2 * α - L_τ by linarith)]
      have hsq : ‖y - (q₁ + h • z_arm)‖ ^ 2 ≤ (r - δ_e) ^ 2 := by
        rw [show y - (q₁ + h • z_arm) = (α - L_τ) • e_tan + (w - h • z_arm) by
          dsimp [q₁, w]; rw [sub_smul]; abel, hpyth (α - L_τ) (w - h • z_arm) hw_sub_ortho,
          hw_sub_sq]; linarith
      have hnorm1 : ‖y - (q₁ + h • z_arm)‖ ≤ r - δ_e := (abs_le_of_sq_le_sq' hsq (by linarith)).2
      rw [dist_eq_norm, show y - (p₁ + h • z_arm) = (y - (q₁ + h • z_arm)) - (p₁ - p₀ - L_τ • e_tan)
        by dsimp [q₁]; abel]
      exact (norm_sub_le _ _).trans (by linarith [hp₁])

/-! ### Acyclicity (No-Loops Theorem) for Maximum Distance Minimizers -/

/-- **No-Loops Theorem** (Paolini–Stepanov 2004): if `E ⊆ ℝⁿ` is compact, `Γ` is an `r`-maximum
distance minimizer of `E`, and `0 < Metric.directedHausdorffDist E Γ`, then `Γ` is a rectifiable
tree (`IsRectifiableTree Γ`). -/
theorem isRectifiableTree_of_isMaxDistMinimizer {n : ℕ}
    {E Γ : Set (EuclideanSpace ℝ (Fin n))} (hE : IsCompact E) {r : ℝ}
    (hΓ : IsMaxDistMinimizer E r Γ) (hF : 0 < Metric.directedHausdorffDist E Γ) :
    IsRectifiableTree Γ := by
  rcases le_or_gt n 1 with hn1 | hn2
  · exact hΓ.isRectifiableCurve.isRectifiableTree_of_le_one hn1
  have hΓc : IsRectifiableCurve Γ := hΓ.isRectifiableCurve
  have hr : 0 < r := by
    by_contra hnot
    have hsub : E ⊆ Γ := by
      have h1 := hΓ.subset_cthickening
      rwa [cthickening_of_nonpos (not_lt.mp hnot), hΓc.isClosed.closure_eq] at h1
    linarith [(Metric.directedHausdorffDist_eq_zero_iff_subset hE hΓc.isClosed hΓc.nonempty).mpr
      hsub]
  refine ⟨hΓc, fun J hJΓ hJ ↦ ?_⟩; classical
  have : CompactSpace Γ := isCompact_iff_compactSpace.mp hΓc.isCompact
  have : ConnectedSpace Γ := isConnected_iff_connectedSpace.mp hΓc.isConnected
  have : LocallyConnectedSpace Γ := hΓc.locallyConnectedSpace
  let J_Γ : Set Γ := Subtype.val ⁻¹' J; let U_Γ : Set Γ := J_Γᶜ
  have hU_Γ_open : IsOpen U_Γ := (hJ.isClosed.preimage continuous_subtype_val).isOpen_compl
  let Comp : Set (Set Γ) := connectedComponentIn U_Γ '' U_Γ
  have hG_open : ∀ G : Comp, IsOpen (G : Set Γ) := by
    rintro ⟨_, _, _, rfl⟩; exact hU_Γ_open.connectedComponentIn
  have hG_ne : ∀ G : Comp, (G : Set Γ).Nonempty := by
    rintro ⟨_, x, hx, rfl⟩; exact ⟨x, mem_connectedComponentIn hx⟩
  have hG_pre : ∀ G : Comp, IsPreconnected (G : Set Γ) := by
    rintro ⟨_, _, _, rfl⟩; exact isPreconnected_connectedComponentIn
  have hG_sub : ∀ G : Comp, (G : Set Γ) ⊆ U_Γ := by
    rintro ⟨_, x, _, rfl⟩; exact connectedComponentIn_subset U_Γ x
  have hComp_disj : Pairwise (Disjoint on (fun G : Comp ↦ (G : Set Γ))) := by
    rintro ⟨_, x₁, _, rfl⟩ ⟨_, x₂, _, rfl⟩ hne
    exact Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne (Subtype.ext
      ((connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm))
  have : Countable Comp := Pairwise.countable_of_isOpen_disjoint hComp_disj hG_open hG_ne
  let C : Comp → Set (EuclideanSpace ℝ (Fin n)) := fun G ↦ (Subtype.val : Γ → _) '' (G : Set Γ)
  have hC_conn : ∀ G : Comp, IsConnected (C G) := fun G ↦
    ⟨(hG_ne G).image _, (hG_pre G).image _ continuous_subtype_val.continuousOn⟩
  have hC_sub_sdiff : ∀ G : Comp, C G ⊆ Γ \ J := by
    rintro G _ ⟨x, hxG, rfl⟩; exact ⟨x.2, hG_sub G hxG⟩
  have hC_meas : ∀ G : Comp, MeasurableSet (C G) := fun G ↦ by
    obtain ⟨V, hVo, hGV⟩ := isOpen_induced_iff.mp (hG_open G)
    exact (show C G = Γ ∩ V by dsimp [C]; rw [← hGV, Subtype.image_preimage_coe]) ▸
      hΓc.isClosed.measurableSet.inter hVo.measurableSet
  have hC_disj : Pairwise (Disjoint on C) := fun G₁ G₂ hne ↦ Set.disjoint_left.mpr <| by
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact Set.disjoint_left.mp (hComp_disj hne) ha (Subtype.val_injective hab ▸ hb)
  have htsum_C : (∑' G : Comp, μH[1] (C G)) ≤ μH[1] Γ := measure_iUnion hC_disj hC_meas ▸
    measure_mono (iUnion_subset fun G ↦ (hC_sub_sdiff G).trans sdiff_subset)
  have htsum_ne_top : (∑' G : Comp, μH[1] (C G)) ≠ ⊤ :=
    ne_top_of_le_ne_top hΓc.hausdorffMeasure_ne_top htsum_C
  have hC_fin : ∀ G : Comp, μH[1] (C G) ≠ ⊤ := fun G ↦
    ne_top_of_le_ne_top hΓc.hausdorffMeasure_ne_top
      (measure_mono ((hC_sub_sdiff G).trans sdiff_subset))
  have hC_cl_sub : ∀ G : Comp, closure (C G) ⊆ C G ∪ J := fun G y hy_cl ↦ by
    have hyΓ : y ∈ Γ := closure_minimal ((hC_sub_sdiff G).trans sdiff_subset) hΓc.isClosed hy_cl
    by_cases hyJ : y ∈ J
    · exact Or.inr hyJ
    · left; let y' : Γ := ⟨y, hyΓ⟩
      obtain ⟨O, hOU, hO_open, hy'O, hO_conn⟩ :=
        locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance y' U_Γ
          (hU_Γ_open.mem_nhds hyJ)
      obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hO_open
      obtain ⟨_, hzV, z', hz'G, rfl⟩ := mem_closure_iff.mp hy_cl V hVo hy'O
      rcases G with ⟨_, x₀, _, rfl⟩; change z' ∈ connectedComponentIn U_Γ x₀ at hz'G
      exact ⟨y', (connectedComponentIn_eq hz'G ▸
        hO_conn.isPreconnected.subset_connectedComponentIn hzV hOU) hy'O, rfl⟩
  have hC_hit_J : ∀ G : Comp, (closure (C G) ∩ J).Nonempty := fun G ↦ by
    obtain ⟨q₀, hq₀J⟩ := hJ.nonempty; let q' : Γ := ⟨q₀, hJΓ hq₀J⟩; rcases G with ⟨_, x₀, hx₀U, rfl⟩
    have hU_eq : univ \ J_Γ = U_Γ := (compl_eq_univ_sdiff J_Γ).symm
    obtain ⟨p', hp'J, hp'cl⟩ :=
      isPreconnected_univ.exists_mem_inter_closure_connectedComponentIn_sdiff (by rwa [hU_eq])
        ⟨mem_univ x₀, hx₀U⟩ (mem_univ q') fun hmem ↦
          (connectedComponentIn_subset (univ \ J_Γ) x₀ hmem).2 hq₀J
    exact ⟨p'.1, image_closure_subset_closure_image continuous_subtype_val
      ⟨p', by rwa [hU_eq] at hp'cl, rfl⟩, hp'J.1⟩
  let B_null : Set (EuclideanSpace ℝ (Fin n)) := ⋃ G : Comp, (closure (C G) ∩ J)
  have hB_null : μH[1] B_null = 0 := measure_iUnion_null fun G ↦ by
    have hsub_null : closure (C G) ∩ J ⊆ closure (C G) \ C G :=
      fun _ hx ↦ ⟨hx.1, fun hxC ↦ (hC_sub_sdiff G hxC).2 hx.2⟩
    exact measure_mono_null hsub_null ((hC_conn G).hausdorffMeasure_closure_diff_eq_zero (hC_fin G))
  obtain ⟨L_c, γ, hγ_lip, hγ_inj, hγ_ne, hγ_sub, hγ_cut⟩ := jordan_semicircle_lipschitz_param hJ
    (ne_top_of_le_ne_top hΓc.hausdorffMeasure_ne_top (measure_mono hJΓ))
  choose p_att hp_att_cl hp_att_J using fun G : Comp ↦ hC_hit_J G
  let t_att : Comp → ℝ := fun G ↦ if h : p_att G ∈ γ '' Ioo 0 1 then h.choose else 0
  obtain ⟨t₀, v, m, ht₀_Ioo, hv_ne, hγ_deriv, hm_nonneg, hm_tend, hm_le⟩ :=
    exists_good_deriv_and_zero_density_point hγ_lip hγ_ne (fun G ↦ μH[1] (C G)) htsum_ne_top t_att
  let V₀ : ℝ := ‖v‖; have hV₀_pos : 0 < V₀ := norm_pos_iff.mpr hv_ne
  let e_tan : EuclideanSpace ℝ (Fin n) := V₀⁻¹ • v
  have he_norm : ‖e_tan‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV₀_pos.le), inv_mul_cancel₀ hV₀_pos.ne']
  have hv_eq : v = V₀ • e_tan := by simp [e_tan, smul_smul, mul_inv_cancel₀ hV₀_pos.ne']
  obtain ⟨d, u, hd1, hu_prop, hu_align⟩ := exists_orthogonal_star_arms hn2 he_norm
  let c_h : ℝ := V₀ / (16 * (d : ℝ)); let c₁ : ℝ := r * c_h / Real.sqrt d
  let ε_rem : ℝ := min (V₀ / 16) (c₁ / (16 * r))
  have hd_pos : (0 : ℝ) < d := by positivity
  have hc_h_pos : 0 < c_h := by positivity
  have hc₁_pos : 0 < c₁ := div_pos (mul_pos hr hc_h_pos) (Real.sqrt_pos.mpr hd_pos)
  have hε_pos : 0 < ε_rem := lt_min (by positivity) (by positivity)
  obtain ⟨δ_d, hδ_d_pos, hδ_d⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto.mp hγ_deriv) (ε_rem / 2) (half_pos hε_pos))
  have hrem_bound : ∀ s : ℝ, |s - t₀| < δ_d →
      ‖γ s - γ t₀ - (s - t₀) • v‖ ≤ (ε_rem / 2) * |s - t₀| := fun s hs ↦ by
    rcases eq_or_ne s t₀ with rfl | hne
    · simp
    · have hlt := hδ_d (by rwa [Real.dist_eq])
      rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hlt
      exact ((inv_mul_lt_iff₀ (abs_sub_pos.mpr hne)).mp hlt).le.trans_eq (mul_comm _ _)
  have h_ev_m : ∀ᶠ τ in 𝓝[>] 0, m τ ≤ ε_rem * τ := by
    filter_upwards [(hm_tend.eventually (gt_mem_nhds hε_pos)), self_mem_nhdsWithin] with τ h1 hτ
    exact ((div_lt_iff₀ (mem_Ioi.mp hτ)).mp h1).le
  have h_ev_dom : ∀ᶠ τ in 𝓝[>] 0, 0 < τ ∧ 0 < t₀ - τ ∧ t₀ + 2 * τ < 1 ∧ 2 * τ < δ_d ∧
      V₀ * τ ≤ r / 16 ∧ (V₀ * τ) ^ 2 / 4 + (c_h * τ) ^ 2 ≤ (c₁ / 4) * τ := by
    let B_quad : ℝ := V₀ ^ 2 / 4 + c_h ^ 2 + 1; have hB_pos : 0 < B_quad := by positivity
    let τ_max : ℝ := min (min (t₀ / 2) ((1 - t₀) / 3))
      (min (min (δ_d / 3) (r / (16 * V₀))) ((c₁ / 4) / B_quad))
    have hτ_max : 0 < τ_max := lt_min (lt_min (half_pos ht₀_Ioo.1) (by linarith [ht₀_Ioo.2]))
      (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hτ_max] with τ ⟨hτ0, hτ_lt⟩
    have h1 : τ < t₀ / 2 := hτ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : τ < (1 - t₀) / 3 := hτ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h3 : τ < δ_d / 3 :=
      hτ_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h4 : τ < r / (16 * V₀) :=
      hτ_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have h5' : B_quad * τ < c₁ / 4 := mul_comm τ B_quad ▸ (lt_div_iff₀ hB_pos).mp
      (hτ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hVτ : V₀ * τ ≤ r / 16 := by
      have := (lt_div_iff₀ (by positivity : 0 < 16 * V₀)).mp h4; linarith
    refine ⟨hτ0, by linarith, by linarith, by linarith, hVτ, ?_⟩
    rw [show (V₀ * τ) ^ 2 / 4 + (c_h * τ) ^ 2 = ((V₀ ^ 2 / 4 + c_h ^ 2) * τ) * τ by ring]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (by dsimp [B_quad]; linarith) hτ0.le).trans h5'.le) hτ0.le
  obtain ⟨τ, hm_τ, hτ_pos, ht₀_sub_pos, ht₀_add2_lt, h2τ_δ, hL_le, hquad_le⟩ :=
    (h_ev_m.and h_ev_dom).exists
  have ht₀_add_lt : t₀ + τ < 1 := by linarith
  let A_cut : Set (EuclideanSpace ℝ (Fin n)) := γ '' Ioo t₀ (t₀ + τ)
  let K₀ : Set (EuclideanSpace ℝ (Fin n)) := J \ A_cut
  obtain ⟨hK₀_comp, hK₀_conn, hK₀_mem⟩ := hγ_cut ht₀_Ioo.1 (by linarith) ht₀_add_lt
  let p₀ : EuclideanSpace ℝ (Fin n) := γ t₀; let p₁ : EuclideanSpace ℝ (Fin n) := γ (t₀ + τ)
  let q_left : EuclideanSpace ℝ (Fin n) := γ (t₀ - τ)
  let q_right : EuclideanSpace ℝ (Fin n) := γ (t₀ + 2 * τ)
  have hp₀_K₀ : p₀ ∈ K₀ := hK₀_mem ⟨ht₀_Ioo.1.le, ht₀_Ioo.2.le⟩ (by simp)
  have hp₁_K₀ : p₁ ∈ K₀ := hK₀_mem ⟨by linarith [ht₀_Ioo.1], ht₀_add_lt.le⟩ (by simp)
  have hq_left_K₀ : q_left ∈ K₀ :=
    hK₀_mem ⟨ht₀_sub_pos.le, by linarith [ht₀_Ioo.2]⟩ (fun ⟨h1, _⟩ ↦ by linarith)
  have hq_right_K₀ : q_right ∈ K₀ :=
    hK₀_mem ⟨by linarith [ht₀_Ioo.1], ht₀_add2_lt.le⟩ (fun ⟨_, h2⟩ ↦ by linarith)
  let Γ_keep : Set (EuclideanSpace ℝ (Fin n)) :=
    K₀ ∪ ⋃ (G : Comp) (_ : (closure (C G) ∩ K₀).Nonempty), closure (C G)
  have hΓ_keep_sub_Γ : Γ_keep ⊆ Γ := union_subset (sdiff_subset.trans hJΓ)
    (iUnion₂_subset fun G _ ↦ closure_minimal ((hC_sub_sdiff G).trans sdiff_subset) hΓc.isClosed)
  have hΓ_keep_closed : IsClosed Γ_keep := by
    rw [← closure_subset_iff_isClosed]; intro x hx_cl; by_cases hxK₀ : x ∈ K₀
    · exact Or.inl hxK₀
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hK₀_comp.isClosed.isOpen_compl x hxK₀
    let F_big : Set Comp := {G : Comp | δ / 2 ≤ (μH[1] (C G)).toReal}
    have hF_big_fin : F_big.Finite := by
      have hsum_real : Summable (fun G : Comp ↦ (μH[1] (C G)).toReal) :=
        ENNReal.summable_toReal htsum_ne_top
      by_contra hinf; have hinf' : F_big.Infinite := hinf
      obtain ⟨N_big, hN_big⟩ := exists_nat_gt ((μH[1] Γ).toReal / (δ / 2))
      obtain ⟨S_big, hS_sub, hS_card⟩ := hinf'.exists_subset_card_eq (N_big + 1)
      have hle_sum : ((N_big + 1 : ℕ) : ℝ) * (δ / 2) ≤ (μH[1] Γ).toReal :=
        ((show ((N_big + 1 : ℕ) : ℝ) * (δ / 2) = ∑ _G ∈ S_big, (δ / 2) by rw [← hS_card]; simp).le
          |>.trans (Finset.sum_le_sum fun G hGS ↦ hS_sub hGS)).trans
          ((hsum_real.sum_le_tsum S_big fun _ _ ↦ ENNReal.toReal_nonneg).trans
            ((ENNReal.tsum_toReal_eq hC_fin).symm ▸
              ENNReal.toReal_mono hΓc.hausdorffMeasure_ne_top htsum_C))
      have h1 := (div_lt_iff₀ (half_pos hδ_pos)).mp hN_big
      linarith [mul_lt_mul_of_pos_right
        (show (N_big : ℝ) < (N_big + 1 : ℕ) by exact_mod_cast Nat.lt_succ_self N_big)
        (half_pos hδ_pos)]
    let F_keep : Set Comp := {G ∈ F_big | (closure (C G) ∩ K₀).Nonempty}
    let B_big : Set (EuclideanSpace ℝ (Fin n)) := ⋃ G ∈ F_keep, closure (C G)
    have hF_keep_sub : F_keep ⊆ F_big := fun _ h ↦ h.1
    have hB_big_closed : IsClosed B_big :=
      (hF_big_fin.subset hF_keep_sub).isClosed_biUnion fun _ _ ↦ isClosed_closure
    by_cases hxB : x ∈ B_big
    · obtain ⟨G, ⟨_, hGK₀⟩, hxG⟩ := mem_iUnion₂.mp hxB
      exact Or.inr (mem_iUnion₂.mpr ⟨G, hGK₀, hxG⟩)
    obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.isOpen_iff.mp hB_big_closed.isOpen_compl x hxB
    obtain ⟨y, hyK₀ | hy_comp, hxy⟩ :=
      Metric.mem_closure_iff.mp hx_cl (min r₁ (δ / 2)) (lt_min hr₁_pos (half_pos hδ_pos))
    · exact (hδ_ball (mem_ball.mpr (by rw [dist_comm]; linarith [min_le_right r₁ (δ / 2)]))
        hyK₀).elim
    obtain ⟨G, hGK₀, hyG⟩ := mem_iUnion₂.mp hy_comp
    have hCG_small : (μH[1] (C G)).toReal < δ / 2 := not_le.mp fun hbig ↦
      hr₁_ball (mem_ball.mpr (by rw [dist_comm]; linarith [min_le_left r₁ (δ / 2)]))
        (mem_biUnion ⟨hbig, hGK₀⟩ hyG)
    obtain ⟨w₀, hw₀G, hw₀K₀⟩ := hGK₀
    have hyw₀ : dist y w₀ ≤ (μH[1] (C G)).toReal := by
      simpa only [(hC_conn G).hausdorffMeasure_closure] using
        (hC_conn G).closure.dist_le_toReal_hausdorffMeasure
          ((hC_conn G).hausdorffMeasure_closure.symm ▸ hC_fin G) hyG hw₀G
    have hxw₀ : dist w₀ x < δ := by
      linarith [hxy.trans_le (min_le_right r₁ (δ / 2)), dist_triangle w₀ y x, dist_comm w₀ y,
        dist_comm y x]
    exact (hδ_ball (mem_ball.mpr hxw₀) hw₀K₀).elim
  have hΓ_keep_conn : IsConnected Γ_keep := by
    have hsub_keep_G : ∀ (G : Comp), (closure (C G) ∩ K₀).Nonempty → closure (C G) ⊆ Γ_keep :=
      fun G hG _ hz ↦ Or.inr (mem_iUnion₂.mpr ⟨G, hG, hz⟩)
    refine ⟨⟨p₀, Or.inl hp₀_K₀⟩, fun U V hUo hVo hcov hU hV ↦ ?_⟩
    by_cases hKU : (K₀ ∩ U).Nonempty
    · by_cases hKV : (K₀ ∩ V).Nonempty
      · obtain ⟨z, hzK, hzUV⟩ := hK₀_conn.isPreconnected U V hUo hVo
          (subset_union_left.trans hcov) hKU hKV
        exact ⟨z, Or.inl hzK, hzUV⟩
      · have hKsubU : K₀ ⊆ U := fun z hz ↦ (hcov (Or.inl hz)).resolve_right fun hzV ↦
          hKV ⟨z, hz, hzV⟩
        obtain ⟨y, hyK | hy_comp, hyV⟩ := hV
        · exact (hKV ⟨y, hyK, hyV⟩).elim
        · obtain ⟨G, ⟨w₀, hw₀G, hw₀K⟩, hyG⟩ := mem_iUnion₂.mp hy_comp
          obtain ⟨z, hzG, hzUV⟩ := (hC_conn G).closure.isPreconnected U V hUo hVo
            ((hsub_keep_G G ⟨w₀, hw₀G, hw₀K⟩).trans hcov) ⟨w₀, hw₀G, hKsubU hw₀K⟩ ⟨y, hyG, hyV⟩
          exact ⟨z, hsub_keep_G G ⟨w₀, hw₀G, hw₀K⟩ hzG, hzUV⟩
    · have hKsubV : K₀ ⊆ V := fun z hz ↦ (hcov (Or.inl hz)).resolve_left fun hzU ↦
        hKU ⟨z, hz, hzU⟩
      obtain ⟨y, hyK | hy_comp, hyU⟩ := hU
      · exact (hKU ⟨y, hyK, hyU⟩).elim
      · obtain ⟨G, ⟨w₀, hw₀G, hw₀K⟩, hyG⟩ := mem_iUnion₂.mp hy_comp
        obtain ⟨z, hzG, hzUV⟩ := (hC_conn G).closure.isPreconnected U V hUo hVo
          ((hsub_keep_G G ⟨w₀, hw₀G, hw₀K⟩).trans hcov) ⟨y, hyG, hyU⟩ ⟨w₀, hw₀G, hKsubV hw₀K⟩
        exact ⟨z, hsub_keep_G G ⟨w₀, hw₀G, hw₀K⟩ hzG, hzUV⟩
  have hIoo_sub : Ioo t₀ (t₀ + τ) ⊆ Icc 0 1 := fun _ hs ↦
    ⟨(ht₀_Ioo.1.trans hs.1).le, (hs.2.trans ht₀_add_lt).le⟩
  have hA_cut_sub : A_cut ⊆ Γ := ((image_mono hIoo_sub).trans hγ_sub).trans hJΓ
  have hA_cut_eq : A_cut = J \ K₀ := by
    ext x; simp only [K₀, Set.mem_sdiff, not_and, Classical.not_not]
    exact ⟨fun hx ↦ ⟨hγ_sub ⟨hx.choose, hIoo_sub hx.choose_spec.1, hx.choose_spec.2⟩,
      fun _ ↦ hx⟩, fun ⟨hxJ, himp⟩ ↦ himp hxJ⟩
  have hΓ_keep_meas_le : μH[1] Γ_keep + μH[1] A_cut ≤ μH[1] Γ := by
    have hsub_keep : Γ_keep ⊆ (Γ \ A_cut) ∪ B_null := by
      rintro z (hzK₀ | hz_comp)
      · exact Or.inl ⟨hJΓ hzK₀.1, hzK₀.2⟩
      · obtain ⟨G, _, hzG⟩ := mem_iUnion₂.mp hz_comp
        rcases hC_cl_sub G hzG with hzC | hzJ
        exacts [Or.inl ⟨(hC_sub_sdiff G hzC).1, fun hzA ↦
          (hC_sub_sdiff G hzC).2 (hA_cut_eq ▸ hzA).1⟩, Or.inr (mem_iUnion.mpr ⟨G, hzG, hzJ⟩)]
    have h1 : μH[1] Γ_keep ≤ μH[1] (Γ \ A_cut) :=
      (measure_mono hsub_keep).trans ((measure_union_le _ _).trans_eq (by rw [hB_null, add_zero]))
    have hunion := measure_union_add_inter (Γ \ A_cut)
      (hA_cut_eq ▸ hJ.isClosed.measurableSet.diff hK₀_comp.isClosed.measurableSet) (μ := μH[1])
    rw [sdiff_union_of_subset hA_cut_sub, sdiff_inter_self, measure_empty, add_zero] at hunion
    exact hunion ▸ add_le_add_left h1 _
  have hΓ_keep_curve : IsRectifiableCurve Γ_keep :=
    isRectifiableCurve_iff.mpr ⟨⟨p₀, Or.inl hp₀_K₀⟩,
      hΓc.isCompact.of_isClosed_subset hΓ_keep_closed hΓ_keep_sub_Γ, hΓ_keep_conn,
      (le_self_add.trans hΓ_keep_meas_le).trans_lt hΓc.hausdorffMeasure_lt_top⟩
  have hdist_le_A_cut : dist p₁ p₀ ≤ (μH[1] A_cut).toReal := by
    have := nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin n)) one_pos
    have hcl_sub : γ '' Icc t₀ (t₀ + τ) ⊆ A_cut ∪ {p₀, p₁} := by
      rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
      rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · exact Or.inr (mem_insert p₀ _)
      rcases eq_or_lt_of_le ht2 with rfl | ht2'
      exacts [Or.inr (mem_insert_of_mem p₀ (mem_singleton p₁)), Or.inl ⟨t, ⟨ht1', ht2'⟩, rfl⟩]
    have hed : edist p₁ p₀ ≤ μH[1] A_cut :=
      (((isConnected_Icc (by linarith : t₀ ≤ t₀ + τ)).image γ
        hγ_lip.continuous.continuousOn).edist_le_hausdorffMeasure
        ⟨t₀ + τ, ⟨by linarith, le_rfl⟩, rfl⟩ ⟨t₀, ⟨le_rfl, by linarith⟩, rfl⟩).trans
        ((measure_mono hcl_sub).trans ((measure_union_le _ _).trans_eq
          (by rw [(Set.toFinite ({p₀, p₁} : Set _)).measure_zero μH[1], add_zero])))
    exact dist_edist p₁ p₀ ▸ ENNReal.toReal_mono
      (ne_top_of_le_ne_top hΓc.hausdorffMeasure_ne_top (measure_mono hA_cut_sub)) hed
  have hp₁_rem : ‖p₁ - p₀ - (V₀ * τ) • e_tan‖ ≤ ε_rem * τ := by
    have h1 := hrem_bound (t₀ + τ) (by rw [add_sub_cancel_left, abs_of_pos hτ_pos]; linarith)
    rw [add_sub_cancel_left, abs_of_pos hτ_pos, hv_eq, smul_smul, mul_comm τ V₀] at h1
    linarith [mul_pos hε_pos hτ_pos]
  have hq_left_rem : ‖q_left - p₀ - (-(V₀ * τ)) • e_tan‖ ≤ ε_rem * τ := by
    have h1 := hrem_bound (t₀ - τ) (by
      rw [show t₀ - τ - t₀ = -τ by ring, abs_neg, abs_of_pos hτ_pos]; linarith)
    rw [show t₀ - τ - t₀ = -τ by ring, abs_neg, abs_of_pos hτ_pos, hv_eq, smul_smul,
      show -τ * V₀ = -(V₀ * τ) by ring] at h1; linarith [mul_pos hε_pos hτ_pos]
  have hq_right_rem : ‖q_right - p₀ - (2 * (V₀ * τ)) • e_tan‖ ≤ ε_rem * τ := by
    have h1 := hrem_bound (t₀ + 2 * τ) (by
      rw [add_sub_cancel_left, abs_of_pos (by positivity)]; exact h2τ_δ)
    rw [add_sub_cancel_left, abs_of_pos (by positivity), hv_eq, smul_smul,
      show 2 * τ * V₀ = 2 * (V₀ * τ) by ring] at h1; linarith
  have hdist_p₁p₀ : (V₀ / 2) * τ ≤ dist p₁ p₀ := by
    have hnorm_vt : ‖(V₀ * τ) • e_tan‖ = V₀ * τ := by
      rw [norm_smul, he_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    have htri : ‖(V₀ * τ) • e_tan‖ ≤ ‖p₁ - p₀‖ + ‖p₁ - p₀ - (V₀ * τ) • e_tan‖ :=
      (congrArg norm (show (V₀ * τ) • e_tan = (p₁ - p₀) - (p₁ - p₀ - (V₀ * τ) • e_tan) by
        abel)).trans_le (norm_sub_le _ _)
    rw [dist_eq_norm]; linarith [mul_le_mul_of_nonneg_right (min_le_left (V₀ / 16) (c₁ / (16 * r)))
      hτ_pos.le, show V₀ * τ = 16 * ((V₀ / 16) * τ) by ring,
      show (V₀ / 2) * τ = 8 * ((V₀ / 16) * τ) by ring, show 0 ≤ (V₀ / 16) * τ by positivity]
  let h : ℝ := c_h * τ
  obtain ⟨hΓ₁_curve, hu_arms₀, hΓ₁_meas⟩ := star_union_isRectifiableCurve_and_measure_le
    hΓ_keep_curve (Or.inl hp₀_K₀) (fun i ↦ (hu_prop i).1) (mul_pos hc_h_pos hτ_pos).le
  obtain ⟨hΓ'_curve, hu_arms₁, hΓ'_meas⟩ := star_union_isRectifiableCurve_and_measure_le
    hΓ₁_curve (Or.inl (Or.inl hp₁_K₀)) (fun i ↦ (hu_prop i).1) (mul_pos hc_h_pos hτ_pos).le
  let Γ' : Set (EuclideanSpace ℝ (Fin n)) := (Γ_keep ∪ orthoStar p₀ u h) ∪ orthoStar p₁ u h
  have hΓ'_lt : (μH[1] Γ').toReal < (μH[1] Γ).toReal := by
    have hsum_real : (μH[1] Γ_keep).toReal + (μH[1] A_cut).toReal ≤ (μH[1] Γ).toReal :=
      ENNReal.toReal_add hΓ_keep_curve.hausdorffMeasure_ne_top
        (ne_top_of_le_ne_top hΓc.hausdorffMeasure_ne_top (measure_mono hA_cut_sub)) ▸
        ENNReal.toReal_mono hΓc.hausdorffMeasure_ne_top hΓ_keep_meas_le
    change (μH[1] (Γ_keep ∪ orthoStar p₀ u h)).toReal ≤
      (μH[1] Γ_keep).toReal + 2 * (d : ℝ) * h at hΓ₁_meas
    change (μH[1] Γ').toReal ≤
      (μH[1] (Γ_keep ∪ orthoStar p₀ u h)).toReal + 2 * (d : ℝ) * h at hΓ'_meas
    have hstar_cost : 4 * (d : ℝ) * h = (V₀ / 4) * τ := by
      dsimp [h, c_h]; have := hd_pos.ne'; field_simp; ring
    linarith [show (V₀ / 2) * τ = 2 * ((V₀ / 4) * τ) by ring, show 0 < (V₀ / 4) * τ by positivity]
  have hE_cov : E ⊆ Metric.cthickening r Γ' := fun y hyE ↦ by
    have hy_mem := hΓ.subset_cthickening hyE
    rw [cthickening_eq_setOf_exists_dist_le hΓc.isCompact hr.le] at hy_mem
    obtain ⟨z, hzΓ, hyz⟩ := hy_mem
    by_cases hz_keep : z ∈ Γ_keep
    · exact mem_cthickening_of_dist_le y z r Γ' (Or.inl (Or.inl hz_keep)) hyz
    have hex_s : ∃ s ∈ Ioo t₀ (t₀ + τ), dist z (γ s) ≤ m τ := by
      by_cases hzJ : z ∈ J
      · obtain ⟨s, hs, rfl⟩ : z ∈ A_cut := by by_contra hnotA; exact hz_keep (Or.inl ⟨hzJ, hnotA⟩)
        exact ⟨s, hs, by rw [dist_self]; exact hm_nonneg τ hτ_pos⟩
      · let z' : Γ := ⟨z, hzΓ⟩; let G : Comp := ⟨connectedComponentIn U_Γ z', z', hzJ, rfl⟩
        have hzCG : z ∈ C G := ⟨z', mem_connectedComponentIn hzJ, rfl⟩
        obtain ⟨s, hs_Ioo, hs_eq⟩ : p_att G ∈ A_cut := by
          by_contra hnotA; exact hz_keep (Or.inr (mem_iUnion₂.mpr
            ⟨G, ⟨p_att G, hp_att_cl G, hp_att_J G, hnotA⟩, subset_closure hzCG⟩))
        have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨ht₀_Ioo.1.trans hs_Ioo.1, hs_Ioo.2.trans ht₀_add_lt⟩
        have hp_in01 : p_att G ∈ γ '' Ioo 0 1 := ⟨s, hs01, hs_eq⟩
        have ht_eq : t_att G = s := by
          dsimp [t_att]; rw [dite_eq_left_of_eq_true (eq_true hp_in01)]
          exact hγ_inj (Ioo_subset_Icc_self hp_in01.choose_spec.1)
            (Ioo_subset_Icc_self hs01) (hp_in01.choose_spec.2.trans hs_eq.symm)
        have hdist_zp : dist z (p_att G) ≤ (μH[1] (C G)).toReal := by
          simpa only [(hC_conn G).hausdorffMeasure_closure] using
            (hC_conn G).closure.dist_le_toReal_hausdorffMeasure
              ((hC_conn G).hausdorffMeasure_closure.symm ▸ hC_fin G)
              (subset_closure hzCG) (hp_att_cl G)
        exact ⟨s, hs_Ioo, hs_eq.symm ▸ hdist_zp.trans (hm_le τ hτ_pos G (ht_eq ▸ hs_Ioo))⟩
    obtain ⟨s, hs_Ioo, hzs⟩ := hex_s; let t_s : ℝ := V₀ * (s - t₀)
    have hs_rem : ‖γ s - p₀ - t_s • e_tan‖ ≤ ε_rem * τ := by
      have h1 := hrem_bound s (by rw [abs_of_pos (sub_pos.mpr hs_Ioo.1)]; linarith [hs_Ioo.2])
      rw [abs_of_pos (sub_pos.mpr hs_Ioo.1), hv_eq, smul_smul, mul_comm (s - t₀) V₀] at h1
      linarith [mul_le_mul_of_nonneg_left (show s - t₀ ≤ τ by linarith [hs_Ioo.2])
        (half_pos hε_pos).le, mul_pos hε_pos hτ_pos]
    have hz_rem : ‖(z - p₀) - t_s • e_tan‖ ≤ 2 * (ε_rem * τ) := by
      rw [show (z - p₀) - t_s • e_tan = (z - γ s) + (γ s - p₀ - t_s • e_tan) by abel]
      exact (norm_add_le _ _).trans (by rw [← dist_eq_norm]; linarith)
    obtain ⟨w_cov, hw_mem, hyw⟩ := exists_covering_point_in_cut_with_stars
      hr (mul_pos hV₀_pos hτ_pos) (mul_pos hc_h_pos hτ_pos) (mul_pos hc₁_pos hτ_pos)
      (mul_pos hε_pos hτ_pos) (mul_nonneg hV₀_pos.le (sub_nonneg.mpr hs_Ioo.1.le))
      (mul_le_mul_of_nonneg_left (by linarith [hs_Ioo.2]) hV₀_pos.le) hL_le
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) hτ_pos.le).trans_eq (by ring))
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hτ_pos.le).trans_eq (by ring))
      (hquad_le.trans_eq (by ring))
      (by dsimp [c₁, h]; field_simp [(Real.sqrt_pos.mpr hd_pos).ne'])
      he_norm hu_arms₀ hu_arms₁ hu_align hyz hp₁_rem hq_left_rem hq_right_rem hz_rem
    have hw_Γ' : w_cov ∈ Γ' := by
      rcases hw_mem with (hw_pts | hw_s0) | hw_s1
      · simp only [mem_insert_iff, mem_singleton_iff] at hw_pts; rcases hw_pts with rfl | rfl | rfl
        exacts [Or.inl (Or.inl (Or.inl hp₀_K₀)), Or.inl (Or.inl (Or.inl hq_left_K₀)),
          Or.inl (Or.inl (Or.inl hq_right_K₀))]
      exacts [Or.inl (Or.inr hw_s0), Or.inr hw_s1]
    exact mem_cthickening_of_dist_le y w_cov r Γ' hw_Γ' hyw
  exact hΓ'_lt.not_ge (ENNReal.toReal_mono hΓ'_curve.hausdorffMeasure_ne_top
    ((isMaxDistMinimizer_iff_forall_le.mp hΓ).2.2 Γ' hΓ'_curve hE_cov))

/-- Every `r`-maximum distance minimizer `Γ` of `Metric.cthickening r E` for a nonempty compact set
`E ⊆ ℝⁿ` and `0 < r` is a rectifiable tree (`IsRectifiableTree Γ`). -/
theorem isRectifiableTree_of_isMaxDistMinimizer_cthickening {n : ℕ}
    {E Γ : Set (EuclideanSpace ℝ (Fin n))} (hE_ne : E.Nonempty) (hE : IsCompact E)
    {r : ℝ} (hr : 0 < r) (hΓ : IsMaxDistMinimizer (Metric.cthickening r E) r Γ) :
    IsRectifiableTree Γ := by
  rcases le_or_gt n 1 with hn1 | hn_gt
  · exact hΓ.isRectifiableCurve.isRectifiableTree_of_le_one hn1
  · exact isRectifiableTree_of_isMaxDistMinimizer
      (hE.isBounded.cthickening.isCompact_closure.of_isClosed_subset isClosed_cthickening
        subset_closure) hΓ
      (directedHausdorffDist_cthickening_pos_of_isRectifiableCurve hn_gt hE_ne hE hr
        hΓ.isRectifiableCurve)

/-- If a compact set `E ⊆ ℝⁿ` is not contained in any rectifiable curve, then every `r`-maximum
distance minimizer `Γ` of `E` satisfies `0 < Metric.directedHausdorffDist E Γ` and is a rectifiable
tree (`IsRectifiableTree Γ`). -/
theorem isRectifiableTree_of_not_exists_isRectifiableCurve_subset {n : ℕ}
    {E Γ : Set (EuclideanSpace ℝ (Fin n))} (hE : IsCompact E)
    (hno : ¬ ∃ Γ₀, IsRectifiableCurve Γ₀ ∧ E ⊆ Γ₀) {r : ℝ} (hΓ : IsMaxDistMinimizer E r Γ) :
    0 < Metric.directedHausdorffDist E Γ ∧ IsRectifiableTree Γ := by
  have hF : 0 < Metric.directedHausdorffDist E Γ := by
    by_contra hnot
    exact hno ⟨Γ, hΓ.isRectifiableCurve,
      (Metric.directedHausdorffDist_eq_zero_iff_subset hE hΓ.isRectifiableCurve.isClosed
        hΓ.isRectifiableCurve.nonempty).mp
        (le_antisymm (not_lt.mp hnot) Metric.directedHausdorffDist_nonneg)⟩
  exact ⟨hF, isRectifiableTree_of_isMaxDistMinimizer hE hΓ hF⟩

end Papers.arxiv_2309_08055
