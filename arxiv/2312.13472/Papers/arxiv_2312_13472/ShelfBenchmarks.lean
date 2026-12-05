module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin Zheng, "Task Planning for Multiple
   Item Insertion using ADMM", arXiv:2312.13472 (v1, 2023-12-20),
   https://arxiv.org/abs/2312.13472. Original paper copyright (c) 2023 Gavin Zheng, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Mathlib.Logic.Embedding.Basic
public import Papers.arxiv_2312_13472.AdmittanceControl
public import Papers.arxiv_2312_13472.TaskPlanning

import Mathlib.Algebra.Order.Star.Real

/-!
# Planted Bookshelf Insertion Solutions, Controller Handoff, and Multi-Item Benchmarks

This module establishes book-removal feasibility preservation, constructive $N$-book upright shelf
configurations, removal-reinsertion certificates, global MINLP/MPCC optimality and ADMM consensus
fixed points, high-level planner to low-level admittance trajectory tracking handoff, and concrete
$4$-, $6$-, and $8$-book shelf insertion benchmarks under standard Lean axioms for Gavin Zheng,
*Task Planning for Multiple Item Insertion using ADMM*, `arXiv:2312.13472v1`.

## Main declarations

* `Papers.arxiv_2312_13472.restrictShelfTaskSpec`,
  `Papers.arxiv_2312_13472.restrictShelfTrajectoryPlan`,
  `Papers.arxiv_2312_13472.isShelfPlanFeasible_restrict_of_floorSupported`:
  restriction of an $N$-item task specification and trajectory plan along an injective item
  embedding `Fin M ↪ Fin N`, preserving feasibility on floor-supported configurations.
* `Papers.arxiv_2312_13472.plantedShelfSpec`,
  `Papers.arxiv_2312_13472.plantedShelfPlan`,
  `Papers.arxiv_2312_13472.isShelfPlanFeasible_plantedShelfPlan`,
  `Papers.arxiv_2312_13472.planted_removal_reinsertion_feasible`,
  `Papers.arxiv_2312_13472.plantedShelfPlan_admm_fixedPoint`:
  constructive $N$-book upright shelf layout generator, removal-reinsertion feasibility guarantee,
  global MINLP and MPCC optimality, and ADMM consensus MIP/NLP subproblem optimality.
* `Papers.arxiv_2312_13472.planner_admittance_tracking_handoff`,
  `Papers.arxiv_2312_13472.planner_admittance_compliant_handoff`:
  exponential pose and velocity convergence of low-level planar admittance execution trajectories
  toward planned item centroids inside `bookShelf`.
* `Papers.arxiv_2312_13472.IsCertifiedShelfBenchmark`,
  `Papers.arxiv_2312_13472.four_book_shelf_benchmark`,
  `Papers.arxiv_2312_13472.six_book_shelf_benchmark`,
  `Papers.arxiv_2312_13472.eight_book_shelf_benchmark`:
  concrete heterogeneous $4$-, $6$-, and $8$-book shelf insertion benchmarks with positive
  clearance margin $\delta = 1 / 10$ and exact variable/constraint dimension scaling.

## Source correspondence

* Section V-A (`sect_exp.tex`, lines 2, 4–10, Equation (15)): `restrictShelfTaskSpec`,
  `restrictShelfTrajectoryPlan`, `isShelfPlanFeasible_restrict_of_floorSupported`,
  `planted_removal_reinsertion_feasible`, `plantedShelfPlan_admm_fixedPoint`,
  `planner_admittance_tracking_handoff`, and `planner_admittance_compliant_handoff`.
* Section V-A/B (`sect_exp.tex`, lines 12–37, Table I): `IsCertifiedShelfBenchmark`,
  `four_book_shelf_benchmark`, `six_book_shelf_benchmark`, and `eight_book_shelf_benchmark`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_13472

open Filter Matrix Topology

/-! ### Section 1: Removal/Re-Insertion Feasibility, Planted Solutions, and Controller Handoff -/

/-- Restricts an `N`-item task specification along an injective item embedding `e : Fin M ↪ Fin N`.
-/
def restrictShelfTaskSpec {M N : ℕ} (e : Fin M ↪ Fin N) (S : ShelfTaskSpec N) :
    ShelfTaskSpec M where
  W := S.W
  H := S.H
  itemWidth := fun i ↦ S.itemWidth (e i)
  itemHeight := fun i ↦ S.itemHeight (e i)
  δ := S.δ
  grav := fun i ↦ S.grav (e i)
  x₀ := fun i ↦ S.x₀ (e i)
  R₀ := fun i ↦ S.R₀ (e i)
  Wx := S.Wx
  Wθ := S.Wθ

/-- Definitional unfolding of `restrictShelfTaskSpec`. -/
theorem restrictShelfTaskSpec_def {M N : ℕ} (e : Fin M ↪ Fin N) (S : ShelfTaskSpec N) :
    restrictShelfTaskSpec e S =
      { W := S.W, H := S.H, itemWidth := fun i ↦ S.itemWidth (e i),
        itemHeight := fun i ↦ S.itemHeight (e i), δ := S.δ, grav := fun i ↦ S.grav (e i),
        x₀ := fun i ↦ S.x₀ (e i), R₀ := fun i ↦ S.R₀ (e i), Wx := S.Wx, Wθ := S.Wθ } := rfl

/-- Restricts an `N`-item trajectory plan along an injective item embedding `e : Fin M ↪ Fin N`. -/
def restrictShelfTrajectoryPlan {M N T : ℕ} (e : Fin M ↪ Fin N)
    (plan : ShelfTrajectoryPlan N T) : ShelfTrajectoryPlan M T where
  x := fun t i ↦ plan.x t (e i)
  θ := fun t i ↦ plan.θ t (e i)
  R := fun t i ↦ plan.R t (e i)
  v := fun t i k ↦ plan.v t (e i) k
  sepNormal := fun t i j ↦ plan.sepNormal t (e i) (e j)
  sepOffset := fun t i j ↦ plan.sepOffset t (e i) (e j)
  rOut := fun t i j ↦ plan.rOut t (e i) (e j)
  fOut := fun t i j ↦ plan.fOut t (e i) (e j)
  rIn := fun t i j ↦ plan.rIn t (e i) (e j)
  fIn := fun t i j ↦ plan.fIn t (e i) (e j)
  rGround := fun t i ↦ plan.rGround t (e i)
  fGround := fun t i ↦ plan.fGround t (e i)
  zPair := fun t i j ↦ plan.zPair t (e i) (e j)
  zGround := fun t i ↦ plan.zGround t (e i)

/-- Definitional unfolding of `restrictShelfTrajectoryPlan`. -/
theorem restrictShelfTrajectoryPlan_def {M N T : ℕ} (e : Fin M ↪ Fin N)
    (plan : ShelfTrajectoryPlan N T) :
    restrictShelfTrajectoryPlan e plan =
      { x := fun t i ↦ plan.x t (e i), θ := fun t i ↦ plan.θ t (e i),
        R := fun t i ↦ plan.R t (e i), v := fun t i k ↦ plan.v t (e i) k,
        sepNormal := fun t i j ↦ plan.sepNormal t (e i) (e j),
        sepOffset := fun t i j ↦ plan.sepOffset t (e i) (e j),
        rOut := fun t i j ↦ plan.rOut t (e i) (e j),
        fOut := fun t i j ↦ plan.fOut t (e i) (e j),
        rIn := fun t i j ↦ plan.rIn t (e i) (e j),
        fIn := fun t i j ↦ plan.fIn t (e i) (e j),
        rGround := fun t i ↦ plan.rGround t (e i),
        fGround := fun t i ↦ plan.fGround t (e i),
        zPair := fun t i j ↦ plan.zPair t (e i) (e j),
        zGround := fun t i ↦ plan.zGround t (e i) } := rfl

/-- **Floor-supported book-removal feasibility theorem**: on any feasible `N`-item configuration
with zero inter-item contact forces (`fOut = 0`, `fIn = 0`) and zero pairwise collision indicators
(`zPair = 0`), restricting to any `M`-item subset `e : Fin M ↪ Fin N` preserves full feasibility. -/
theorem isShelfPlanFeasible_restrict_of_floorSupported {M N T : ℕ} (e : Fin M ↪ Fin N)
    {S : ShelfTaskSpec N} {plan : ShelfTrajectoryPlan N T} (hFeas : IsShelfPlanFeasible S plan)
    (hfOut : plan.fOut = 0) (hfIn : plan.fIn = 0) (hzPair : plan.zPair = 0) :
    IsShelfPlanFeasible (restrictShelfTaskSpec e S) (restrictShelfTrajectoryPlan e plan) := by
  rw [isShelfPlanFeasible_iff] at hFeas ⊢
  intro t
  have ht := isShelfStepFeasible_iff.mp (hFeas t)
  rw [isShelfStepFeasible_iff]
  refine ⟨⟨fun i j ↦ ht.1.1 (e i) (e j), fun i ↦ ht.1.2 (e i)⟩,
    fun i k ↦ ht.2.1 (e i) k, fun i ↦ ht.2.2.1 (e i),
    ⟨fun i ↦ ht.2.2.2.1.1 (e i), fun i ↦ ht.2.2.2.1.2.1 (e i),
      fun i ↦ ht.2.2.2.1.2.2.1 (e i), fun i ↦ ht.2.2.2.1.2.2.2 (e i)⟩,
    fun i j hij ↦ ht.2.2.2.2.1 (e i) (e j) (e.injective.ne hij), ?_, ?_⟩
  · rw [isSingleEnvEquilibrium_iff]
    intro i
    have hEq := (isSingleEnvEquilibrium_iff.mp ht.2.2.2.2.2.1) (e i)
    simp only [restrictShelfTrajectoryPlan, restrictShelfTaskSpec, hfOut, hfIn, Pi.zero_apply,
      add_zero, Finset.sum_const_zero, zero_add, planarCross_zero_right] at hEq ⊢
    exact hEq
  · rw [isUprightRobust_iff]
    intro i hsum
    have hRob := (isUprightRobust_iff.mp ht.2.2.2.2.2.2) (e i)
    simp only [restrictShelfTrajectoryPlan, contactActivitySum_def, hzPair, Pi.zero_apply,
      add_zero, Finset.sum_const_zero, zero_add] at hsum hRob ⊢
    exact hRob hsum

/-- Horizontal left-edge abscissa of book `i` in a planted `N`-book upright shelf layout with
half-clearance margin `δ` and widths `w`. -/
noncomputable def plantedBookLeftEdge {N : ℕ} (δ : ℝ) (w : Fin N → ℝ) (i : Fin N) : ℝ :=
  δ + ∑ s ∈ Finset.Iio i, (w s + 2 * δ)

/-- Definitional unfolding of `plantedBookLeftEdge`. -/
theorem plantedBookLeftEdge_def {N : ℕ} (δ : ℝ) (w : Fin N → ℝ) (i : Fin N) :
    plantedBookLeftEdge δ w i = δ + ∑ s ∈ Finset.Iio i, (w s + 2 * δ) := rfl

/-- Centroid of book `i` resting upright on the shelf floor at `(leftEdge + w_i / 2, h_i / 2)`. -/
noncomputable def plantedBookCentroid {N : ℕ} (δ : ℝ) (w h : Fin N → ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  planarVec (plantedBookLeftEdge δ w i + w i / 2) (h i / 2)

/-- Definitional unfolding of `plantedBookCentroid`. -/
theorem plantedBookCentroid_def {N : ℕ} (δ : ℝ) (w h : Fin N → ℝ) (i : Fin N) :
    plantedBookCentroid δ w h i = planarVec (plantedBookLeftEdge δ w i + w i / 2) (h i / 2) := rfl

/-- Directed horizontal unit normal separating upright books `i` and `j`. -/
noncomputable def plantedSepNormal {N : ℕ} (i j : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  if i < j then planarVec 1 0 else planarVec (-1) 0

/-- Definitional unfolding of `plantedSepNormal`. -/
theorem plantedSepNormal_def {N : ℕ} (i j : Fin N) :
    plantedSepNormal i j = if i < j then planarVec 1 0 else planarVec (-1) 0 := rfl

/-- Signed midpoint hyperplane offset separating upright books `i` and `j`. -/
noncomputable def plantedSepOffset {N : ℕ} (δ : ℝ) (w : Fin N → ℝ) (i j : Fin N) : ℝ :=
  if i < j then (plantedBookLeftEdge δ w i + w i + plantedBookLeftEdge δ w j) / 2
  else -((plantedBookLeftEdge δ w j + w j + plantedBookLeftEdge δ w i) / 2)

/-- Definitional unfolding of `plantedSepOffset`. -/
theorem plantedSepOffset_def {N : ℕ} (δ : ℝ) (w : Fin N → ℝ) (i j : Fin N) :
    plantedSepOffset δ w i j =
      if i < j then (plantedBookLeftEdge δ w i + w i + plantedBookLeftEdge δ w j) / 2
      else -((plantedBookLeftEdge δ w j + w j + plantedBookLeftEdge δ w i) / 2) := rfl

/-- Constructive `N`-book upright shelf task specification with floor-supported stored poses. -/
noncomputable def plantedShelfSpec {N : ℕ} (W H δ : ℝ) (w h mg : Fin N → ℝ)
    (Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ) : ShelfTaskSpec N where
  W := W
  H := H
  itemWidth := w
  itemHeight := h
  δ := δ
  grav := fun i ↦ planarVec 0 (-(mg i))
  x₀ := plantedBookCentroid δ w h
  R₀ := fun _ ↦ 1
  Wx := Wx
  Wθ := Wθ

/-- Definitional unfolding of `plantedShelfSpec`. -/
theorem plantedShelfSpec_def {N : ℕ} (W H δ : ℝ) (w h mg : Fin N → ℝ)
    (Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ) :
    plantedShelfSpec W H δ w h mg Wx Wθ =
      { W := W, H := H, itemWidth := w, itemHeight := h, δ := δ,
        grav := fun i ↦ planarVec 0 (-(mg i)), x₀ := plantedBookCentroid δ w h,
        R₀ := fun _ ↦ 1, Wx := Wx, Wθ := Wθ } := rfl

/-- Constructive `T`-step upright floor-supported collision-free `N`-book trajectory plan. -/
noncomputable def plantedShelfPlan {N : ℕ} (T : ℕ) (δ : ℝ) (w h mg : Fin N → ℝ) :
    ShelfTrajectoryPlan N T where
  x := fun _ ↦ plantedBookCentroid δ w h
  θ := fun _ _ ↦ 0
  R := fun _ _ ↦ 1
  v := fun _ i k ↦ rectVertex (plantedBookCentroid δ w h i) 1 (w i) (h i) k
  sepNormal := fun _ ↦ plantedSepNormal
  sepOffset := fun _ ↦ plantedSepOffset δ w
  rOut := 0
  fOut := 0
  rIn := 0
  fIn := 0
  rGround := fun _ i ↦ planarVec 0 (-(h i / 2))
  fGround := fun _ i ↦ planarVec 0 (-(mg i))
  zPair := 0
  zGround := fun _ _ ↦ 1

/-- Definitional unfolding of `plantedShelfPlan`. -/
theorem plantedShelfPlan_def {N : ℕ} (T : ℕ) (δ : ℝ) (w h mg : Fin N → ℝ) :
    plantedShelfPlan T δ w h mg =
      { x := fun _ ↦ plantedBookCentroid δ w h, θ := fun _ _ ↦ 0, R := fun _ _ ↦ 1,
        v := fun _ i k ↦ rectVertex (plantedBookCentroid δ w h i) 1 (w i) (h i) k,
        sepNormal := fun _ ↦ plantedSepNormal, sepOffset := fun _ ↦ plantedSepOffset δ w,
        rOut := 0, fOut := 0, rIn := 0, fIn := 0,
        rGround := fun _ i ↦ planarVec 0 (-(h i / 2)),
        fGround := fun _ i ↦ planarVec 0 (-(mg i)),
        zPair := 0, zGround := fun _ _ ↦ 1 } := rfl

private theorem plantedBookLeftEdge_gap_of_lt {N : ℕ} {δ : ℝ} {w : Fin N → ℝ}
    (hδ : 0 ≤ δ) (hw : ∀ i, 0 ≤ w i) {i j : Fin N} (hij : i < j) :
    plantedBookLeftEdge δ w i + w i + 2 * δ ≤ plantedBookLeftEdge δ w j := by
  rw [plantedBookLeftEdge_def, plantedBookLeftEdge_def]
  have hmem : i ∉ Finset.Iio i := by simp
  have hsub : insert i (Finset.Iio i) ⊆ Finset.Iio j := fun s hs ↦ by
    simp only [Finset.mem_insert, Finset.mem_Iio] at hs ⊢
    exact hs.elim (fun hEq ↦ hEq ▸ hij) fun hsi ↦ hsi.trans hij
  have hsum : (∑ s ∈ Finset.Iio i, (w s + 2 * δ)) + (w i + 2 * δ) ≤
      ∑ s ∈ Finset.Iio j, (w s + 2 * δ) := by
    calc
      (∑ s ∈ Finset.Iio i, (w s + 2 * δ)) + (w i + 2 * δ) =
          ∑ s ∈ insert i (Finset.Iio i), (w s + 2 * δ) := by rw [Finset.sum_insert hmem]; ring
      _ ≤ ∑ s ∈ Finset.Iio j, (w s + 2 * δ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ by linarith [hw s]
  linarith

/-- **Feasibility of `plantedShelfPlan`**: whenever `0 ≤ δ`, book widths are nonnegative, book
heights lie in `[0, H]`, and total padded book width `∑ i, (w i + 2 * δ)` fits in `W`,
`plantedShelfPlan` satisfies `IsShelfPlanFeasible`. -/
theorem isShelfPlanFeasible_plantedShelfPlan {N T : ℕ} {W H δ : ℝ} {w h mg : Fin N → ℝ}
    {Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ} (hδ : 0 ≤ δ) (hw : ∀ i, 0 ≤ w i)
    (hh : ∀ i, 0 ≤ h i ∧ h i ≤ H) (hW : ∑ i : Fin N, (w i + 2 * δ) ≤ W) :
    IsShelfPlanFeasible (plantedShelfSpec W H δ w h mg Wx Wθ) (plantedShelfPlan T δ w h mg) := by
  have hsep_lt : ∀ {i j : Fin N}, i < j →
      AreRectsSeparated (plantedBookCentroid δ w h i) 1 (w i) (h i)
        (plantedBookCentroid δ w h j) 1 (w j) (h j)
        (planarVec 1 0) ((plantedBookLeftEdge δ w i + w i + plantedBookLeftEdge δ w j) / 2)
        δ 0 := fun {i j} hij ↦ by
    have hgap := plantedBookLeftEdge_gap_of_lt hδ hw hij
    convert areRectsSeparated_one_horizontal
      (x₁ := plantedBookCentroid δ w h i) (x₂ := plantedBookCentroid δ w h j)
      (w₁ := w i) (h₁ := h i) (w₂ := w j) (h₂ := h j) (δ := δ) (z := 0) (hw i) (hw j)
      (by simp only [plantedBookCentroid_def, planarVec_apply_zero]; linarith) using 2
    simp only [plantedBookCentroid_def, planarVec_apply_zero]; ring
  rw [isShelfPlanFeasible_iff]
  intro t
  rw [isShelfStepFeasible_iff]
  refine ⟨⟨fun _ _ ↦ Optimization.isBinary_zero, fun _ ↦ Optimization.isBinary_one⟩,
    fun _ _ ↦ rfl, fun i ↦ ?_,
    ⟨fun _ ↦ isProperRotation_one, fun _ ↦ isRightSideUp_one,
      fun _ ↦ (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
        (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)),
      fun _ ↦ rotMat_zero.symm⟩,
    fun i j hij ↦ ?_, isSingleEnvEquilibrium_upright_floor 0 0 h mg,
    isUprightRobust_iff.mpr fun _ _ ↦ rfl⟩
  · change VerticesInShelf W H (rectVertex (plantedBookCentroid δ w h i) 1 (w i) (h i))
    rw [verticesInShelf_one_iff (hw i) (hh i).1]
    simp only [plantedBookCentroid_def, planarVec_apply_zero, planarVec_apply_one]
    have hnn_sum : 0 ≤ ∑ s ∈ Finset.Iio i, (w s + 2 * δ) :=
      Finset.sum_nonneg fun s _ ↦ by linarith [hw s]
    have hleft_nn : 0 ≤ plantedBookLeftEdge δ w i := by rw [plantedBookLeftEdge_def]; linarith
    have hmem : i ∉ Finset.Iio i := by simp
    have hle_univ : ∑ s ∈ insert i (Finset.Iio i), (w s + 2 * δ) ≤ ∑ s : Fin N, (w s + 2 * δ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ ↦ by linarith [hw s]
    rw [Finset.sum_insert hmem] at hle_univ
    have hright_le : plantedBookLeftEdge δ w i + w i ≤ W := by
      rw [plantedBookLeftEdge_def]; linarith
    exact ⟨by linarith, by linarith, by linarith [(hh i).1], by linarith [(hh i).2]⟩
  · change AreRectsSeparated (plantedBookCentroid δ w h i) 1 (w i) (h i)
      (plantedBookCentroid δ w h j) 1 (w j) (h j)
      (plantedSepNormal i j) (plantedSepOffset δ w i j) δ 0
    rw [plantedSepNormal_def, plantedSepOffset_def]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact hsep_lt hlt
    · exact absurd rfl hij
    · have hnlt : ¬ i < j := asymm hgt
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnlt,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnlt]
      simpa using (hsep_lt hgt).symm

/-- `plantedShelfPlan` incurs zero pose-displacement cost relative to `plantedShelfSpec`. -/
@[simp, grind =]
theorem shelfPlanObjective_plantedShelfPlan {N T : ℕ} (W H δ : ℝ) (w h mg : Fin N → ℝ)
    (Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ) :
    shelfPlanObjective (plantedShelfSpec W H δ w h mg Wx Wθ) (plantedShelfPlan T δ w h mg) = 0 := by
  rw [shelfPlanObjective_def]
  exact totalInsertionCost_const_initial T Wx Wθ _ _

/-- **Planted removal and re-insertion feasibility certificate**: removing any book `r` from a
feasible `(M + 1)`-book planted shelf leaves a feasible `M`-book shelf state, while the full
`(M + 1)`-book planted configuration is a globally zero-cost feasible re-insertion solution. -/
theorem planted_removal_reinsertion_feasible {M T : ℕ} {W H δ : ℝ}
    {w h mg : Fin (M + 1) → ℝ} {Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ}
    (hδ : 0 ≤ δ) (hw : ∀ i, 0 ≤ w i) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ H)
    (hW : ∑ i : Fin (M + 1), (w i + 2 * δ) ≤ W) (r : Fin (M + 1)) :
    let S := plantedShelfSpec W H δ w h mg Wx Wθ
    let plan := plantedShelfPlan T δ w h mg
    IsShelfPlanFeasible
        (restrictShelfTaskSpec (Fin.succAboveEmb r) S)
        (restrictShelfTrajectoryPlan (Fin.succAboveEmb r) plan) ∧
      IsShelfPlanFeasible S plan ∧ shelfPlanObjective S plan = 0 := by
  have hFeas := isShelfPlanFeasible_plantedShelfPlan (T := T) (Wx := Wx) (Wθ := Wθ)
    (mg := mg) hδ hw hh hW
  exact ⟨isShelfPlanFeasible_restrict_of_floorSupported (Fin.succAboveEmb r) hFeas rfl rfl rfl,
    hFeas, shelfPlanObjective_plantedShelfPlan W H δ w h mg Wx Wθ⟩

/-- **Global MINLP/MPCC optimality and ADMM consensus fixed-point theorem** for `plantedShelfPlan`:
under positive semidefinite objective weights `(Wx, Wθ)` and penalty matrix `G`, the encoded plan
`yStar := encodeShelfPlan (plantedShelfPlan T δ w h mg)` is simultaneously MINLP-feasible,
MPCC-feasible, a global MINLP and MPCC minimizer with optimal value `0`, an exact zero-tolerance
consensus pair, a fixed point of `admmDualStep 0`, and an exact minimizer of both the MIP and NLP
ADMM subproblems. -/
theorem plantedShelfPlan_admm_fixedPoint {N T : ℕ} {W H δ : ℝ} {w h mg : Fin N → ℝ}
    {Wx Wθ : Matrix (Fin 2) (Fin 2) ℝ}
    {G : Matrix (Fin (shelfContDim N T + shelfBinDim N T))
      (Fin (shelfContDim N T + shelfBinDim N T)) ℝ}
    (hδ : 0 ≤ δ) (hw : ∀ i, 0 ≤ w i) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ H)
    (hW : ∑ i : Fin N, (w i + 2 * δ) ≤ W)
    (hWx : Wx.PosSemidef) (hWθ : Wθ.PosSemidef) (hG : G.PosSemidef) :
    let S := plantedShelfSpec W H δ w h mg Wx Wθ
    let P := shelfMinlpProblem (T := T) S
    let yStar := encodeShelfPlan (plantedShelfPlan T δ w h mg)
    IsMinlpFeasible P yStar ∧ IsMpccFeasible P yStar ∧ P.fObj yStar = 0 ∧
      IsMinOn P.fObj {y | IsMinlpFeasible P y} yStar ∧
      IsMinOn P.fObj {y | IsMpccFeasible P y} yStar ∧
      IsConsensusPair 0 yStar yStar ∧
      IsMipStepMin P G yStar 0 yStar ∧ IsNlpStepMin P G yStar 0 yStar ∧
      admmDualStep 0 yStar yStar = 0 := by
  let S := plantedShelfSpec W H δ w h mg Wx Wθ
  let P := shelfMinlpProblem (T := T) S
  let yStar := encodeShelfPlan (plantedShelfPlan T δ w h mg)
  have hFeasPlan : IsShelfPlanFeasible S (plantedShelfPlan T δ w h mg) :=
    isShelfPlanFeasible_plantedShelfPlan hδ hw hh hW
  have hMinlp : IsMinlpFeasible P yStar := isMinlpFeasible_encodeShelfPlan_iff.mpr hFeasPlan
  have hMpcc : IsMpccFeasible P yStar := isMpccFeasible_iff_isMinlpFeasible.mpr hMinlp
  have hObjStar : P.fObj yStar = 0 := by
    dsimp only [P, yStar, S]
    rw [shelfMinlpProblem_fObj_encodeShelfPlan, shelfPlanObjective_plantedShelfPlan]
  have hObjNonneg : ∀ y, 0 ≤ P.fObj y := fun y ↦ by
    dsimp only [P]
    rw [shelfMinlpProblem_fObj_apply]
    exact shelfPlanObjective_nonneg hWx hWθ (decodeShelfPlan y)
  have hMinMinlp : IsMinOn P.fObj {y | IsMinlpFeasible P y} yStar :=
    isMinOn_iff.mpr fun y _ ↦ by rw [hObjStar]; exact hObjNonneg y
  have hMinMpcc : IsMinOn P.fObj {y | IsMpccFeasible P y} yStar :=
    isMinOn_mpcc_iff_isMinOn_minlp.mpr hMinMinlp
  refine ⟨hMinlp, hMpcc, hObjStar, hMinMinlp, hMinMpcc,
    by simp [isConsensusPair_iff], ?_, ?_, admmDualStep_self 0 yStar⟩
  · rw [isMipStepMin_iff, isMinOn_iff]; intro y _
    simp only [mipSubObj_apply, add_zero, sub_self, metricNormSq_zero]
    have hnnG : 0 ≤ metricNormSq G (y - yStar) := metricNormSq_nonneg_of_posSemidef hG (y - yStar)
    have hnnF : 0 ≤ P.fObj y := hObjNonneg y
    dsimp only [P, yStar, S] at hObjStar hnnG hnnF ⊢; linarith
  · rw [isNlpStepMin_iff, isMinOn_iff]; intro y _
    simp only [nlpSubObj_apply, add_zero, sub_self, metricNormSq_zero]
    have hnnG : 0 ≤ metricNormSq G (y - yStar) := metricNormSq_nonneg_of_posSemidef hG (y - yStar)
    have hnnF : 0 ≤ P.fObj y := hObjNonneg y
    dsimp only [P, yStar, S] at hObjStar hnnG hnnF ⊢; linarith

/-- **High-level planner to low-level admittance controller tracking handoff**: given any feasible
shelf plan `plan`, step `t : Fin T`, target item `i₀ : Fin N` (`0 ≤ itemWidth i₀`,
`0 ≤ itemHeight i₀`), and planar admittance controller `C : AdmittanceGains 2` with positive
definite `(Md, Dd, Kd)` whose reference pose is set to the planned target centroid
`C.x₀ = plan.x t i₀`, the target centroid lies inside `bookShelf S.W S.H` and every executed
trajectory under the reference wrench converges exponentially in pose and velocity to `plan.x t i₀`.
-/
theorem planner_admittance_tracking_handoff {N T : ℕ} {S : ShelfTaskSpec N}
    {plan : ShelfTrajectoryPlan N T} (hFeas : IsShelfPlanFeasible S plan)
    (t : Fin T) {i₀ : Fin N} (hwi : 0 ≤ S.itemWidth i₀) (hhi : 0 ≤ S.itemHeight i₀)
    {C : AdmittanceGains 2} (hRef : C.x₀ = plan.x t i₀)
    (hMd : C.Md.PosDef) (hDd : C.Dd.PosDef) (hKd : C.Kd.PosDef)
    {xExec : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hTraj : IsAdmittanceTrajectory C (fun _ ↦ C.Fref) xExec) :
    plan.x t i₀ ∈ bookShelf S.W S.H ∧
      Tendsto xExec atTop (𝓝 (plan.x t i₀)) ∧
      Tendsto (deriv xExec) atTop (𝓝 0) ∧
      ∃ M α : ℝ, 0 < M ∧ 0 < α ∧ ∀ {s₀ s : ℝ}, s₀ ≤ s →
        ‖xExec s - plan.x t i₀‖ ^ 2 + ‖deriv xExec s‖ ^ 2 ≤
          M * Real.exp (-α * (s - s₀)) *
            (‖xExec s₀ - plan.x t i₀‖ ^ 2 + ‖deriv xExec s₀‖ ^ 2) := by
  have hEq : admittanceEquilibrium C C.Fref = plan.x t i₀ := by
    rw [admittanceEquilibrium_self, hRef]
  obtain ⟨M, α, hM, hα, hdecay⟩ := exists_admittance_exp_decay hMd hDd hKd
  refine ⟨hFeas.centroid_mem_bookShelf t hwi hhi, ?_, hTraj.tendsto_deriv_zero hMd hDd hKd,
    M, α, hM, hα, fun {s₀ s} hs ↦ ?_⟩
  · have hlim := hTraj.tendsto_equilibrium hMd hDd hKd
    rwa [hEq] at hlim
  · have hd := hdecay C.Fref xExec hTraj hs
    rwa [hEq] at hd

/-- **Compliant force-control pushing handoff**: during constant-wrench contact pushing `fConst`,
any executed admittance trajectory with setpoint `C.x₀ = plan.x t i₀` and positive definite
`(Md, Dd, Kd)` converges exponentially to the compliant equilibrium offset from `plan.x t i₀`. -/
theorem planner_admittance_compliant_handoff {N T : ℕ} {S : ShelfTaskSpec N}
    {plan : ShelfTrajectoryPlan N T} (hFeas : IsShelfPlanFeasible S plan)
    (t : Fin T) {i₀ : Fin N} (hwi : 0 ≤ S.itemWidth i₀) (hhi : 0 ≤ S.itemHeight i₀)
    {C : AdmittanceGains 2} (hRef : C.x₀ = plan.x t i₀)
    (hMd : C.Md.PosDef) (hDd : C.Dd.PosDef) (hKd : C.Kd.PosDef)
    (fConst : EuclideanSpace ℝ (Fin 2)) {xExec : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hTraj : IsAdmittanceTrajectory C (fun _ ↦ fConst) xExec) :
    plan.x t i₀ ∈ bookShelf S.W S.H ∧
      admittanceEquilibrium C fConst =
        plan.x t i₀ +
          Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd⁻¹
            (Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fConst - C.Fref)) ∧
      Tendsto xExec atTop (𝓝 (admittanceEquilibrium C fConst)) ∧
      Tendsto (deriv xExec) atTop (𝓝 0) :=
  ⟨hFeas.centroid_mem_bookShelf t hwi hhi,
    by rw [admittanceEquilibrium_def, hRef],
    hTraj.tendsto_equilibrium hMd hDd hKd,
    hTraj.tendsto_deriv_zero hMd hDd hKd⟩

/-! ### Section 2: Concrete Heterogeneous Multi-Book Shelf Benchmarks (`N = 4, 6, 8`) -/

/-- Complete single-horizon `(M + 1)`-item insertion certificate bundling trajectory feasibility,
MINLP/MPCC feasibility, MICP convexity, full-body shelf containment, pairwise compact disjointness
with `2 * S.δ` Euclidean clearance, ADMM consensus MIP/NLP subproblem optimality and dual fixed
point, global zero-cost MINLP optimality, and `M`-item removal feasibility for every item `r`. -/
def IsCertifiedShelfBenchmark {M : ℕ} (S : ShelfTaskSpec (M + 1))
    (plan : ShelfTrajectoryPlan (M + 1) 1) : Prop :=
  let P := shelfMinlpProblem (T := 1) S
  let yStar := encodeShelfPlan plan
  let shape := fun i : Fin (M + 1) ↦
    itemShape (plan.x 0 i) (plan.R 0 i) (S.itemWidth i) (S.itemHeight i)
  IsShelfPlanFeasible S plan ∧
    IsMinlpFeasible P yStar ∧ IsMpccFeasible P yStar ∧ IsMicpProperty P ∧
    (∀ i, shape i ⊆ bookShelf S.W S.H) ∧
    (∀ i j, i ≠ j → Disjoint (shape i) (shape j) ∧
      ∀ p₁ ∈ shape i, ∀ p₂ ∈ shape j, 2 * S.δ ≤ ‖p₁ - p₂‖) ∧
    IsConsensusPair 0 yStar yStar ∧
    IsMipStepMin P 1 yStar 0 yStar ∧ IsNlpStepMin P 1 yStar 0 yStar ∧
    admmDualStep 0 yStar yStar = 0 ∧ P.fObj yStar = 0 ∧
    IsMinOn P.fObj {y | IsMinlpFeasible P y} yStar ∧
    ∀ r : Fin (M + 1), IsShelfPlanFeasible
      (restrictShelfTaskSpec (Fin.succAboveEmb r) S)
      (restrictShelfTrajectoryPlan (Fin.succAboveEmb r) plan)

/-- Definitional unfolding of `IsCertifiedShelfBenchmark`. -/
theorem isCertifiedShelfBenchmark_def {M : ℕ} (S : ShelfTaskSpec (M + 1))
    (plan : ShelfTrajectoryPlan (M + 1) 1) :
    IsCertifiedShelfBenchmark S plan = (
      let P := shelfMinlpProblem (T := 1) S
      let yStar := encodeShelfPlan plan
      let shape := fun i : Fin (M + 1) ↦
        itemShape (plan.x 0 i) (plan.R 0 i) (S.itemWidth i) (S.itemHeight i)
      IsShelfPlanFeasible S plan ∧
        IsMinlpFeasible P yStar ∧ IsMpccFeasible P yStar ∧ IsMicpProperty P ∧
        (∀ i, shape i ⊆ bookShelf S.W S.H) ∧
        (∀ i j, i ≠ j → Disjoint (shape i) (shape j) ∧
          ∀ p₁ ∈ shape i, ∀ p₂ ∈ shape j, 2 * S.δ ≤ ‖p₁ - p₂‖) ∧
        IsConsensusPair 0 yStar yStar ∧
        IsMipStepMin P 1 yStar 0 yStar ∧ IsNlpStepMin P 1 yStar 0 yStar ∧
        admmDualStep 0 yStar yStar = 0 ∧ P.fObj yStar = 0 ∧
        IsMinOn P.fObj {y | IsMinlpFeasible P y} yStar ∧
        ∀ r : Fin (M + 1), IsShelfPlanFeasible
          (restrictShelfTaskSpec (Fin.succAboveEmb r) S)
          (restrictShelfTrajectoryPlan (Fin.succAboveEmb r) plan)) := rfl

/-- Equivalence characterization of `IsCertifiedShelfBenchmark`. -/
@[simp, grind =]
theorem isCertifiedShelfBenchmark_iff {M : ℕ} {S : ShelfTaskSpec (M + 1)}
    {plan : ShelfTrajectoryPlan (M + 1) 1} :
    IsCertifiedShelfBenchmark S plan ↔
      let P := shelfMinlpProblem (T := 1) S
      let yStar := encodeShelfPlan plan
      let shape := fun i : Fin (M + 1) ↦
        itemShape (plan.x 0 i) (plan.R 0 i) (S.itemWidth i) (S.itemHeight i)
      IsShelfPlanFeasible S plan ∧
        IsMinlpFeasible P yStar ∧ IsMpccFeasible P yStar ∧ IsMicpProperty P ∧
        (∀ i, shape i ⊆ bookShelf S.W S.H) ∧
        (∀ i j, i ≠ j → Disjoint (shape i) (shape j) ∧
          ∀ p₁ ∈ shape i, ∀ p₂ ∈ shape j, 2 * S.δ ≤ ‖p₁ - p₂‖) ∧
        IsConsensusPair 0 yStar yStar ∧
        IsMipStepMin P 1 yStar 0 yStar ∧ IsNlpStepMin P 1 yStar 0 yStar ∧
        admmDualStep 0 yStar yStar = 0 ∧ P.fObj yStar = 0 ∧
        IsMinOn P.fObj {y | IsMinlpFeasible P y} yStar ∧
        ∀ r : Fin (M + 1), IsShelfPlanFeasible
          (restrictShelfTaskSpec (Fin.succAboveEmb r) S)
          (restrictShelfTrajectoryPlan (Fin.succAboveEmb r) plan) := Iff.rfl

/-- Every valid planted `(M + 1)`-book configuration with `0 < δ` satisfies
`IsCertifiedShelfBenchmark`. -/
theorem isCertifiedShelfBenchmark_planted {M : ℕ} {W H δ : ℝ}
    {w h mg : Fin (M + 1) → ℝ} (hδ : 0 < δ) (hw : ∀ i, 0 < w i)
    (hh : ∀ i, 0 < h i ∧ h i ≤ H) (hW : ∑ i : Fin (M + 1), (w i + 2 * δ) ≤ W) :
    IsCertifiedShelfBenchmark
      (plantedShelfSpec W H δ w h mg 1 1) (plantedShelfPlan 1 δ w h mg) := by
  let S := plantedShelfSpec W H δ w h mg 1 1
  let plan := plantedShelfPlan 1 δ w h mg
  have hFeas : IsShelfPlanFeasible S plan :=
    isShelfPlanFeasible_plantedShelfPlan hδ.le (fun i ↦ (hw i).le)
      (fun i ↦ ⟨(hh i).1.le, (hh i).2⟩) hW
  obtain ⟨hMinlp, hMpcc, hObj0, hMinOn, -, hCons, hMipMin, hNlpMin, hDual⟩ :=
    plantedShelfPlan_admm_fixedPoint (T := 1) (G := 1) hδ.le (fun i ↦ (hw i).le)
      (fun i ↦ ⟨(hh i).1.le, (hh i).2⟩) hW
      Matrix.PosDef.one.posSemidef Matrix.PosDef.one.posSemidef Matrix.PosDef.one.posSemidef
  rw [isCertifiedShelfBenchmark_iff]
  refine ⟨hFeas, hMinlp, hMpcc, isMicpProperty_shelfMinlpProblem S,
    fun i ↦ hFeas.itemShape_subset_bookShelf 0 (hw i).le (hh i).1.le,
    fun i j hij ↦ ⟨hFeas.disjoint_itemShape_of_zPair_eq_zero hδ 0 hij rfl
        (hw i).le (hh i).1.le (hw j).le (hh j).1.le,
      hFeas.two_mul_delta_le_norm_sub_of_zPair_eq_zero 0 hij rfl
        (hw i).le (hh i).1.le (hw j).le (hh j).1.le⟩,
    hCons, hMipMin, hNlpMin, hDual, hObj0, hMinOn, fun r ↦ ?_⟩
  exact (planted_removal_reinsertion_feasible (T := 1) (Wx := 1) (Wθ := 1) (mg := mg)
    hδ.le (fun i ↦ (hw i).le) (fun i ↦ ⟨(hh i).1.le, (hh i).2⟩) hW r).1

/-- Concrete 4-book (`3` existing + `1` inserted) heterogeneous shelf specification (`δ = 1 / 10`).
-/
noncomputable def fourBookShelfSpec : ShelfTaskSpec 4 :=
  plantedShelfSpec 6 5 (1 / 10) ![1, 6 / 5, 4 / 5, 1] ![3, 7 / 2, 5 / 2, 4] ![2, 3, 2, 5 / 2] 1 1

/-- Concrete 4-book single-step insertion plan (`T = 1`, `δ = 1 / 10`). -/
noncomputable def fourBookShelfPlan : ShelfTrajectoryPlan 4 1 :=
  plantedShelfPlan 1 (1 / 10) ![1, 6 / 5, 4 / 5, 1] ![3, 7 / 2, 5 / 2, 4] ![2, 3, 2, 5 / 2]

/-- **4-Book Shelf Insertion Benchmark**: `252` continuous variables, `20` binary variables, `164`
convex constraints, `240` nonlinear constraints, positive margin `δ = 1 / 10`, and full
`IsCertifiedShelfBenchmark` certificate. -/
theorem four_book_shelf_benchmark :
    shelfContDim 4 1 = 252 ∧ shelfBinDim 4 1 = 20 ∧
      shelfConvCount 4 1 = 164 ∧ shelfNonlinCount 4 1 = 240 ∧
      fourBookShelfSpec.δ = 1 / 10 ∧
      IsCertifiedShelfBenchmark fourBookShelfSpec fourBookShelfPlan :=
  ⟨rfl, rfl, rfl, rfl, rfl,
    isCertifiedShelfBenchmark_planted (M := 3) (W := 6) (H := 5) (δ := 1 / 10)
      (w := ![1, 6 / 5, 4 / 5, 1]) (h := ![3, 7 / 2, 5 / 2, 4]) (mg := ![2, 3, 2, 5 / 2])
      (by norm_num) (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      (by simp [Fin.sum_univ_four]; norm_num)⟩

/-- Concrete 6-book (`5` existing + `1` inserted) heterogeneous shelf specification (`δ = 1 / 10`).
-/
noncomputable def sixBookShelfSpec : ShelfTaskSpec 6 :=
  plantedShelfSpec 9 5 (1 / 10) ![1, 4 / 5, 6 / 5, 9 / 10, 11 / 10, 1]
    ![3, 7 / 2, 4, 5 / 2, 19 / 5, 3] ![2, 2, 3, 2, 3, 5 / 2] 1 1

/-- Concrete 6-book single-step insertion plan (`T = 1`, `δ = 1 / 10`). -/
noncomputable def sixBookShelfPlan : ShelfTrajectoryPlan 6 1 :=
  plantedShelfPlan 1 (1 / 10) ![1, 4 / 5, 6 / 5, 9 / 10, 11 / 10, 1]
    ![3, 7 / 2, 4, 5 / 2, 19 / 5, 3] ![2, 2, 3, 2, 3, 5 / 2]

/-- **6-Book Shelf Insertion Benchmark**: `510` continuous variables, `42` binary variables, `246`
convex constraints, `480` nonlinear constraints, positive margin `δ = 1 / 10`, and full
`IsCertifiedShelfBenchmark` certificate. -/
theorem six_book_shelf_benchmark :
    shelfContDim 6 1 = 510 ∧ shelfBinDim 6 1 = 42 ∧
      shelfConvCount 6 1 = 246 ∧ shelfNonlinCount 6 1 = 480 ∧
      sixBookShelfSpec.δ = 1 / 10 ∧
      IsCertifiedShelfBenchmark sixBookShelfSpec sixBookShelfPlan :=
  ⟨rfl, rfl, rfl, rfl, rfl,
    isCertifiedShelfBenchmark_planted (M := 5) (W := 9) (H := 5) (δ := 1 / 10)
      (w := ![1, 4 / 5, 6 / 5, 9 / 10, 11 / 10, 1]) (h := ![3, 7 / 2, 4, 5 / 2, 19 / 5, 3])
      (mg := ![2, 2, 3, 2, 3, 5 / 2])
      (by norm_num) (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      (by simp [Fin.sum_univ_six]; norm_num)⟩

/-- Concrete 8-book (`7` existing + `1` inserted) heterogeneous shelf specification (`δ = 1 / 10`).
-/
noncomputable def eightBookShelfSpec : ShelfTaskSpec 8 :=
  plantedShelfSpec 12 5 (1 / 10) ![1, 4 / 5, 6 / 5, 9 / 10, 11 / 10, 1, 7 / 10, 13 / 10]
    ![3, 7 / 2, 4, 5 / 2, 19 / 5, 3, 16 / 5, 4] ![2, 2, 3, 2, 3, 5 / 2, 2, 3] 1 1

/-- Concrete 8-book single-step insertion plan (`T = 1`, `δ = 1 / 10`). -/
noncomputable def eightBookShelfPlan : ShelfTrajectoryPlan 8 1 :=
  plantedShelfPlan 1 (1 / 10) ![1, 4 / 5, 6 / 5, 9 / 10, 11 / 10, 1, 7 / 10, 13 / 10]
    ![3, 7 / 2, 4, 5 / 2, 19 / 5, 3, 16 / 5, 4] ![2, 2, 3, 2, 3, 5 / 2, 2, 3]

/-- **8-Book Shelf Insertion Benchmark**: `856` continuous variables, `72` binary variables, `328`
convex constraints, `800` nonlinear constraints, positive margin `δ = 1 / 10`, and full
`IsCertifiedShelfBenchmark` certificate. -/
theorem eight_book_shelf_benchmark :
    shelfContDim 8 1 = 856 ∧ shelfBinDim 8 1 = 72 ∧
      shelfConvCount 8 1 = 328 ∧ shelfNonlinCount 8 1 = 800 ∧
      eightBookShelfSpec.δ = 1 / 10 ∧
      IsCertifiedShelfBenchmark eightBookShelfSpec eightBookShelfPlan :=
  ⟨rfl, rfl, rfl, rfl, rfl,
    isCertifiedShelfBenchmark_planted (M := 7) (W := 12) (H := 5) (δ := 1 / 10)
      (w := ![1, 4 / 5, 6 / 5, 9 / 10, 11 / 10, 1, 7 / 10, 13 / 10])
      (h := ![3, 7 / 2, 4, 5 / 2, 19 / 5, 3, 16 / 5, 4])
      (mg := ![2, 2, 3, 2, 3, 5 / 2, 2, 3])
      (by norm_num) (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      (by simp [Fin.sum_univ_eight]; norm_num)⟩

end Papers.arxiv_2312_13472
