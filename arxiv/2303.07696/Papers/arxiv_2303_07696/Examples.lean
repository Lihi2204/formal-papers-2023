module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, "Convex Covering
   Using Collections of Convex Polygons and Set Cover", arXiv:2303.07696,
   https://arxiv.org/abs/2303.07696, DOI: https://doi.org/10.4230/LIPIcs.SoCG.2023.67. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07696.Defs
public import Papers.arxiv_2303_07696.BronKerbosch
public import Papers.arxiv_2303_07696.VisibilityBijection
public import Papers.arxiv_2303_07696.CandidateSetsAndBloating
public import Papers.arxiv_2303_07696.Witnesses
public import Papers.arxiv_2303_07696.SetCoverAndSolver

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Witnesses and Verification Examples (`arXiv:2303.07696`)

This module provides unconditional, non-degenerate intended-domain witnesses jointly
inhabiting all paper-local structures and theorem hypotheses from `arXiv:2303.07696`:

* **Non-convex L-shaped simple polygon (`lShapeRegion`)**: a 6-vertex non-convex, hole-free
  planar region `([0, 2] × [0, 1]) ∪ ([0, 1] × [0, 2])` with `TauCeti.filledHull = id`,
  regular closedness `closure (interior lShapeRegion) = lShapeRegion`, an optimal 2-polygon
  convex cover `lShapeCover`, a 2-point exact witness set `lShapeWitnesses`, a 6-line
  bounding arrangement `lShapeLines`, a concrete `IsSetCoverIPFeasible` vector, and a
  2-iteration `ConstraintGenRun`.
* **Polygon with one hole (`holeFramePolygon`)**: verified 8-vertex, 8-edge, non-convex
  `PolygonWithHoles` witness jointly satisfying `candidateSetS1_subset_candidateSetS2` and
  `card_candidateSetS1_le`.

## Main definitions

* `Papers.arxiv_2303_07696.lShapeRegion`, `Papers.arxiv_2303_07696.lShapeCover`,
  `Papers.arxiv_2303_07696.lShapeWitnesses`, `Papers.arxiv_2303_07696.lShapeLines`,
  `Papers.arxiv_2303_07696.lShapeConstraintGenRun`.

## Main results

* `Papers.arxiv_2303_07696.not_convex_lShapeRegion` and
  `Papers.arxiv_2303_07696.filledHull_lShapeRegion`.
* `Papers.arxiv_2303_07696.lShape_joint_witness`: joint non-vacuity witness for
  `IsConvexCover`, `IsExactWitnessSet`, `IsSetCoverIPFeasible`, `IsSMaximalConvexPolygon`,
  line-arrangement regular closedness, and `ConstraintGenRun`.
* `Papers.arxiv_2303_07696.holeFramePolygon_joint_witness`: joint non-vacuity witness for
  `PolygonWithHoles`, `candidateSetS1`, and `candidateSetS2`.
-/

public section

namespace Papers.arxiv_2303_07696

open Bornology Set Topology

/-- Horizontal arm `[0, 2] × [0, 1]` of the L-shaped simple polygon. -/
def lShapeHoriz : Set (EuclideanSpace ℝ (Fin 2)) :=
  axisRect 0 2 0 1

/-- Vertical arm `[0, 1] × [0, 2]` of the L-shaped simple polygon. -/
def lShapeVert : Set (EuclideanSpace ℝ (Fin 2)) :=
  axisRect 0 1 0 2

/-- Non-convex L-shaped simple polygon `([0, 2] × [0, 1]) ∪ ([0, 1] × [0, 2])`. -/
def lShapeRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  lShapeHoriz ∪ lShapeVert

/-- Two-rectangle convex cover of `lShapeRegion`. -/
noncomputable def lShapeCover : Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact {lShapeHoriz, lShapeVert}

/-- Two-point exact witness set `{(3/2, 1/2), (1/2, 3/2)}` for `(lShapeRegion, lShapeCover)`. -/
noncomputable def lShapeWitnesses : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact {pt (3 / 2) (1 / 2), pt (1 / 2) (3 / 2)}

/-- The six vertices of the L-shaped simple polygon. -/
noncomputable def lShapeVertices : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact {pt 0 0, pt 2 0, pt 2 1, pt 1 1, pt 1 2, pt 0 2}

/-- `lShapeRegion` is genuinely non-convex: `(2, 1)` and `(1, 2)` lie in `lShapeRegion`,
while their midpoint `(3/2, 3/2)` does not. -/
theorem not_convex_lShapeRegion : ¬ Convex ℝ lShapeRegion := by
  intro hconv
  have h1 : pt 2 1 ∈ lShapeRegion := Or.inl (mem_axisRect_iff.mpr (by norm_num))
  have h2 : pt 1 2 ∈ lShapeRegion := Or.inr (mem_axisRect_iff.mpr (by norm_num))
  have hmid : (1 / 2 : ℝ) • pt 2 1 + (1 / 2 : ℝ) • pt 1 2 ∈ lShapeRegion :=
    hconv h1 h2 (by norm_num) (by norm_num) (by norm_num)
  rcases hmid with hH | hV
  · rw [lShapeHoriz, mem_axisRect_iff] at hH
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one] at hH
    linarith
  · rw [lShapeVert, mem_axisRect_iff] at hV
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one] at hV
    linarith

/-- `lShapeRegion` is closed. -/
theorem isClosed_lShapeRegion : IsClosed lShapeRegion :=
  (isConvexPolygon_axisRect (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1)).isClosed.union
    (isConvexPolygon_axisRect (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)).isClosed

/-- `lShapeRegion` is regular closed (`closure (interior lShapeRegion) = lShapeRegion`). -/
theorem closure_interior_lShapeRegion : closure (interior lShapeRegion) = lShapeRegion := by
  refine Subset.antisymm (closure_minimal interior_subset isClosed_lShapeRegion) ?_
  intro p hp
  have hrect_reg : ∀ {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁),
      axisRect x₀ x₁ y₀ y₁ ⊆ closure (interior (axisRect x₀ x₁ y₀ y₁)) := by
    intro x₀ x₁ y₀ y₁ hx hy q hq
    rw [mem_axisRect_iff] at hq
    let c := pt ((x₀ + x₁) / 2) ((y₀ + y₁) / 2)
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) • q + (1 / ((n : ℝ) + 2)) • c)
        Filter.atTop (𝓝 q) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) := by
        have hbase : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hshift := hbase.comp (Filter.tendsto_add_atTop_nat 1)
        refine hshift.congr fun n ↦ ?_
        simp only [Function.comp_apply]
        push_cast
        ring
      have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have h2 := (h1.smul (tendsto_const_nhds (x := q))).add (h0.smul (tendsto_const_nhds (x := c)))
      simpa only [one_smul, zero_smul, add_zero] using h2
    refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [interior_axisRect]
    let t : ℝ := 1 / ((n : ℝ) + 2)
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := by
      unfold t; rw [div_lt_one (by positivity)]; linarith
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c, pt_zero, pt_one]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  rcases hp with hH | hV
  · exact closure_mono (interior_mono subset_union_left)
      (hrect_reg (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1) hH)
  · exact closure_mono (interior_mono subset_union_right)
      (hrect_reg (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) hV)

/-- `lShapeRegion` has no holes (`TauCeti.filledHull lShapeRegion = lShapeRegion`). -/
theorem filledHull_lShapeRegion : TauCeti.filledHull lShapeRegion = lShapeRegion := by
  refine Subset.antisymm ?_ TauCeti.subset_filledHull
  intro p hp
  by_contra hpL
  rw [TauCeti.mem_filledHull_iff] at hp
  have hray_unbdd : ∀ d : EuclideanSpace ℝ (Fin 2), d ≠ 0 →
      (∀ t : ℝ, 0 ≤ t → p + t • d ∉ lShapeRegion) → False := by
    intro d hd hray
    let R : Set (EuclideanSpace ℝ (Fin 2)) := (fun t : ℝ ↦ p + t • d) '' Ici 0
    have hR_conn : IsPreconnected R :=
      isPreconnected_Ici.image _
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have hR_sub : R ⊆ lShapeRegionᶜ := by rintro _ ⟨t, ht, rfl⟩; exact hray t ht
    have hR_bdd : IsBounded R :=
      hp.subset (hR_conn.subset_connectedComponentIn ⟨0, le_rfl, by simp⟩ hR_sub)
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall p).mp hR_bdd
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    let t₀ : ℝ := (max C 0 + 1) / ‖d‖
    have ht₀ : 0 ≤ t₀ := div_nonneg (by linarith [le_max_right C 0]) hd_pos.le
    have hmem := hC ⟨t₀, ht₀, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht₀] at hmem
    have hcalc : t₀ * ‖d‖ = max C 0 + 1 := div_mul_cancel₀ _ hd_pos.ne'
    linarith [le_max_left C 0]
  by_cases hx0 : p 0 < 0
  · exact hray_unbdd (pt (-1) 0)
      (fun h ↦ by have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h; simp at this)
      fun t ht hmem ↦ by
        rcases hmem with hH | hV
        · rw [lShapeHoriz, mem_axisRect_iff] at hH
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero] at hH
          linarith
        · rw [lShapeVert, mem_axisRect_iff] at hV
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero] at hV
          linarith
  · push Not at hx0
    by_cases hy0 : p 1 < 0
    · exact hray_unbdd (pt 0 (-1))
        (fun h ↦ by have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h; simp at this)
        fun t ht hmem ↦ by
          rcases hmem with hH | hV
          · rw [lShapeHoriz, mem_axisRect_iff] at hH
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one] at hH
            linarith
          · rw [lShapeVert, mem_axisRect_iff] at hV
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one] at hV
            linarith
    · push Not at hy0
      by_cases hx1 : 1 < p 0
      · by_cases hy1 : 1 < p 1
        · exact hray_unbdd (pt 1 1)
            (fun h ↦ by have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h; simp at this)
            fun t ht hmem ↦ by
              rcases hmem with hH | hV
              · rw [lShapeHoriz, mem_axisRect_iff] at hH
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one] at hH
                linarith
              · rw [lShapeVert, mem_axisRect_iff] at hV
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero] at hV
                linarith
        · push Not at hy1
          have hx2 : 2 < p 0 := by
            by_contra hle; push Not at hle
            exact hpL (Or.inl (mem_axisRect_iff.mpr ⟨hx0, hle, hy0, hy1⟩))
          exact hray_unbdd (pt 1 0)
            (fun h ↦ by have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h; simp at this)
            fun t ht hmem ↦ by
              rcases hmem with hH | hV
              · rw [lShapeHoriz, mem_axisRect_iff] at hH
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero] at hH
                linarith
              · rw [lShapeVert, mem_axisRect_iff] at hV
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero] at hV
                linarith
      · push Not at hx1
        have hy2 : 2 < p 1 := by
          by_contra hle; push Not at hle
          exact hpL (Or.inr (mem_axisRect_iff.mpr ⟨hx0, hx1, hy0, hle⟩))
        exact hray_unbdd (pt 0 1)
          (fun h ↦ by have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h; simp at this)
          fun t ht hmem ↦ by
            rcases hmem with hH | hV
            · rw [lShapeHoriz, mem_axisRect_iff] at hH
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one] at hH
              linarith
            · rw [lShapeVert, mem_axisRect_iff] at hV
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one] at hV
              linarith

/-- `lShapeCover` is a valid 2-polygon convex cover of `lShapeRegion`. -/
theorem isConvexCover_lShapeCover : IsConvexCover lShapeRegion lShapeCover := by
  classical
  rw [isConvexCover_iff]
  refine ⟨fun C hC ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [lShapeCover, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact ⟨isConvexPolygon_axisRect (by norm_num) (by norm_num), subset_union_left⟩
    · exact ⟨isConvexPolygon_axisRect (by norm_num) (by norm_num), subset_union_right⟩
  · rcases hx with hH | hV
    · exact mem_iUnion₂.mpr ⟨lShapeHoriz, by simp [lShapeCover], hH⟩
    · exact mem_iUnion₂.mpr ⟨lShapeVert, by simp [lShapeCover], hV⟩

/-- `lShapeHoriz` and `lShapeVert` are distinct convex polygons. -/
theorem lShapeHoriz_ne_lShapeVert : lShapeHoriz ≠ lShapeVert := by
  intro heq
  have hmem : pt (3 / 2) (1 / 2) ∈ lShapeVert :=
    heq ▸ mem_axisRect_iff.mpr (by norm_num)
  rw [lShapeVert, mem_axisRect_iff] at hmem
  norm_num at hmem

/-- `lShapeWitnesses` is a concrete 2-point exact witness set for `(lShapeRegion, lShapeCover)`. -/
theorem isExactWitnessSet_lShapeWitnesses :
    IsExactWitnessSet lShapeRegion lShapeCover lShapeWitnesses := by
  classical
  rw [isExactWitnessSet_iff]
  refine ⟨?_, fun 𝒮 h𝒮 hWcov ↦ ?_⟩
  · intro w hw
    simp only [lShapeWitnesses, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact Or.inl (mem_axisRect_iff.mpr (by norm_num))
    · exact Or.inr (mem_axisRect_iff.mpr (by norm_num))
  · have hH_in : lShapeHoriz ∈ 𝒮 := by
      have h1 : pt (3 / 2) (1 / 2) ∈ ⋃ C ∈ 𝒮, C := hWcov (by simp [lShapeWitnesses])
      rcases mem_iUnion₂.mp h1 with ⟨C, hCS, hptC⟩
      have hCcov := h𝒮 hCS
      simp only [lShapeCover, Finset.mem_insert, Finset.mem_singleton] at hCcov
      rcases hCcov with rfl | rfl
      · exact hCS
      · rw [lShapeVert, mem_axisRect_iff] at hptC; norm_num at hptC
    have hV_in : lShapeVert ∈ 𝒮 := by
      have h2 : pt (1 / 2) (3 / 2) ∈ ⋃ C ∈ 𝒮, C := hWcov (by simp [lShapeWitnesses])
      rcases mem_iUnion₂.mp h2 with ⟨C, hCS, hptC⟩
      have hCcov := h𝒮 hCS
      simp only [lShapeCover, Finset.mem_insert, Finset.mem_singleton] at hCcov
      rcases hCcov with rfl | rfl
      · rw [lShapeHoriz, mem_axisRect_iff] at hptC; norm_num at hptC
      · exact hCS
    intro x hx
    rcases hx with hH | hV
    · exact mem_iUnion₂.mpr ⟨lShapeHoriz, hH_in, hH⟩
    · exact mem_iUnion₂.mpr ⟨lShapeVert, hV_in, hV⟩

/-- Concrete 2-iteration `ConstraintGenRun` on `(lShapeRegion, lShapeCover)`: iteration 0
starts with a single witness `(3/2, 1/2)` and partial cover `{lShapeHoriz}`, adds the
uncovered witness `(1/2, 3/2)` at iteration 1, and terminates with the optimal 2-polygon
cover `lShapeCover`. -/
noncomputable def lShapeConstraintGenRun : ConstraintGenRun lShapeRegion lShapeCover where
  witnesses := fun k ↦ by
    classical
    exact if k = 0 then {pt (3 / 2) (1 / 2)} else lShapeWitnesses
  candidate := fun k ↦ by
    classical
    exact if k = 0 then {lShapeHoriz} else lShapeCover
  witnesses_subset := fun k ↦ by
    classical
    split_ifs
    · intro x hx
      rw [Finset.coe_singleton, mem_singleton_iff] at hx
      subst hx
      exact Or.inl (mem_axisRect_iff.mpr (by norm_num))
    · exact (isExactWitnessSet_iff.mp isExactWitnessSet_lShapeWitnesses).1
  witnesses_mono := fun k ↦ by
    classical
    cases k with
    | zero =>
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      simp [lShapeWitnesses]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact Subset.rfl
  candidate_subset := fun k ↦ by
    classical
    split_ifs
    · intro C hC
      rw [Finset.mem_singleton.mp hC]
      simp [lShapeCover]
    · exact Subset.rfl
  candidate_covers := fun k ↦ by
    classical
    split_ifs
    · intro x hx
      rw [Finset.coe_singleton, mem_singleton_iff] at hx
      subst hx
      exact mem_iUnion₂.mpr ⟨lShapeHoriz, Finset.mem_singleton_self _,
        mem_axisRect_iff.mpr (by norm_num)⟩
    · exact (isExactWitnessSet_iff.mp isExactWitnessSet_lShapeWitnesses).1.trans
        (isConvexCover_iff.mp isConvexCover_lShapeCover).2
  progress := fun k hnc ↦ by
    classical
    cases k with
    | zero =>
        refine ⟨pt (1 / 2) (3 / 2), by simp [lShapeWitnesses],
          Or.inr (mem_axisRect_iff.mpr (by norm_num)), ?_⟩
        intro hmem
        simp only [↓reduceIte, mem_iUnion, Finset.mem_singleton, exists_prop,
          exists_eq_left] at hmem
        rw [lShapeHoriz, mem_axisRect_iff] at hmem
        norm_num at hmem
    | succ m =>
        exfalso
        apply hnc
        simpa using (isConvexCover_iff.mp isConvexCover_lShapeCover).2

/-- Extended candidate set `V ∪ S₁` for `lShapeRegion`, adding the two maximal-segment
extension endpoints `(0, 1)` and `(1, 0)` (illustrating `main.tex`, Section 2, line 199). -/
noncomputable def lShapeExtendedPoints : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact insert (pt 0 1) (insert (pt 1 0) lShapeVertices)

/-- `lShapeHoriz` is an `lShapeExtendedPoints`-maximal convex polygon inside `lShapeRegion`. -/
theorem isSMaximal_lShapeHoriz :
    IsSMaximalConvexPolygon lShapeRegion
      (lShapeExtendedPoints : Set (EuclideanSpace ℝ (Fin 2))) lShapeHoriz := by
  classical
  have hrect := isConvexPolygon_axisRect (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1)
  rw [isSMaximalConvexPolygon_iff]
  refine ⟨⟨{pt 0 0, pt 2 0, pt 2 1, pt 0 1}, ?_, ?_⟩, subset_union_left, ?_⟩
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [lShapeExtendedPoints, lShapeVertices]
  · refine Subset.antisymm ?_ ?_
    · refine convexHull_min ?_ hrect.convex
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        exact mem_axisRect_iff.mpr (by norm_num)
    · -- Every point of `[0, 2] × [0, 1]` lies in `convexHull ℝ {pt 0 0, pt 2 0, pt 2 1, pt 0 1}`
      -- via two convex combinations along x then y.
      intro p hp
      rw [lShapeHoriz, mem_axisRect_iff] at hp
      let S : Set (EuclideanSpace ℝ (Fin 2)) :=
        ({pt 0 0, pt 2 0, pt 2 1, pt 0 1} : Finset (EuclideanSpace ℝ (Fin 2)))
      have h00 : pt 0 0 ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have h20 : pt 2 0 ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have h21 : pt 2 1 ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have h01 : pt 0 1 ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have hconv := convex_convexHull ℝ S
      have hbot : pt (p 0) 0 ∈ convexHull ℝ S := by
        have hcomb := hconv h00 h20 (by linarith : 0 ≤ 1 - p 0 / 2)
          (by linarith : 0 ≤ p 0 / 2) (by ring)
        convert hcomb using 1
        apply plane_ext <;> simp [PiLp.add_apply, PiLp.smul_apply]
      have htop : pt (p 0) 1 ∈ convexHull ℝ S := by
        have hcomb := hconv h01 h21 (by linarith : 0 ≤ 1 - p 0 / 2)
          (by linarith : 0 ≤ p 0 / 2) (by ring)
        convert hcomb using 1
        apply plane_ext <;> simp [PiLp.add_apply, PiLp.smul_apply]
      have hcomb := hconv hbot htop (by linarith : 0 ≤ 1 - p 1) hp.2.2.1 (by ring)
      convert hcomb using 1
      apply plane_ext
      · simp [PiLp.add_apply, PiLp.smul_apply]; ring
      · simp [PiLp.add_apply, PiLp.smul_apply]
  · intro s hs hins
    simp only [lShapeExtendedPoints, lShapeVertices, Finset.coe_insert, Finset.coe_singleton,
      mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_axisRect_iff.mpr (by norm_num)
    · exact mem_axisRect_iff.mpr (by norm_num)
    · exact mem_axisRect_iff.mpr (by norm_num)
    · exact mem_axisRect_iff.mpr (by norm_num)
    · exact mem_axisRect_iff.mpr (by norm_num)
    · exact mem_axisRect_iff.mpr (by norm_num)
    · exfalso
      have hmid : (1 / 2 : ℝ) • pt 1 2 + (1 / 2 : ℝ) • pt 2 1 ∈
          convexHull ℝ (insert (pt 1 2) lShapeHoriz) :=
        convex_convexHull ℝ _
          (subset_convexHull ℝ _ (mem_insert _ _))
          (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_axisRect_iff.mpr (by norm_num))))
          (by norm_num) (by norm_num) (by norm_num)
      rcases hins hmid with hH | hV
      · rw [lShapeHoriz, mem_axisRect_iff] at hH
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one] at hH
        linarith
      · rw [lShapeVert, mem_axisRect_iff] at hV
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one] at hV
        linarith
    · exfalso
      have hq : (1 / 3 : ℝ) • pt 0 2 + (2 / 3 : ℝ) • pt 2 1 ∈
          convexHull ℝ (insert (pt 0 2) lShapeHoriz) :=
        convex_convexHull ℝ _
          (subset_convexHull ℝ _ (mem_insert _ _))
          (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_axisRect_iff.mpr (by norm_num))))
          (by norm_num) (by norm_num) (by norm_num)
      rcases hins hq with hH | hV
      · rw [lShapeHoriz, mem_axisRect_iff] at hH
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one] at hH
        linarith
      · rw [lShapeVert, mem_axisRect_iff] at hV
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one] at hV
        linarith

/-- The 6 boundary lines `x = 0, 1, 2` and `y = 0, 1, 2` forming a finite line arrangement
covering `frontier lShapeRegion ∪ frontier lShapeHoriz ∪ frontier lShapeVert`. -/
def lShapeLines : Fin 6 → AffineLine2D :=
  ![⟨1, 0, 0, Or.inl one_ne_zero⟩,
    ⟨1, 0, -1, Or.inl one_ne_zero⟩,
    ⟨1, 0, -2, Or.inl one_ne_zero⟩,
    ⟨0, 1, 0, Or.inr one_ne_zero⟩,
    ⟨0, 1, -1, Or.inr one_ne_zero⟩,
    ⟨0, 1, -2, Or.inr one_ne_zero⟩]

/-- `lShapeLines` covers `frontier lShapeRegion ∪ ⋃ C ∈ lShapeCover, frontier C`. -/
theorem lShapeLines_covers_frontiers :
    frontier lShapeRegion ∪ (⋃ C ∈ lShapeCover, frontier C) ⊆
      ⋃ i : Fin 6, (lShapeLines i).locus := by
  classical
  have hfr_rect : ∀ {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁),
      frontier (axisRect x₀ x₁ y₀ y₁) ⊆
        {p | p 0 = x₀ ∨ p 0 = x₁ ∨ p 1 = y₀ ∨ p 1 = y₁} := by
    intro x₀ x₁ y₀ y₁ hx hy p hp
    have hcl := (isConvexPolygon_axisRect hx.le hy.le).isClosed
    have hpR : p ∈ axisRect x₀ x₁ y₀ y₁ := by simpa [hcl.closure_eq] using hp.1
    rw [mem_axisRect_iff] at hpR
    by_contra hnot
    simp only [mem_ofPred_eq, not_or] at hnot
    apply hp.2
    rw [interior_axisRect]
    exact ⟨lt_of_le_of_ne hpR.1 (Ne.symm hnot.1), lt_of_le_of_ne hpR.2.1 hnot.2.1,
      lt_of_le_of_ne hpR.2.2.1 (Ne.symm hnot.2.2.1), lt_of_le_of_ne hpR.2.2.2 hnot.2.2.2⟩
  have hfrH : frontier lShapeHoriz ⊆ ⋃ i : Fin 6, (lShapeLines i).locus := by
    intro p hp
    rcases hfr_rect (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1) hp with
      h | h | h | h
    · exact mem_iUnion.mpr ⟨0, by simp [lShapeLines, h]⟩
    · exact mem_iUnion.mpr ⟨2, by simp [lShapeLines, h]⟩
    · exact mem_iUnion.mpr ⟨3, by simp [lShapeLines, h]⟩
    · exact mem_iUnion.mpr ⟨4, by simp [lShapeLines, h]⟩
  have hfrV : frontier lShapeVert ⊆ ⋃ i : Fin 6, (lShapeLines i).locus := by
    intro p hp
    rcases hfr_rect (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) hp with
      h | h | h | h
    · exact mem_iUnion.mpr ⟨0, by simp [lShapeLines, h]⟩
    · exact mem_iUnion.mpr ⟨1, by simp [lShapeLines, h]⟩
    · exact mem_iUnion.mpr ⟨3, by simp [lShapeLines, h]⟩
    · exact mem_iUnion.mpr ⟨5, by simp [lShapeLines, h]⟩
  intro p hp
  rcases hp with hpL | hpC
  · have hsub : frontier (lShapeHoriz ∪ lShapeVert) ⊆ frontier lShapeHoriz ∪ frontier lShapeVert :=
      (frontier_union_subset lShapeHoriz lShapeVert).trans
        (union_subset_union inter_subset_left inter_subset_right)
    rcases hsub hpL with h | h
    · exact hfrH h
    · exact hfrV h
  · rcases mem_iUnion₂.mp hpC with ⟨C, hC, hpFr⟩
    simp only [lShapeCover, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact hfrH hpFr
    · exact hfrV hpFr

/-- **Joint non-vacuity witness on the non-convex L-shaped simple polygon**:
simultaneously inhabits non-convex hole-free region (`TauCeti.filledHull = id`),
regular closedness, 2-polygon convex cover, 2-point exact witness set, feasible Set Cover IP
vector with objective 2, `(V ∪ S₁)`-maximal convex polygon, 6-line arrangement, and
2-iteration `ConstraintGenRun`. -/
theorem lShape_joint_witness :
    ¬ Convex ℝ lShapeRegion ∧
    TauCeti.filledHull lShapeRegion = lShapeRegion ∧
    IsClosed lShapeRegion ∧
    closure (interior lShapeRegion) = lShapeRegion ∧
    IsConvexCover lShapeRegion lShapeCover ∧
    lShapeCover.card = 2 ∧
    IsExactWitnessSet lShapeRegion lShapeCover lShapeWitnesses ∧
    IsSMaximalConvexPolygon lShapeRegion
      (lShapeExtendedPoints : Set (EuclideanSpace ℝ (Fin 2))) lShapeHoriz ∧
    (∃ x : Set (EuclideanSpace ℝ (Fin 2)) → ℕ,
      IsSetCoverIPFeasible lShapeWitnesses lShapeCover x ∧ ipObjective lShapeCover x = 2) ∧
    (frontier lShapeRegion ∪ (⋃ C ∈ lShapeCover, frontier C) ⊆
      ⋃ i : Fin 6, (lShapeLines i).locus) ∧
    Nonempty (ConstraintGenRun lShapeRegion lShapeCover) := by
  classical
  have hcard2 : lShapeCover.card = 2 := by
    simp [lShapeCover, Finset.card_pair lShapeHoriz_ne_lShapeVert]
  let e := setCoverIPEquivSubcover lShapeWitnesses lShapeCover
  let sol : {𝒮 // 𝒮 ⊆ lShapeCover ∧
      (lShapeWitnesses : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ C ∈ 𝒮, C} :=
    ⟨lShapeCover, Subset.rfl, (isExactWitnessSet_iff.mp isExactWitnessSet_lShapeWitnesses).1.trans
      (isConvexCover_iff.mp isConvexCover_lShapeCover).2⟩
  refine ⟨not_convex_lShapeRegion, filledHull_lShapeRegion, isClosed_lShapeRegion,
    closure_interior_lShapeRegion, isConvexCover_lShapeCover, hcard2,
    isExactWitnessSet_lShapeWitnesses, isSMaximal_lShapeHoriz,
    ⟨(e.symm sol).1, (e.symm sol).2, ?_⟩, lShapeLines_covers_frontiers,
    ⟨lShapeConstraintGenRun⟩⟩
  rw [ipObjective_eq_card_setCoverIPEquivSubcover, e.apply_symm_apply]
  exact hcard2

/-- **Joint non-vacuity witness for `PolygonWithHoles` (`holeFramePolygon`)**:
an 8-vertex, 8-edge, 1-hole non-convex polygon satisfying `|S₁| ≤ 16`, `|S₂| ≤ 28`, and
`S₁ ⊆ S₂`. -/
theorem holeFramePolygon_joint_witness :
    holeFramePolygon.holeCount = 1 ∧
    holeFramePolygon.vertexFinset.card = 8 ∧
    Fintype.card holeFramePolygon.EdgeIndex = 8 ∧
    ¬ Convex ℝ holeFramePolygon.region ∧
    (candidateSetS1 holeFramePolygon).card ≤ 16 ∧
    (candidateSetS2 holeFramePolygon).card ≤ 28 ∧
    candidateSetS1 holeFramePolygon ⊆ candidateSetS2 holeFramePolygon := by
  have hcard_e : Fintype.card holeFramePolygon.EdgeIndex = 8 :=
    holeFramePolygon_card_edgeIndex
  have hcard_v : holeFramePolygon.vertexFinset.card = 8 := by
    rw [← holeFramePolygon.card_edgeIndex_eq_card_vertexFinset, hcard_e]
  have hnot_conv : ¬ Convex ℝ holeFramePolygon.region := by
    intro hconv
    have h1 : pt 1 5 ∈ holeFramePolygon.region :=
      mem_holeFramePolygon_region_iff.mpr (by norm_num)
    have h2 : pt 9 5 ∈ holeFramePolygon.region :=
      mem_holeFramePolygon_region_iff.mpr (by norm_num)
    have hmid := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [mem_holeFramePolygon_region_iff] at hmid
    apply hmid.2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
    norm_num
  have hS1 : (candidateSetS1 holeFramePolygon).card ≤ 16 := by
    have := card_candidateSetS1_le holeFramePolygon
    omega
  have hS2 : (candidateSetS2 holeFramePolygon).card ≤ 28 := by
    have := card_candidateSetS2_le holeFramePolygon
    rw [hcard_v] at this
    exact this
  exact ⟨holeFramePolygon_holeCount, hcard_v, hcard_e, hnot_conv, hS1, hS2,
    candidateSetS1_subset_candidateSetS2 holeFramePolygon⟩

end Papers.arxiv_2303_07696

end
