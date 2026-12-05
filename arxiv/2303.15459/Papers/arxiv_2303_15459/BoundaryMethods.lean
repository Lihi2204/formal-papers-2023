module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. W. M. C. Bertens, M. J. H. Anthonissen,
   J. H. M. ten Thije Boonkkamp, W. L. IJzerman, "An Iterative Least-Squares Method for the
   Hyperbolic Monge–Ampère Equation with Transport Boundary Condition", arXiv:2303.15459,
   https://arxiv.org/abs/2303.15459, DOI: https://doi.org/10.1137/22m1543252. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.DialARide.CorridorClustering
public import PaperLib.Topology.PL.Interval
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Boundary Methods and Discrete Grid-Shock Weight for the Hyperbolic Monge-Ampere Solver

Formalization of the boundary optimization methods and discrete grid-shock detection weight for
the iterative least-squares solver of the hyperbolic Monge-Ampere equation with transport boundary
condition (`arXiv:2303.15459`, Section 2.3 and eq. `discont_alpha` of Section 2.4):

1. **Segmented boundary transport**: reduction of the global transport condition
   `m '' bdryX = bdryY` to segment-wise surjectivity `m '' ΓX k = ΓY k`, together with unique
   corner compatibility at adjacent segment intersections.
2. **Projection method (PM) and segmented projection method (SPM)**: clamped segment projection
   via `DialARide.segmentProjParam` and `DialARide.segmentClosestPt`, closed polygonal loop
   indexing, multi-segment nearest-point selection `pmClosestPt` with variational optimality over
   unions of segments, and corner-preserving segmented projection `spmBoundaryApprox`.
3. **Segmented arc length method (SALM)**: discrete segment lengths `segLength`, cumulative arc
   lengths `cumulArcLength`, piecewise-linear unit-speed interpolation `salmInterp` via
   `TauCeti.polygonalInterp`, arc-length rescaling `salmScaledParams`, and boundary target nodes
   `salmNodes` with exact endpoint alignment and polygonal target containment.
4. **Discrete grid-shock indicator**: Euclidean index-neighborhood stencil `gridShockStencil`,
   grid-shock predicate `HasGridShock`, piecewise weight `gridShockWeight` / `gridAlpha`, bounds
   preservation, and exact boundary match behavior.
5. **Planar witnesses**: non-degenerate `EuclideanSpace ℝ (Fin 2)` realizations of segmented
   transport, PM/SALM rescaling, and grid-shock weight switching.

All statements use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_15459

/-! ### Segmented boundary transport and corner compatibility -/

section SegmentedTransport

/-- If boundary sets `bdryX` and `bdryY` are covered by indexed segment families `ΓX` and `ΓY`
and a map `m` satisfies `m '' ΓX k = ΓY k` on every segment, then `m '' bdryX = bdryY`. -/
theorem transportBC_of_segment_surj {E F : Type*} {N_Γ : ℕ}
    {bdryX : Set E} {bdryY : Set F} {ΓX : Fin N_Γ → Set E} {ΓY : Fin N_Γ → Set F}
    {m : E → F}
    (hX : bdryX = ⋃ k, ΓX k) (hY : bdryY = ⋃ k, ΓY k) (hm : ∀ k, m '' ΓX k = ΓY k) :
    m '' bdryX = bdryY := by
  rw [hX, hY, Set.image_iUnion]
  exact Set.iUnion_congr hm

/-- If two segments `ΓX k` and `ΓX k'` meet solely at `cX` and map onto `ΓY k` and `ΓY k'`
meeting solely at `cY`, then `m` sends `cX` to `cY`. -/
theorem corner_map_eq_of_segment_surj {E F : Type*} {N_Γ : ℕ}
    {ΓX : Fin N_Γ → Set E} {ΓY : Fin N_Γ → Set F} {m : E → F}
    {k k' : Fin N_Γ} {cX : E} {cY : F}
    (hΓX : ΓX k ∩ ΓX k' = {cX}) (hΓY : ΓY k ∩ ΓY k' = {cY})
    (hm_k : m '' ΓX k = ΓY k) (hm_k' : m '' ΓX k' = ΓY k') :
    m cX = cY := by
  have hcX : cX ∈ ΓX k ∩ ΓX k' := by rw [hΓX]; exact Set.mem_singleton cX
  have hm_mem : m cX ∈ ΓY k ∩ ΓY k' :=
    ⟨hm_k ▸ ⟨cX, hcX.1, rfl⟩, hm_k' ▸ ⟨cX, hcX.2, rfl⟩⟩
  rw [hΓY, Set.mem_singleton_iff] at hm_mem
  exact hm_mem

/-- Under cyclic boundary segmentation where adjacent segments `k` and `k + 1` intersect at unique
corners `cX k` and `cY k`, segment-wise surjectivity forces `m (cX k) = cY k`. -/
theorem cyclicCorner_map_eq_of_segment_surj {E F : Type*} {N_Γ : ℕ} [NeZero N_Γ]
    {ΓX : Fin N_Γ → Set E} {ΓY : Fin N_Γ → Set F} {m : E → F}
    {cX : Fin N_Γ → E} {cY : Fin N_Γ → F}
    (hΓX : ∀ k, ΓX k ∩ ΓX (k + 1) = {cX k})
    (hΓY : ∀ k, ΓY k ∩ ΓY (k + 1) = {cY k})
    (hm : ∀ k, m '' ΓX k = ΓY k) (k : Fin N_Γ) :
    m (cX k) = cY k :=
  corner_map_eq_of_segment_surj (hΓX k) (hΓY k) (hm k) (hm (k + 1))

/-- Image form of cyclic corner compatibility: segment-wise surjectivity preserves the
intersection set `m '' (ΓX k ∩ ΓX (k + 1)) = ΓY k ∩ ΓY (k + 1)`. -/
theorem cyclicCorner_image_eq {E F : Type*} {N_Γ : ℕ} [NeZero N_Γ]
    {ΓX : Fin N_Γ → Set E} {ΓY : Fin N_Γ → Set F} {m : E → F}
    {cX : Fin N_Γ → E} {cY : Fin N_Γ → F}
    (hΓX : ∀ k, ΓX k ∩ ΓX (k + 1) = {cX k})
    (hΓY : ∀ k, ΓY k ∩ ΓY (k + 1) = {cY k})
    (hm : ∀ k, m '' ΓX k = ΓY k) (k : Fin N_Γ) :
    m '' (ΓX k ∩ ΓX (k + 1)) = ΓY k ∩ ΓY (k + 1) := by
  rw [hΓX k, hΓY k, Set.image_singleton,
    cyclicCorner_map_eq_of_segment_surj hΓX hΓY hm k]

end SegmentedTransport

/-! ### Projection method (PM) and segmented projection method (SPM) -/

section ProjectionMethod

open PaperLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Clamped projection parameter of `m` onto the segment from `a` to `b`. -/
noncomputable def pmProjParam (a b m : E) : ℝ :=
  DialARide.segmentProjParam a b m

/-- Definitional identity for `pmProjParam`. -/
theorem pmProjParam_def (a b m : E) :
    pmProjParam a b m = DialARide.segmentProjParam a b m := by
  rfl

/-- Simplification identity for `pmProjParam`. -/
@[simp, grind =]
theorem pmProjParam_apply (a b m : E) :
    pmProjParam a b m = DialARide.segmentProjParam a b m := by
  rfl

/-- When `a ≠ b`, `pmProjParam a b m` equals `min 1 (max 0 (⟪m - a, b - a⟫_ℝ / ‖b - a‖ ^ 2))`. -/
theorem pmProjParam_of_ne_eq_min_max {a b : E} (hab : a ≠ b) (m : E) :
    pmProjParam a b m =
      min 1 (max 0 (@inner ℝ E _ (m - a) (b - a) / ‖b - a‖ ^ 2)) := by
  rw [pmProjParam_def, DialARide.segmentProjParam_of_ne hab]
  set t : ℝ := @inner ℝ E _ (m - a) (b - a) / ‖b - a‖ ^ 2
  rcases le_total t 0 with ht0 | ht0
  · rw [max_eq_left ht0, min_eq_right (ht0.trans zero_le_one),
      max_eq_left ht0, min_eq_right zero_le_one]
  · rcases le_total t 1 with ht1 | ht1
    · rw [min_eq_right ht1, max_eq_right ht0, min_eq_right ht1]
    · rw [min_eq_left ht1, max_eq_right zero_le_one, max_eq_right ht0, min_eq_left ht1]

/-- The clamped projection parameter lies in `[0, 1]`. -/
theorem pmProjParam_mem_Icc (a b m : E) : pmProjParam a b m ∈ Set.Icc (0 : ℝ) 1 := by
  rw [pmProjParam_def]
  exact DialARide.segmentProjParam_mem_Icc a b m

/-- Closest point to `m` on the closed segment `segment ℝ a b`. -/
noncomputable def pmSegClosest (a b m : E) : E :=
  DialARide.segmentClosestPt a b m

/-- Definitional identity for `pmSegClosest`. -/
theorem pmSegClosest_def (a b m : E) :
    pmSegClosest a b m = DialARide.segmentClosestPt a b m := by
  rfl

/-- Simplification identity for `pmSegClosest`. -/
@[simp, grind =]
theorem pmSegClosest_apply (a b m : E) :
    pmSegClosest a b m = DialARide.segmentClosestPt a b m := by
  rfl

/-- Affine parametrization of `pmSegClosest a b m` along the segment from `a` to `b`. -/
theorem pmSegClosest_eq_line (a b m : E) :
    pmSegClosest a b m = a + pmProjParam a b m • (b - a) := by
  rw [pmSegClosest_def, pmProjParam_def]
  exact DialARide.segmentClosestPt_eq a b m

/-- `pmSegClosest a b m` lies in the closed segment `segment ℝ a b`. -/
theorem pmSegClosest_mem_segment (a b m : E) :
    pmSegClosest a b m ∈ segment ℝ a b := by
  rw [pmSegClosest_def]
  exact DialARide.segmentClosestPt_mem_segment a b m

/-- `dist m (pmSegClosest a b m)` is the least distance from `m` to points of `segment ℝ a b`. -/
theorem pmSegClosest_isClosest (a b m : E) :
    IsLeast ((dist m) '' segment ℝ a b) (dist m (pmSegClosest a b m)) := by
  simpa [pmSegClosest_def, DialARide.pointToSegmentDist_eq] using
    DialARide.isLeast_dist_segment a b m

/-- Cyclic successor node `y (i + 1)` on a closed polygonal curve `y : Fin (N + 1) → F`. -/
def segEndpointNext {F : Type*} {N : ℕ} (y : Fin (N + 1) → F) (i : Fin (N + 1)) : F :=
  y (i + 1)

/-- Definitional expansion of `segEndpointNext`. -/
theorem segEndpointNext_def {F : Type*} {N : ℕ} (y : Fin (N + 1) → F) :
    segEndpointNext y = fun i ↦ y (i + 1) := by
  rfl

/-- Pointwise evaluation of `segEndpointNext`. -/
@[simp, grind =]
theorem segEndpointNext_apply {F : Type*} {N : ℕ} (y : Fin (N + 1) → F) (i : Fin (N + 1)) :
    segEndpointNext y i = y (i + 1) := by
  rfl

/-- At the final node `Fin.last N`, `segEndpointNext y` wraps cyclically back to `y 0`. -/
theorem segEndpointNext_last {F : Type*} {N : ℕ} (y : Fin (N + 1) → F) :
    segEndpointNext y (Fin.last N) = y 0 := by
  rw [segEndpointNext_apply]; congr 1; ext; simp

/-- On interior transitions `k.castSucc`, `segEndpointNext y` agrees with `y k.succ`. -/
theorem segEndpointNext_castSucc {F : Type*} {N : ℕ} (y : Fin (N + 2) → F) (k : Fin (N + 1)) :
    segEndpointNext y k.castSucc = y k.succ := by
  rw [segEndpointNext_apply]; congr 1; ext; simp

/-- Index of a segment in `{0, ..., M}` achieving minimal distance from `m`. -/
noncomputable def pmClosestIndex {M : ℕ} (segStart segEnd : Fin (M + 1) → E) (m : E) :
    Fin (M + 1) :=
  Classical.choose <|
    Finset.univ.exists_min_image
      (fun i : Fin (M + 1) ↦ dist m (pmSegClosest (segStart i) (segEnd i) m))
      Finset.univ_nonempty

/-- Definitional identity for `pmClosestIndex`. -/
theorem pmClosestIndex_def {M : ℕ} (segStart segEnd : Fin (M + 1) → E) (m : E) :
    pmClosestIndex segStart segEnd m =
      Classical.choose
        (Finset.univ.exists_min_image
          (fun i : Fin (M + 1) ↦ dist m (pmSegClosest (segStart i) (segEnd i) m))
          Finset.univ_nonempty) := by
  rfl

/-- Segment `pmClosestIndex segStart segEnd m` minimizes `dist m (pmSegClosest _ _ m)` over
all segments `i : Fin (M + 1)`. -/
theorem pmClosestIndex_min {M : ℕ} (segStart segEnd : Fin (M + 1) → E) (m : E)
    (i : Fin (M + 1)) :
    dist m (pmSegClosest (segStart (pmClosestIndex segStart segEnd m))
        (segEnd (pmClosestIndex segStart segEnd m)) m) ≤
      dist m (pmSegClosest (segStart i) (segEnd i) m) := by
  rw [pmClosestIndex_def]
  exact (Classical.choose_spec
    (Finset.univ.exists_min_image
      (fun j : Fin (M + 1) ↦ dist m (pmSegClosest (segStart j) (segEnd j) m))
      Finset.univ_nonempty)).2 i (Finset.mem_univ i)

/-- Closest point on a finite nonempty family of segments `(segStart i, segEnd i)` to `m`. -/
noncomputable def pmClosestPt {M : ℕ} (segStart segEnd : Fin (M + 1) → E) (m : E) : E :=
  pmSegClosest (segStart (pmClosestIndex segStart segEnd m))
    (segEnd (pmClosestIndex segStart segEnd m)) m

/-- Definitional identity for `pmClosestPt`. -/
theorem pmClosestPt_def {M : ℕ} (segStart segEnd : Fin (M + 1) → E) (m : E) :
    pmClosestPt segStart segEnd m =
      pmSegClosest (segStart (pmClosestIndex segStart segEnd m))
        (segEnd (pmClosestIndex segStart segEnd m)) m := by
  rfl

/-- `pmClosestPt segStart segEnd m` belongs to the union of the target segments. -/
theorem pmClosestPt_mem_union {M : ℕ} (segStart segEnd : Fin (M + 1) → E) (m : E) :
    pmClosestPt segStart segEnd m ∈ ⋃ i : Fin (M + 1), segment ℝ (segStart i) (segEnd i) := by
  rw [pmClosestPt_def]
  exact Set.mem_iUnion.mpr ⟨pmClosestIndex segStart segEnd m, pmSegClosest_mem_segment _ _ m⟩

/-- `dist m (pmClosestPt segStart segEnd m)` is the global minimum distance from `m` to the union
of all segments `segment ℝ (segStart i) (segEnd i)`. -/
theorem pmClosestPt_isLeast {M : ℕ} (segStart segEnd : Fin (M + 1) → E) (m : E) :
    IsLeast ((dist m) '' (⋃ i : Fin (M + 1), segment ℝ (segStart i) (segEnd i)))
      (dist m (pmClosestPt segStart segEnd m)) := by
  refine ⟨⟨pmClosestPt segStart segEnd m, pmClosestPt_mem_union segStart segEnd m, rfl⟩, ?_⟩
  rintro d ⟨z, hz, rfl⟩
  rcases Set.mem_iUnion.mp hz with ⟨i, hzi⟩
  have hseg : dist m (pmSegClosest (segStart i) (segEnd i) m) ≤ dist m z :=
    (pmSegClosest_isClosest (segStart i) (segEnd i) m).2 ⟨z, hzi, rfl⟩
  rw [pmClosestPt_def]
  exact (pmClosestIndex_min segStart segEnd m i).trans hseg

/-- Any point already lying on the union of segments is fixed by `pmClosestPt`. -/
theorem pmClosestPt_eq_self_of_mem_union {M : ℕ} {segStart segEnd : Fin (M + 1) → E} {m : E}
    (hm : m ∈ ⋃ i : Fin (M + 1), segment ℝ (segStart i) (segEnd i)) :
    pmClosestPt segStart segEnd m = m := by
  have hle : dist m (pmClosestPt segStart segEnd m) ≤ dist m m :=
    (pmClosestPt_isLeast segStart segEnd m).2 ⟨m, hm, rfl⟩
  rw [dist_self] at hle
  exact (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm

/-- Closed-loop projection method onto the polygonal cycle defined by `y : Fin (N_b + 1) → E`
with wrap-around edge `(y (Fin.last N_b), y 0)`. -/
noncomputable def pmClosedBoundaryPt {N_b : ℕ} (y : Fin (N_b + 1) → E) (m : E) : E :=
  pmClosestPt y (segEndpointNext y) m

/-- Definitional identity for `pmClosedBoundaryPt`. -/
theorem pmClosedBoundaryPt_def {N_b : ℕ} (y : Fin (N_b + 1) → E) (m : E) :
    pmClosedBoundaryPt y m = pmClosestPt y (segEndpointNext y) m := by
  rfl

/-- `pmClosedBoundaryPt y m` lies on the closed polygonal loop and attains the minimum distance
from `m` to that loop. -/
theorem pmClosedBoundaryPt_isLeast {N_b : ℕ} (y : Fin (N_b + 1) → E) (m : E) :
    pmClosedBoundaryPt y m ∈ ⋃ i : Fin (N_b + 1), segment ℝ (y i) (segEndpointNext y i) ∧
      IsLeast ((dist m) '' (⋃ i : Fin (N_b + 1), segment ℝ (y i) (segEndpointNext y i)))
        (dist m (pmClosedBoundaryPt y m)) := by
  rw [pmClosedBoundaryPt_def]
  exact ⟨pmClosestPt_mem_union y (segEndpointNext y) m,
    pmClosestPt_isLeast y (segEndpointNext y) m⟩

/-- Segmented projection method on a boundary segment: maps the two segment corners `0` and
`Fin.last (N_m + 1)` explicitly to the target segment endpoints `y 0` and
`y (Fin.last (N_b + 1))`, and projects interior points `m l` onto the open polygonal segment
`y`. -/
noncomputable def spmBoundaryApprox {N_m N_b : ℕ} (y : Fin (N_b + 2) → E)
    (m : Fin (N_m + 2) → E) (l : Fin (N_m + 2)) : E :=
  if l = 0 then y 0
  else if l = Fin.last (N_m + 1) then y (Fin.last (N_b + 1))
  else pmClosestPt (fun k : Fin (N_b + 1) ↦ y k.castSucc)
    (fun k : Fin (N_b + 1) ↦ y k.succ) (m l)

/-- Definitional identity for `spmBoundaryApprox`. -/
theorem spmBoundaryApprox_def {N_m N_b : ℕ} (y : Fin (N_b + 2) → E)
    (m : Fin (N_m + 2) → E) (l : Fin (N_m + 2)) :
    spmBoundaryApprox y m l =
      if l = 0 then y 0
      else if l = Fin.last (N_m + 1) then y (Fin.last (N_b + 1))
      else pmClosestPt (fun k : Fin (N_b + 1) ↦ y k.castSucc)
        (fun k : Fin (N_b + 1) ↦ y k.succ) (m l) := by
  rfl

/-- At the initial corner index `0`, `spmBoundaryApprox` evaluates to `y 0`. -/
@[simp, grind =]
theorem spmBoundaryApprox_zero {N_m N_b : ℕ} (y : Fin (N_b + 2) → E)
    (m : Fin (N_m + 2) → E) :
    spmBoundaryApprox y m 0 = y 0 := by
  rw [spmBoundaryApprox_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- At the terminal corner index `Fin.last (N_m + 1)`, `spmBoundaryApprox` evaluates to
`y (Fin.last (N_b + 1))`. -/
@[simp, grind =]
theorem spmBoundaryApprox_last {N_m N_b : ℕ} (y : Fin (N_b + 2) → E)
    (m : Fin (N_m + 2) → E) :
    spmBoundaryApprox y m (Fin.last (N_m + 1)) = y (Fin.last (N_b + 1)) := by
  have hne : Fin.last (N_m + 1) ≠ 0 := by
    intro h; have hval := congrArg Fin.val h; simp at hval
  rw [spmBoundaryApprox_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Adjacent segments meeting at a shared target corner `cY` agree under `spmBoundaryApprox`. -/
theorem spmBoundaryApprox_corner_compat {N_m1 N_m2 N_b1 N_b2 : ℕ}
    {y1 : Fin (N_b1 + 2) → E} {y2 : Fin (N_b2 + 2) → E}
    (m1 : Fin (N_m1 + 2) → E) (m2 : Fin (N_m2 + 2) → E) {cY : E}
    (hy1 : y1 (Fin.last (N_b1 + 1)) = cY) (hy2 : y2 0 = cY) :
    spmBoundaryApprox y1 m1 (Fin.last (N_m1 + 1)) = cY ∧
      spmBoundaryApprox y2 m2 0 = cY := by
  simp [hy1, hy2]

/-- Every output point `spmBoundaryApprox y m l` lies on the target polygonal segment
`⋃ k, segment ℝ (y k.castSucc) (y k.succ)`. -/
theorem spmBoundaryApprox_mem_polygonal {N_m N_b : ℕ} (y : Fin (N_b + 2) → E)
    (m : Fin (N_m + 2) → E) (l : Fin (N_m + 2)) :
    spmBoundaryApprox y m l ∈
      ⋃ k : Fin (N_b + 1), segment ℝ (y k.castSucc) (y k.succ) := by
  by_cases h0 : l = 0
  · subst h0; rw [spmBoundaryApprox_zero]
    exact Set.mem_iUnion.mpr ⟨0, left_mem_segment ℝ (y 0) (y 1)⟩
  · by_cases hl : l = Fin.last (N_m + 1)
    · subst hl; rw [spmBoundaryApprox_last]
      exact Set.mem_iUnion.mpr
        ⟨Fin.last N_b, by
          simpa [Fin.succ_last] using
            right_mem_segment ℝ (y (Fin.last N_b).castSucc) (y (Fin.last N_b).succ)⟩
    · rw [spmBoundaryApprox_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hl)]
      exact pmClosestPt_mem_union _ _ (m l)

/-- At non-corner indices `l ≠ 0` and `l ≠ Fin.last (N_m + 1)`, `spmBoundaryApprox y m l` attains
the minimal distance from `m l` to the target polygonal segment. -/
theorem spmBoundaryApprox_isLeast_interior {N_m N_b : ℕ} (y : Fin (N_b + 2) → E)
    (m : Fin (N_m + 2) → E) {l : Fin (N_m + 2)} (hl0 : l ≠ 0)
    (hl1 : l ≠ Fin.last (N_m + 1)) :
    IsLeast ((dist (m l)) '' (⋃ k : Fin (N_b + 1), segment ℝ (y k.castSucc) (y k.succ)))
      (dist (m l) (spmBoundaryApprox y m l)) := by
  rw [spmBoundaryApprox_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hl0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hl1)]
  exact pmClosestPt_isLeast _ _ (m l)

end ProjectionMethod

/-! ### Segmented arc length method (SALM) -/

section SegmentedArcLengthMethod

section ArcLengthBasics
variable {E : Type*} [PseudoMetricSpace E]

/-- Euclidean length of the `j`-th polygonal segment connecting `y j.castSucc` to `y j.succ`. -/
noncomputable def segLength {N : ℕ} (y : Fin (N + 2) → E) (j : Fin (N + 1)) : ℝ :=
  dist (y j.castSucc) (y j.succ)

/-- Definitional expansion of `segLength`. -/
theorem segLength_def {N : ℕ} (y : Fin (N + 2) → E) :
    segLength y = fun j ↦ dist (y j.castSucc) (y j.succ) := by
  rfl

/-- Pointwise evaluation of `segLength`. -/
@[simp, grind =]
theorem segLength_apply {N : ℕ} (y : Fin (N + 2) → E) (j : Fin (N + 1)) :
    segLength y j = dist (y j.castSucc) (y j.succ) := by
  rfl

/-- Every segment length is nonnegative. -/
theorem segLength_nonneg {N : ℕ} (y : Fin (N + 2) → E) (j : Fin (N + 1)) :
    0 ≤ segLength y j := by
  rw [segLength_apply]; exact dist_nonneg

/-- Cumulative polygonal arc length along `y` from `y 0` to `y i`. -/
noncomputable def cumulArcLength {N : ℕ} (y : Fin (N + 2) → E) (i : Fin (N + 2)) : ℝ :=
  ∑ j : Fin (N + 1), if (j : ℕ) < (i : ℕ) then segLength y j else 0

/-- Definitional identity for `cumulArcLength`. -/
theorem cumulArcLength_def {N : ℕ} (y : Fin (N + 2) → E) (i : Fin (N + 2)) :
    cumulArcLength y i =
      ∑ j : Fin (N + 1), if (j : ℕ) < (i : ℕ) then segLength y j else 0 := by
  rfl

/-- Cumulative arc length at the starting node `0` vanishes. -/
@[simp, grind =]
theorem cumulArcLength_zero {N : ℕ} (y : Fin (N + 2) → E) :
    cumulArcLength y 0 = 0 := by
  simp [cumulArcLength_def]

/-- Cumulative arc length satisfies the one-step recurrence
`cumulArcLength y j.succ = cumulArcLength y j.castSucc + segLength y j`. -/
theorem cumulArcLength_succ {N : ℕ} (y : Fin (N + 2) → E) (j : Fin (N + 1)) :
    cumulArcLength y j.succ = cumulArcLength y j.castSucc + segLength y j := by
  rw [cumulArcLength_def, cumulArcLength_def]
  have hpoint :
      (fun k : Fin (N + 1) ↦ if (k : ℕ) < (j.succ : ℕ) then segLength y k else 0) =
        fun k : Fin (N + 1) ↦
          (if (k : ℕ) < (j.castSucc : ℕ) then segLength y k else 0) +
            if k = j then segLength y j else 0 := by
    funext k
    by_cases hkj : k = j
    · subst hkj; simp
    · have hval : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hkj (Fin.ext h)
      by_cases hlt : (k : ℕ) < (j.castSucc : ℕ)
      · have hlt' : (k : ℕ) < (j.succ : ℕ) :=
          hlt.trans (by simp [Fin.val_succ, Fin.val_castSucc])
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt' h,
          ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hkj, add_zero]
      · have hlt' : ¬ (k : ℕ) < (j.succ : ℕ) := by
          simp only [Fin.val_succ, Fin.val_castSucc] at hlt ⊢; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt',
          ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
          ite_eq_right_iff.mpr fun h ↦ absurd h hkj, add_zero]
  rw [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- Every cumulative arc length is nonnegative. -/
theorem cumulArcLength_nonneg {N : ℕ} (y : Fin (N + 2) → E) (i : Fin (N + 2)) :
    0 ≤ cumulArcLength y i := by
  rw [cumulArcLength_def]
  exact Finset.sum_nonneg fun j _ ↦ by
    split_ifs
    · exact segLength_nonneg y j
    · exact le_rfl

/-- Cumulative arc length `cumulArcLength y` is monotone along node indices. -/
theorem cumulArcLength_mono {N : ℕ} (y : Fin (N + 2) → E) : Monotone (cumulArcLength y) :=
  Fin.monotone_iff_le_succ.mpr fun j ↦ by
    rw [cumulArcLength_succ]
    exact le_add_of_nonneg_right (segLength_nonneg y j)

/-- Total polygonal arc length `L = cumulArcLength y (Fin.last (N + 1))`. -/
noncomputable def totalArcLength {N : ℕ} (y : Fin (N + 2) → E) : ℝ :=
  cumulArcLength y (Fin.last (N + 1))

/-- Definitional identity for `totalArcLength`. -/
theorem totalArcLength_def {N : ℕ} (y : Fin (N + 2) → E) :
    totalArcLength y = cumulArcLength y (Fin.last (N + 1)) := by
  rfl

/-- `totalArcLength y` equals the sum of all segment lengths `segLength y j`. -/
theorem totalArcLength_eq_sum {N : ℕ} (y : Fin (N + 2) → E) :
    totalArcLength y = ∑ j : Fin (N + 1), segLength y j := by
  rw [totalArcLength_def, cumulArcLength_def]
  exact Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h

/-- Total polygonal arc length is always nonnegative. -/
theorem totalArcLength_nonneg {N : ℕ} (y : Fin (N + 2) → E) :
    0 ≤ totalArcLength y :=
  cumulArcLength_nonneg y (Fin.last (N + 1))

/-- Every cumulative arc length is bounded above by `totalArcLength y`. -/
theorem cumulArcLength_le_totalArcLength {N : ℕ} (y : Fin (N + 2) → E) (i : Fin (N + 2)) :
    cumulArcLength y i ≤ totalArcLength y := by
  rw [totalArcLength_def]
  exact cumulArcLength_mono y (Fin.le_last i)

/-- Arc-length rescaling parameters `s̃_l = (totalArcLength y / totalArcLength m) * s_l`. -/
noncomputable def salmScaledParams {M N : ℕ} (m : Fin (M + 2) → E) (y : Fin (N + 2) → E)
    (l : Fin (M + 2)) : ℝ :=
  (totalArcLength y / totalArcLength m) * cumulArcLength m l

/-- Definitional identity for `salmScaledParams`. -/
theorem salmScaledParams_def {M N : ℕ} (m : Fin (M + 2) → E) (y : Fin (N + 2) → E)
    (l : Fin (M + 2)) :
    salmScaledParams m y l =
      (totalArcLength y / totalArcLength m) * cumulArcLength m l := by
  rfl

/-- When `0 < totalArcLength m`, the rescaled arc-length parameter at `l = 0` vanishes. -/
theorem salmScaledParams_zero {M N : ℕ} {m : Fin (M + 2) → E} (y : Fin (N + 2) → E)
    (hm : 0 < totalArcLength m) :
    salmScaledParams m y 0 = 0 := by
  apply mul_right_cancel₀ hm.ne'
  rw [salmScaledParams_def, mul_right_comm, div_mul_cancel₀ _ hm.ne', cumulArcLength_zero,
    mul_zero, zero_mul]

/-- When `totalArcLength m ≠ 0`, the terminal rescaled parameter equals `totalArcLength y`. -/
theorem salmScaledParams_last {M N : ℕ} {m : Fin (M + 2) → E} (y : Fin (N + 2) → E)
    (hm : totalArcLength m ≠ 0) :
    salmScaledParams m y (Fin.last (M + 1)) = totalArcLength y := by
  rw [salmScaledParams_def, ← totalArcLength_def, div_mul_cancel₀ _ hm]

/-- When `0 < totalArcLength m`, every rescaled arc-length parameter is nonnegative. -/
theorem salmScaledParams_nonneg {M N : ℕ} {m : Fin (M + 2) → E} (y : Fin (N + 2) → E)
    (hm : 0 < totalArcLength m) (l : Fin (M + 2)) :
    0 ≤ salmScaledParams m y l := by
  rw [salmScaledParams_def]
  exact mul_nonneg (div_nonneg (totalArcLength_nonneg y) hm.le) (cumulArcLength_nonneg m l)

/-- When `0 < totalArcLength m`, every rescaled parameter satisfies
`salmScaledParams m y l ≤ totalArcLength y`. -/
theorem salmScaledParams_le_totalArcLength {M N : ℕ} {m : Fin (M + 2) → E}
    (y : Fin (N + 2) → E) (hm : 0 < totalArcLength m) (l : Fin (M + 2)) :
    salmScaledParams m y l ≤ totalArcLength y := by
  rw [salmScaledParams_def]
  have hle :
      (totalArcLength y / totalArcLength m) * cumulArcLength m l ≤
        (totalArcLength y / totalArcLength m) * totalArcLength m :=
    mul_le_mul_of_nonneg_left (cumulArcLength_le_totalArcLength m l)
      (div_nonneg (totalArcLength_nonneg y) hm.le)
  simpa [div_mul_cancel₀ _ hm.ne'] using hle

/-- When `0 < totalArcLength m`, the rescaled arc-length parameters are monotone in `l`. -/
theorem salmScaledParams_mono {M N : ℕ} {m : Fin (M + 2) → E} (y : Fin (N + 2) → E)
    (hm : 0 < totalArcLength m) :
    Monotone (salmScaledParams m y) := by
  intro a b hab
  rw [salmScaledParams_def, salmScaledParams_def]
  exact mul_le_mul_of_nonneg_left (cumulArcLength_mono m hab)
    (div_nonneg (totalArcLength_nonneg y) hm.le)

end ArcLengthBasics

section ArcLengthMetric
variable {E : Type*} [MetricSpace E]

/-- Segment length `segLength y j` is strictly positive whenever adjacent nodes are distinct. -/
theorem segLength_pos {N : ℕ} {y : Fin (N + 2) → E} {j : Fin (N + 1)}
    (hj : y j.castSucc ≠ y j.succ) :
    0 < segLength y j := by
  rw [segLength_apply]
  exact dist_pos.mpr hj

/-- When all adjacent nodes of `y` are distinct, `cumulArcLength y` is strictly monotone. -/
theorem cumulArcLength_strictMono {N : ℕ} {y : Fin (N + 2) → E}
    (hy : ∀ j : Fin (N + 1), y j.castSucc ≠ y j.succ) :
    StrictMono (cumulArcLength y) :=
  Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    rw [cumulArcLength_succ]
    exact lt_add_of_pos_right _ (segLength_pos (hy j))

/-- Total polygonal arc length is strictly positive whenever adjacent nodes are distinct. -/
theorem totalArcLength_pos {N : ℕ} {y : Fin (N + 2) → E}
    (hy : ∀ j : Fin (N + 1), y j.castSucc ≠ y j.succ) :
    0 < totalArcLength y := by
  have hzero_lt : (0 : Fin (N + 2)) < Fin.last (N + 1) :=
    Fin.lt_def.mpr (Nat.zero_lt_succ N)
  simpa [totalArcLength_def] using cumulArcLength_strictMono hy hzero_lt

/-- When adjacent nodes of both `m` and `y` are distinct, `salmScaledParams m y` is strictly
monotone. -/
theorem salmScaledParams_strictMono {M N : ℕ} {m : Fin (M + 2) → E} {y : Fin (N + 2) → E}
    (hm : ∀ j : Fin (M + 1), m j.castSucc ≠ m j.succ)
    (hy : ∀ j : Fin (N + 1), y j.castSucc ≠ y j.succ) :
    StrictMono (salmScaledParams m y) := by
  intro a b hab
  rw [salmScaledParams_def, salmScaledParams_def]
  exact mul_lt_mul_of_pos_left (cumulArcLength_strictMono hm hab)
    (div_pos (totalArcLength_pos hy) (totalArcLength_pos hm))

end ArcLengthMetric

section SalmInterpolation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Piecewise-linear arc-length interpolant `b_int` along polygonal target nodes `y`, realized
via `TauCeti.polygonalInterp`. -/
noncomputable def salmInterp {N : ℕ} (y : Fin (N + 2) → E) : ℝ → E :=
  TauCeti.polygonalInterp (cumulArcLength y) y

/-- Definitional expansion of `salmInterp`. -/
theorem salmInterp_def {N : ℕ} (y : Fin (N + 2) → E) :
    salmInterp y = TauCeti.polygonalInterp (cumulArcLength y) y := by
  rfl

/-- Pointwise evaluation identity for `salmInterp`. -/
@[simp, grind =]
theorem salmInterp_apply {N : ℕ} (y : Fin (N + 2) → E) (t : ℝ) :
    salmInterp y t = TauCeti.polygonalInterp (cumulArcLength y) y t := by
  rfl

/-- Interpolation at cumulative arc-length nodes: `salmInterp y (cumulArcLength y j) = y j`. -/
theorem salmInterp_node {N : ℕ} {y : Fin (N + 2) → E}
    (hy : ∀ j : Fin (N + 1), y j.castSucc ≠ y j.succ) (j : Fin (N + 2)) :
    salmInterp y (cumulArcLength y j) = y j := by
  rw [salmInterp_apply]
  exact TauCeti.polygonalInterp_node (cumulArcLength_strictMono hy) y j

/-- `salmInterp y` is globally continuous on `ℝ`. -/
theorem salmInterp_continuous {N : ℕ} {y : Fin (N + 2) → E}
    (hy : ∀ j : Fin (N + 1), y j.castSucc ≠ y j.succ) :
    Continuous (salmInterp y) := by
  rw [salmInterp_def]
  exact TauCeti.continuous_polygonalInterp (cumulArcLength_strictMono hy) y

/-- Explicit linear interpolation formula for `salmInterp y` on `[t_k, t_{k+1}]`. -/
theorem salmInterp_eq_formula {N : ℕ} {y : Fin (N + 2) → E}
    (hy : ∀ j : Fin (N + 1), y j.castSucc ≠ y j.succ) (k : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (cumulArcLength y k.castSucc) (cumulArcLength y k.succ)) :
    salmInterp y t =
      y k.castSucc +
        ((t - cumulArcLength y k.castSucc) /
          (cumulArcLength y k.succ - cumulArcLength y k.castSucc)) •
            (y k.succ - y k.castSucc) := by
  rw [salmInterp_apply,
    TauCeti.polygonalInterp_eq_secantAffineMap (cumulArcLength_strictMono hy) y k ht,
    TauCeti.secantAffineMap_apply, div_eq_inv_mul]

/-- The image of `[0, totalArcLength y]` under `salmInterp y` is the union of the polygonal
target segments `⋃ k, segment ℝ (y k.castSucc) (y k.succ)`. -/
theorem salmInterp_image_Icc {N : ℕ} {y : Fin (N + 2) → E}
    (hy : ∀ j : Fin (N + 1), y j.castSucc ≠ y j.succ) :
    salmInterp y '' Set.Icc 0 (totalArcLength y) =
      ⋃ k : Fin (N + 1), segment ℝ (y k.castSucc) (y k.succ) := by
  have hs : StrictMono (cumulArcLength y) := cumulArcLength_strictMono hy
  have hsub :
      Order.IsStrictIntervalSubdivision (cumulArcLength y) 0 (totalArcLength y) :=
    Order.isStrictIntervalSubdivision_iff.mpr
      ⟨hs, cumulArcLength_zero y, (totalArcLength_def y).symm⟩
  rw [← hsub.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N),
    Set.image_iUnion]
  refine Set.iUnion_congr fun k ↦ ?_
  rw [salmInterp_def, TauCeti.image_polygonalInterp_Icc hs y k, affineSegment_eq_segment]

/-- Every value `salmInterp y t` for `t ∈ [0, totalArcLength y]` lies on the polygonal target
curve `⋃ k, segment ℝ (y k.castSucc) (y k.succ)`. -/
theorem salmInterp_mem_polygonal {N : ℕ} {y : Fin (N + 2) → E}
    (hy : ∀ j : Fin (N + 1), y j.castSucc ≠ y j.succ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (totalArcLength y)) :
    salmInterp y t ∈ ⋃ k : Fin (N + 1), segment ℝ (y k.castSucc) (y k.succ) := by
  rw [← salmInterp_image_Icc hy]
  exact ⟨t, ht, rfl⟩

/-- On each open arc-length interval `(t_k, t_{k+1})`, `salmInterp y` is differentiable with
unit-speed tangent vector `(dist (y k.succ) (y k.castSucc))⁻¹ • (y k.succ - y k.castSucc)`. -/
theorem salmInterp_hasDerivAt_unit_speed {N : ℕ} {y : Fin (N + 2) → E}
    (hy : ∀ j : Fin (N + 1), y j.castSucc ≠ y j.succ) (k : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ Set.Ioo (cumulArcLength y k.castSucc) (cumulArcLength y k.succ)) :
    HasDerivAt (salmInterp y)
      ((dist (y k.succ) (y k.castSucc))⁻¹ • (y k.succ - y k.castSucc)) t ∧
      ‖(dist (y k.succ) (y k.castSucc))⁻¹ • (y k.succ - y k.castSucc)‖ = 1 := by
  let s := cumulArcLength y
  have hs : StrictMono s := cumulArcLength_strictMono hy
  have hdiff_s : s k.succ - s k.castSucc = dist (y k.succ) (y k.castSucc) := by
    simp only [s]; rw [cumulArcLength_succ, add_sub_cancel_left, segLength_apply, dist_comm]
  have hev :
      salmInterp y =ᶠ[nhds t]
        fun u ↦ y k.castSucc +
          ((s k.succ - s k.castSucc)⁻¹ * (u - s k.castSucc)) • (y k.succ - y k.castSucc) := by
    refine Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun u hu ↦ ?_
    rw [salmInterp_apply,
      TauCeti.polygonalInterp_eq_secantAffineMap hs y k ⟨hu.1.le, hu.2.le⟩,
      TauCeti.secantAffineMap_apply]
  have hscalar :
      HasDerivAt (fun u : ℝ ↦ (s k.succ - s k.castSucc)⁻¹ * (u - s k.castSucc))
        (s k.succ - s k.castSucc)⁻¹ t := by
    simpa using ((hasDerivAt_id t).sub_const (s k.castSucc)).const_mul
      (s k.succ - s k.castSucc)⁻¹
  have hderiv :
      HasDerivAt (salmInterp y)
        ((s k.succ - s k.castSucc)⁻¹ • (y k.succ - y k.castSucc)) t :=
    ((hscalar.smul_const (y k.succ - y k.castSucc)).const_add
      (y k.castSucc)).congr_of_eventuallyEq hev
  rw [hdiff_s] at hderiv
  have hdist_pos : 0 < dist (y k.succ) (y k.castSucc) := dist_pos.mpr (hy k).symm
  have hnorm :
      ‖(dist (y k.succ) (y k.castSucc))⁻¹ • (y k.succ - y k.castSucc)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdist_pos.le), ← dist_eq_norm,
      inv_mul_cancel₀ hdist_pos.ne']
  exact ⟨hderiv, hnorm⟩

/-- SALM boundary target nodes `b_l = b_int(s̃_l)` along the rescaled arc-length parameters. -/
noncomputable def salmNodes {M N : ℕ} (m : Fin (M + 2) → E) (y : Fin (N + 2) → E)
    (l : Fin (M + 2)) : E :=
  salmInterp y (salmScaledParams m y l)

/-- Definitional identity for `salmNodes`. -/
theorem salmNodes_def {M N : ℕ} (m : Fin (M + 2) → E) (y : Fin (N + 2) → E)
    (l : Fin (M + 2)) :
    salmNodes m y l = salmInterp y (salmScaledParams m y l) := by
  rfl

/-- SALM maps the initial source boundary index `0` exactly to `y 0` whenever
`0 < totalArcLength m`. -/
theorem salmNodes_zero {M N : ℕ} {m : Fin (M + 2) → E} {y : Fin (N + 2) → E}
    (hy : ∀ j : Fin (N + 1), y j.castSucc ≠ y j.succ) (hm : 0 < totalArcLength m) :
    salmNodes m y 0 = y 0 := by
  rw [salmNodes_def, salmScaledParams_zero y hm, ← cumulArcLength_zero y, salmInterp_node hy]

/-- SALM maps the terminal source boundary index `Fin.last (M + 1)` exactly to
`y (Fin.last (N + 1))` whenever `0 < totalArcLength m`. -/
theorem salmNodes_last {M N : ℕ} {m : Fin (M + 2) → E} {y : Fin (N + 2) → E}
    (hy : ∀ j : Fin (N + 1), y j.castSucc ≠ y j.succ) (hm : 0 < totalArcLength m) :
    salmNodes m y (Fin.last (M + 1)) = y (Fin.last (N + 1)) := by
  rw [salmNodes_def, salmScaledParams_last y hm.ne', totalArcLength_def y, salmInterp_node hy]

/-- Every SALM target node `salmNodes m y l` lies on the polygonal target boundary
`⋃ k, segment ℝ (y k.castSucc) (y k.succ)`. -/
theorem salmNodes_mem_polygonal {M N : ℕ} {m : Fin (M + 2) → E} {y : Fin (N + 2) → E}
    (hy : ∀ j : Fin (N + 1), y j.castSucc ≠ y j.succ) (hm : 0 < totalArcLength m)
    (l : Fin (M + 2)) :
    salmNodes m y l ∈ ⋃ k : Fin (N + 1), segment ℝ (y k.castSucc) (y k.succ) := by
  rw [salmNodes_def]
  exact salmInterp_mem_polygonal hy
    ⟨salmScaledParams_nonneg y hm l, salmScaledParams_le_totalArcLength y hm l⟩

end SalmInterpolation

end SegmentedArcLengthMethod

/-! ### Discrete grid-shock detection indicator -/

section GridShockIndicator

/-- Interior index-neighborhood stencil `I(i, j)` of grid points `(k, l)` strictly inside the
Cartesian grid `Fin Nx × Fin Ny` within Euclidean index distance `2` of `(i, j)`. -/
def gridShockStencil (Nx Ny : ℕ) (i : Fin Nx) (j : Fin Ny) : Finset (Fin Nx × Fin Ny) :=
  Finset.univ.filter fun p ↦
    0 < p.1.val ∧ p.1.val + 1 < Nx ∧ 0 < p.2.val ∧ p.2.val + 1 < Ny ∧
      ((p.1.val : ℤ) - (i.val : ℤ)) ^ 2 + ((p.2.val : ℤ) - (j.val : ℤ)) ^ 2 ≤ 4

/-- Definitional identity for `gridShockStencil`. -/
theorem gridShockStencil_def (Nx Ny : ℕ) (i : Fin Nx) (j : Fin Ny) :
    gridShockStencil Nx Ny i j =
      Finset.univ.filter fun p ↦
        0 < p.1.val ∧ p.1.val + 1 < Nx ∧ 0 < p.2.val ∧ p.2.val + 1 < Ny ∧
          ((p.1.val : ℤ) - (i.val : ℤ)) ^ 2 + ((p.2.val : ℤ) - (j.val : ℤ)) ^ 2 ≤ 4 := by
  rfl

/-- Membership characterization for `gridShockStencil`. -/
@[grind =]
theorem mem_gridShockStencil_iff {Nx Ny : ℕ} {i : Fin Nx} {j : Fin Ny}
    {p : Fin Nx × Fin Ny} :
    p ∈ gridShockStencil Nx Ny i j ↔
      0 < p.1.val ∧ p.1.val + 1 < Nx ∧ 0 < p.2.val ∧ p.2.val + 1 < Ny ∧
        ((p.1.val : ℤ) - (i.val : ℤ)) ^ 2 + ((p.2.val : ℤ) - (j.val : ℤ)) ^ 2 ≤ 4 := by
  simp [gridShockStencil_def]

/-- Equivalence between `gridShockStencil` membership and the Euclidean norm bound
`‖(!₂[(p.1.val : ℝ), (p.2.val : ℝ)] - !₂[(i.val : ℝ), (j.val : ℝ)])‖ ≤ 2` on interior indices. -/
theorem mem_gridShockStencil_iff_norm_le_two {Nx Ny : ℕ} {i : Fin Nx} {j : Fin Ny}
    {p : Fin Nx × Fin Ny} :
    p ∈ gridShockStencil Nx Ny i j ↔
      0 < p.1.val ∧ p.1.val + 1 < Nx ∧ 0 < p.2.val ∧ p.2.val + 1 < Ny ∧
        ‖(!₂[(p.1.val : ℝ), (p.2.val : ℝ)] : EuclideanSpace ℝ (Fin 2)) -
          !₂[(i.val : ℝ), (j.val : ℝ)]‖ ≤ 2 := by
  rw [mem_gridShockStencil_iff]
  have hnorm :
      ‖(!₂[(p.1.val : ℝ), (p.2.val : ℝ)] : EuclideanSpace ℝ (Fin 2)) -
          !₂[(i.val : ℝ), (j.val : ℝ)]‖ ≤ 2 ↔
        ((p.1.val : ℤ) - (i.val : ℤ)) ^ 2 + ((p.2.val : ℤ) - (j.val : ℤ)) ^ 2 ≤ 4 := by
    have hsq :
        ‖(!₂[(p.1.val : ℝ), (p.2.val : ℝ)] : EuclideanSpace ℝ (Fin 2)) -
            !₂[(i.val : ℝ), (j.val : ℝ)]‖ ^ 2 =
          (((p.1.val : ℤ) - (i.val : ℤ)) ^ 2 + ((p.2.val : ℤ) - (j.val : ℤ)) ^ 2 : ℤ) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [Int.cast_add, Int.cast_pow, Int.cast_sub]
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), hsq]
    norm_num
    exact_mod_cast Iff.rfl
  simp only [hnorm]

/-- Boundary indices are excluded from `gridShockStencil Nx Ny i j`. -/
theorem not_mem_gridShockStencil_of_boundary {Nx Ny : ℕ} {i : Fin Nx} {j : Fin Ny}
    (hb : i.val = 0 ∨ i.val + 1 = Nx ∨ j.val = 0 ∨ j.val + 1 = Ny) :
    (i, j) ∉ gridShockStencil Nx Ny i j := by
  rw [mem_gridShockStencil_iff]
  rintro ⟨h1, h2, h3, h4, -⟩
  dsimp only at h1 h2 h3 h4
  rcases hb with h | h | h | h <;> omega

/-- Grid-shock detection condition at `(i, j)` relative to a stencil: some stencil point
`p ∈ stencil` has `dist (m p.1 p.2) (b i j) < dist (m i j) (b i j)`. -/
def HasGridShock {Nx Ny : ℕ} {E : Type*} [PseudoMetricSpace E]
    (m b : Fin Nx → Fin Ny → E) (stencil : Finset (Fin Nx × Fin Ny))
    (i : Fin Nx) (j : Fin Ny) : Prop :=
  ∃ p ∈ stencil, dist (m p.1 p.2) (b i j) < dist (m i j) (b i j)

/-- Definitional identity for `HasGridShock`. -/
theorem hasGridShock_def {Nx Ny : ℕ} {E : Type*} [PseudoMetricSpace E]
    (m b : Fin Nx → Fin Ny → E) (stencil : Finset (Fin Nx × Fin Ny))
    (i : Fin Nx) (j : Fin Ny) :
    HasGridShock m b stencil i j =
      (∃ p ∈ stencil, dist (m p.1 p.2) (b i j) < dist (m i j) (b i j)) := by
  rfl

/-- Simplification equivalence for `HasGridShock`. -/
@[simp, grind =]
theorem hasGridShock_iff {Nx Ny : ℕ} {E : Type*} [PseudoMetricSpace E]
    (m b : Fin Nx → Fin Ny → E) (stencil : Finset (Fin Nx × Fin Ny))
    (i : Fin Nx) (j : Fin Ny) :
    HasGridShock m b stencil i j ↔
      ∃ p ∈ stencil, dist (m p.1 p.2) (b i j) < dist (m i j) (b i j) := by
  rw [hasGridShock_def]

/-- For a nonempty stencil, `HasGridShock` holds if and only if the minimum stencil distance
`stencil.inf' hne (fun p ↦ dist (m p.1 p.2) (b i j))` is strictly less than
`dist (m i j) (b i j)`. -/
theorem hasGridShock_iff_inf'_lt {Nx Ny : ℕ} {E : Type*} [PseudoMetricSpace E]
    (m b : Fin Nx → Fin Ny → E) {stencil : Finset (Fin Nx × Fin Ny)}
    (hne : stencil.Nonempty) (i : Fin Nx) (j : Fin Ny) :
    HasGridShock m b stencil i j ↔
      stencil.inf' hne (fun p ↦ dist (m p.1 p.2) (b i j)) < dist (m i j) (b i j) := by
  rw [hasGridShock_iff]
  constructor
  · rintro ⟨p, hp, hlt⟩
    exact (Finset.inf'_le (fun q ↦ dist (m q.1 q.2) (b i j)) hp).trans_lt hlt
  · intro hlt
    by_contra hno
    push Not at hno
    exact hlt.not_ge (Finset.le_inf' hne (fun p ↦ dist (m p.1 p.2) (b i j)) hno)

/-- Discontinuous grid-shock boundary weight `α_{ij}`: switches from `α₁` to `α₂` when
`HasGridShock m b stencil i j` holds. -/
noncomputable def gridShockWeight {Nx Ny : ℕ} {E : Type*} [PseudoMetricSpace E]
    (α₁ α₂ : ℝ) (m b : Fin Nx → Fin Ny → E) (stencil : Finset (Fin Nx × Fin Ny))
    (i : Fin Nx) (j : Fin Ny) : ℝ := by
  classical exact if HasGridShock m b stencil i j then α₂ else α₁

/-- Definitional identity for `gridShockWeight`. -/
theorem gridShockWeight_def {Nx Ny : ℕ} {E : Type*} [PseudoMetricSpace E]
    (α₁ α₂ : ℝ) (m b : Fin Nx → Fin Ny → E) (stencil : Finset (Fin Nx × Fin Ny))
    (i : Fin Nx) (j : Fin Ny) :
    gridShockWeight α₁ α₂ m b stencil i j = by
      classical exact if HasGridShock m b stencil i j then α₂ else α₁ := by
  rfl

/-- When `stencil.Nonempty`, `gridShockWeight` equals the `Finset.inf'` piecewise criterion. -/
theorem gridShockWeight_eq_ite_inf' {Nx Ny : ℕ} {E : Type*} [PseudoMetricSpace E]
    (α₁ α₂ : ℝ) (m b : Fin Nx → Fin Ny → E) {stencil : Finset (Fin Nx × Fin Ny)}
    (hne : stencil.Nonempty) (i : Fin Nx) (j : Fin Ny) :
    gridShockWeight α₁ α₂ m b stencil i j = by
      classical
      exact if stencil.inf' hne (fun p ↦ dist (m p.1 p.2) (b i j)) < dist (m i j) (b i j)
        then α₂ else α₁ := by
  classical
  rw [gridShockWeight_def, hasGridShock_iff_inf'_lt m b hne i j]

/-- Under `0 < α₂ < α₁ < 1`, `gridShockWeight` remains in `[α₂, α₁]` and strictly in `(0, 1)`. -/
theorem gridShockWeight_mem_bounds {Nx Ny : ℕ} {E : Type*} [PseudoMetricSpace E]
    {α₁ α₂ : ℝ} (h0 : 0 < α₂) (h12 : α₂ < α₁) (h1 : α₁ < 1)
    (m b : Fin Nx → Fin Ny → E) (stencil : Finset (Fin Nx × Fin Ny))
    (i : Fin Nx) (j : Fin Ny) :
    (α₂ ≤ gridShockWeight α₁ α₂ m b stencil i j ∧
        gridShockWeight α₁ α₂ m b stencil i j ≤ α₁) ∧
      0 < gridShockWeight α₁ α₂ m b stencil i j ∧
        gridShockWeight α₁ α₂ m b stencil i j < 1 := by
  classical
  rw [gridShockWeight_def]
  split_ifs
  · exact ⟨⟨le_rfl, h12.le⟩, h0, h12.trans h1⟩
  · exact ⟨⟨h12.le, le_rfl⟩, h0.trans h12, h1⟩

/-- If `m i j = b i j` (exact boundary match), no grid shock occurs and `gridShockWeight`
equals `α₁`. -/
theorem gridShockWeight_eq_alpha1_of_exact {Nx Ny : ℕ} {E : Type*} [PseudoMetricSpace E]
    (α₁ α₂ : ℝ) {m b : Fin Nx → Fin Ny → E} (stencil : Finset (Fin Nx × Fin Ny))
    {i : Fin Nx} {j : Fin Ny} (hex : m i j = b i j) :
    gridShockWeight α₁ α₂ m b stencil i j = α₁ := by
  classical
  rw [gridShockWeight_def, ite_eq_right_iff]
  rintro ⟨p, -, hlt⟩
  rw [hex, dist_self] at hlt
  exact False.elim (hlt.not_ge dist_nonneg)

/-- When a grid shock is detected (`HasGridShock m b stencil i j`), `gridShockWeight` switches
to `α₂`. -/
theorem gridShockWeight_eq_alpha2_of_shock {Nx Ny : ℕ} {E : Type*} [PseudoMetricSpace E]
    (α₁ α₂ : ℝ) {m b : Fin Nx → Fin Ny → E} {stencil : Finset (Fin Nx × Fin Ny)}
    {i : Fin Nx} {j : Fin Ny} (hshock : HasGridShock m b stencil i j) :
    gridShockWeight α₁ α₂ m b stencil i j = α₂ := by
  classical
  rw [gridShockWeight_def, ite_eq_left_iff]
  intro hnot
  exact False.elim (hnot hshock)

/-- Full grid-point weight `α(x_{ij})` over `Fin Nx × Fin Ny`: equal to `α₁` at strictly interior
grid points and `gridShockWeight α₁ α₂ m b (gridShockStencil Nx Ny i j) i j` on the boundary. -/
noncomputable def gridAlpha {Nx Ny : ℕ} {E : Type*} [PseudoMetricSpace E]
    (α₁ α₂ : ℝ) (m b : Fin Nx → Fin Ny → E) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  if 0 < i.val ∧ i.val + 1 < Nx ∧ 0 < j.val ∧ j.val + 1 < Ny then α₁
  else gridShockWeight α₁ α₂ m b (gridShockStencil Nx Ny i j) i j

/-- Definitional identity for `gridAlpha`. -/
theorem gridAlpha_def {Nx Ny : ℕ} {E : Type*} [PseudoMetricSpace E]
    (α₁ α₂ : ℝ) (m b : Fin Nx → Fin Ny → E) (i : Fin Nx) (j : Fin Ny) :
    gridAlpha α₁ α₂ m b i j =
      if 0 < i.val ∧ i.val + 1 < Nx ∧ 0 < j.val ∧ j.val + 1 < Ny then α₁
      else gridShockWeight α₁ α₂ m b (gridShockStencil Nx Ny i j) i j := by
  rfl

/-- At interior grid points, `gridAlpha` equals `α₁`. -/
theorem gridAlpha_of_interior {Nx Ny : ℕ} {E : Type*} [PseudoMetricSpace E]
    (α₁ α₂ : ℝ) (m b : Fin Nx → Fin Ny → E) {i : Fin Nx} {j : Fin Ny}
    (hint : 0 < i.val ∧ i.val + 1 < Nx ∧ 0 < j.val ∧ j.val + 1 < Ny) :
    gridAlpha α₁ α₂ m b i j = α₁ := by
  rw [gridAlpha_def, ite_eq_left_iff]
  intro hnot
  exact False.elim (hnot hint)

/-- Under `0 < α₂ < α₁ < 1`, `gridAlpha` satisfies `α₂ ≤ gridAlpha ≤ α₁` and `0 < gridAlpha < 1`
at every grid point `(i, j)`. -/
theorem gridAlpha_mem_bounds {Nx Ny : ℕ} {E : Type*} [PseudoMetricSpace E]
    {α₁ α₂ : ℝ} (h0 : 0 < α₂) (h12 : α₂ < α₁) (h1 : α₁ < 1)
    (m b : Fin Nx → Fin Ny → E) (i : Fin Nx) (j : Fin Ny) :
    (α₂ ≤ gridAlpha α₁ α₂ m b i j ∧ gridAlpha α₁ α₂ m b i j ≤ α₁) ∧
      0 < gridAlpha α₁ α₂ m b i j ∧ gridAlpha α₁ α₂ m b i j < 1 := by
  rw [gridAlpha_def]
  split_ifs
  · exact ⟨⟨h12.le, le_rfl⟩, h0.trans h12, h1⟩
  · exact gridShockWeight_mem_bounds h0 h12 h1 m b (gridShockStencil Nx Ny i j) i j

end GridShockIndicator

/-! ### Non-degenerate planar `EuclideanSpace ℝ (Fin 2)` witnesses -/

section PlanarWitnesses

/-- Planar witness of segmented boundary transport and corner compatibility on the four edges
of `[-1, 1]^2` under the hyperbolic saddle gradient `m(x_1, x_2) = (x_1, -x_2)`. -/
theorem transport_square_planar_witness :
    let m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[x 0, -x 1]
    let segX : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) :=
      ![{x | x 0 ∈ Set.Icc (-1) 1 ∧ x 1 = 1},
        {x | x 0 = 1 ∧ x 1 ∈ Set.Icc (-1) 1},
        {x | x 0 ∈ Set.Icc (-1) 1 ∧ x 1 = -1},
        {x | x 0 = -1 ∧ x 1 ∈ Set.Icc (-1) 1}]
    let segY : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) :=
      ![segX 2, segX 1, segX 0, segX 3]
    (∀ k : Fin 4, m '' segX k = segY k) ∧
      m '' (⋃ k : Fin 4, segX k) = ⋃ k : Fin 4, segY k ∧
      segX 0 ∩ segX 1 = {!₂[1, 1]} ∧
      segY 0 ∩ segY 1 = {!₂[1, -1]} ∧
      m (!₂[1, 1]) = !₂[1, -1] := by
  let m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[x 0, -x 1]
  let segX : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![{x | x 0 ∈ Set.Icc (-1) 1 ∧ x 1 = 1},
      {x | x 0 = 1 ∧ x 1 ∈ Set.Icc (-1) 1},
      {x | x 0 ∈ Set.Icc (-1) 1 ∧ x 1 = -1},
      {x | x 0 = -1 ∧ x 1 ∈ Set.Icc (-1) 1}]
  let segY : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![segX 2, segX 1, segX 0, segX 3]
  have hm0 : ∀ x, m x 0 = x 0 := fun _ ↦ rfl
  have hm1 : ∀ x, m x 1 = -x 1 := fun _ ↦ rfl
  have hm_inv : ∀ x, m (m x) = x := fun x ↦ by
    ext i; fin_cases i <;> simp [hm0, hm1]
  have hx0 : ∀ z, z ∈ segX 0 ↔ (-1 ≤ z 0 ∧ z 0 ≤ 1) ∧ z 1 = 1 := fun _ ↦ Iff.rfl
  have hx1 : ∀ z, z ∈ segX 1 ↔ z 0 = 1 ∧ (-1 ≤ z 1 ∧ z 1 ≤ 1) := fun _ ↦ Iff.rfl
  have hx2 : ∀ z, z ∈ segX 2 ↔ (-1 ≤ z 0 ∧ z 0 ≤ 1) ∧ z 1 = -1 := fun _ ↦ Iff.rfl
  have hx3 : ∀ z, z ∈ segX 3 ↔ z 0 = -1 ∧ (-1 ≤ z 1 ∧ z 1 ≤ 1) := fun _ ↦ Iff.rfl
  have hy0 : segY 0 = segX 2 := rfl
  have hy1 : segY 1 = segX 1 := rfl
  have hy2 : segY 2 = segX 0 := rfl
  have hy3 : segY 3 = segX 3 := rfl
  have hm_iff : ∀ k : Fin 4, ∀ x, m x ∈ segY k ↔ x ∈ segX k := by
    intro k x
    fin_cases k
    · change m x ∈ segY 0 ↔ x ∈ segX 0
      rw [hy0, hx2, hx0, hm0, hm1]
      exact ⟨fun h ↦ ⟨h.1, by linarith [h.2]⟩, fun h ↦ ⟨h.1, by linarith [h.2]⟩⟩
    · change m x ∈ segY 1 ↔ x ∈ segX 1
      rw [hy1, hx1, hx1, hm0, hm1]
      exact ⟨fun h ↦ ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩,
        fun h ↦ ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩⟩
    · change m x ∈ segY 2 ↔ x ∈ segX 2
      rw [hy2, hx0, hx2, hm0, hm1]
      exact ⟨fun h ↦ ⟨h.1, by linarith [h.2]⟩, fun h ↦ ⟨h.1, by linarith [h.2]⟩⟩
    · change m x ∈ segY 3 ↔ x ∈ segX 3
      rw [hy3, hx3, hx3, hm0, hm1]
      exact ⟨fun h ↦ ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩,
        fun h ↦ ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩⟩
  have hm_seg : ∀ k : Fin 4, m '' segX k = segY k := by
    intro k
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hm_iff k x).mpr hx
    · intro hy
      refine ⟨m y, (hm_iff k (m y)).mp ?_, hm_inv y⟩
      rwa [hm_inv y]
  have hbc := transportBC_of_segment_surj rfl rfl hm_seg
  have hcX : segX 0 ∩ segX 1 = {!₂[1, 1]} := by
    ext x; constructor
    · rintro ⟨⟨_, hx1⟩, ⟨hx0, _⟩⟩
      ext i; fin_cases i <;> simp [hx0, hx1]
    · intro hx; rw [Set.mem_singleton_iff] at hx; subst hx
      simp [segX]
  have hcY : segY 0 ∩ segY 1 = {!₂[1, -1]} := by
    ext y; constructor
    · rintro ⟨⟨_, hy1⟩, ⟨hy0, _⟩⟩
      ext i; fin_cases i <;> simp [hy0, hy1]
    · intro hy; rw [Set.mem_singleton_iff] at hy; subst hy
      simp [segY, segX]
  have hcm := corner_map_eq_of_segment_surj hcX hcY (hm_seg 0) (hm_seg 1)
  exact ⟨hm_seg, hbc, hcX, hcY, hcm⟩

private lemma segLength_fin2_eq {N : ℕ} (y : Fin (N + 2) → EuclideanSpace ℝ (Fin 2))
    (j : Fin (N + 1)) {d : ℝ} (hd : 0 ≤ d)
    (hsq : (y j.castSucc 0 - y j.succ 0) ^ 2 + (y j.castSucc 1 - y j.succ 1) ^ 2 = d ^ 2) :
    segLength y j = d := by
  have h : segLength y j ^ 2 = d ^ 2 := by
    rw [segLength_apply, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simpa [Real.dist_eq, sq_abs] using hsq
  exact (sq_eq_sq₀ (segLength_nonneg y j) hd).mp h

/-- Planar witness for SALM arc-length rescaling and PM projection on an L-shaped polygonal
target boundary `[!₂[0, 0], !₂[3, 0], !₂[3, 4]]` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem salm_pm_planar_witness :
    let y : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[3, 0], !₂[3, 4]]
    let m : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 0], !₂[2, 0]]
    (∀ j : Fin 2, y j.castSucc ≠ y j.succ) ∧
      totalArcLength y = 7 ∧
      totalArcLength m = 2 ∧
      salmNodes m y 0 = !₂[0, 0] ∧
      salmNodes m y 1 = !₂[3, 0.5] ∧
      salmNodes m y 2 = !₂[3, 4] ∧
      pmSegClosest (!₂[(0 : ℝ), 0]) (!₂[(3 : ℝ), 0]) (!₂[(1 : ℝ), 2]) = !₂[(1 : ℝ), 0] := by
  let y : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[3, 0], !₂[3, 4]]
  let m : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 0], !₂[2, 0]]
  have hy_ne : ∀ j : Fin 2, y j.castSucc ≠ y j.succ := by
    intro j hj; fin_cases j
    · have h0 := congrArg (fun v ↦ v 0) hj; norm_num [y] at h0
    · have h1 := congrArg (fun v ↦ v 1) hj; norm_num [y] at h1
  have hy0 : segLength y 0 = 3 := segLength_fin2_eq y 0 (by norm_num) (by norm_num [y])
  have hy1 : segLength y 1 = 4 := segLength_fin2_eq y 1 (by norm_num) (by norm_num [y])
  have hm0 : segLength m 0 = 1 := segLength_fin2_eq m 0 (by norm_num) (by norm_num [m])
  have hm1 : segLength m 1 = 1 := segLength_fin2_eq m 1 (by norm_num) (by norm_num [m])
  have hLy : totalArcLength y = 7 := by
    rw [totalArcLength_eq_sum, Fin.sum_univ_two, hy0, hy1]; norm_num
  have hLm : totalArcLength m = 2 := by
    rw [totalArcLength_eq_sum, Fin.sum_univ_two, hm0, hm1]; norm_num
  have hLpos : 0 < totalArcLength m := by linarith
  have hc1 : cumulArcLength m 1 = 1 := by
    have hs := cumulArcLength_succ m 0
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, cumulArcLength_zero, zero_add] at hs
    exact hs.trans hm0
  have hyt1 : cumulArcLength y 1 = 3 := by
    have hs := cumulArcLength_succ y 0
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, cumulArcLength_zero, zero_add] at hs
    exact hs.trans hy0
  have hyt2 : cumulArcLength y 2 = 7 := by simpa [totalArcLength_def] using hLy
  have h1 : salmNodes m y 1 = !₂[3, 0.5] := by
    have hsp : salmScaledParams m y 1 = 3.5 := by
      rw [salmScaledParams_def, hLy, hLm, hc1]; norm_num
    have hc1s : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
    have hs1 : (1 : Fin 2).succ = (2 : Fin 3) := rfl
    have hmem :
        (3.5 : ℝ) ∈ Set.Icc (cumulArcLength y (1 : Fin 2).castSucc)
          (cumulArcLength y (1 : Fin 2).succ) := by
      rw [hc1s, hs1, hyt1, hyt2]; constructor <;> norm_num
    rw [salmNodes_def, hsp, salmInterp_eq_formula hy_ne 1 hmem, hc1s, hs1, hyt1, hyt2]
    ext i; fin_cases i <;> norm_num [y]
  have hpm : pmSegClosest (!₂[(0 : ℝ), 0]) (!₂[(3 : ℝ), 0]) (!₂[(1 : ℝ), 2]) =
      !₂[(1 : ℝ), 0] := by
    let p0 : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let p1 : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
    let q : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
    change pmSegClosest p0 p1 q = !₂[(1 : ℝ), 0]
    have hne : p0 ≠ p1 := by
      intro h; have h0' := congrArg (fun v ↦ v 0) h; norm_num [p0, p1] at h0'
    have hnorm : ‖p1 - p0‖ ^ 2 = 9 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [p0, p1]
    have hinner : @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (q - p0) (p1 - p0) = 3 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [p0, p1, q]
    have hparam : pmProjParam p0 p1 q = 1 / 3 := by
      rw [pmProjParam_of_ne_eq_min_max hne, hinner, hnorm]; norm_num
    rw [pmSegClosest_eq_line, hparam]; ext i; fin_cases i <;> norm_num [p0, p1]
  exact ⟨hy_ne, hLy, hLm, salmNodes_zero hy_ne hLpos, h1,
    by simpa [y] using salmNodes_last hy_ne hLpos, hpm⟩

/-- Planar grid-shock witness on a `5 × 4` grid matching the schematic boundary shock stencil:
interior neighbor `(1, 1)` lies closer to `b 2 0` than the boundary point `m 2 0`, triggering
`gridAlpha 0.2 0.005 m b 2 0 = 0.005`, while interior point `(2, 1)` retains `0.2`. -/
theorem gridShock_planar_witness :
    let m : Fin 5 → Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i j ↦
      if i = 2 ∧ j = 0 then !₂[2.7, 3]
      else if i = 1 ∧ j = 1 then !₂[4.3, 1.3]
      else !₂[5, 1]
    let b : Fin 5 → Fin 4 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ !₂[5, 1]
    (1, 1) ∈ gridShockStencil 5 4 2 0 ∧
      HasGridShock m b (gridShockStencil 5 4 2 0) 2 0 ∧
      gridAlpha 0.2 0.005 m b 2 0 = 0.005 ∧
      gridAlpha 0.2 0.005 m b 2 1 = 0.2 := by
  let m : Fin 5 → Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i j ↦
    if i = 2 ∧ j = 0 then !₂[2.7, 3]
    else if i = 1 ∧ j = 1 then !₂[4.3, 1.3]
    else !₂[5, 1]
  let b : Fin 5 → Fin 4 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ !₂[5, 1]
  have hmem : ((1 : Fin 5), (1 : Fin 4)) ∈ gridShockStencil 5 4 2 0 := by
    rw [mem_gridShockStencil_iff]; norm_num
  have hd_int : dist (m 1 1) (b 2 0) < 1 := by
    have hm11 : m 1 1 = !₂[4.3, 1.3] := by simp [m]
    have hsq : dist (m 1 1) (b 2 0) ^ 2 < 1 ^ 2 := by
      rw [hm11, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; norm_num [b, Real.dist_eq]
    nlinarith [dist_nonneg (x := m 1 1) (y := b 2 0)]
  have hd_bnd : 1 < dist (m 2 0) (b 2 0) := by
    have hm20 : m 2 0 = !₂[2.7, 3] := by simp [m]
    have hsq : 1 ^ 2 < dist (m 2 0) (b 2 0) ^ 2 := by
      rw [hm20, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; norm_num [b, Real.dist_eq]
    nlinarith [dist_nonneg (x := m 2 0) (y := b 2 0)]
  have hshock : HasGridShock m b (gridShockStencil 5 4 2 0) 2 0 :=
    ⟨(1, 1), hmem, hd_int.trans hd_bnd⟩
  have hbnd : gridAlpha 0.2 0.005 m b 2 0 = 0.005 := by
    rw [gridAlpha_def, ite_eq_right_iff.mpr (by intro h; norm_num at h)]
    exact gridShockWeight_eq_alpha2_of_shock 0.2 0.005 hshock
  exact ⟨hmem, hshock, hbnd, gridAlpha_of_interior 0.2 0.005 m b (by norm_num)⟩

/-- Planar witness for `spmBoundaryApprox` and `pmClosedBoundaryPt` in `EuclideanSpace ℝ (Fin 2)`.
-/
theorem spm_closed_pm_planar_witness :
    let ySeg : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[3, 0], !₂[3, 4]]
    let mSeg : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[1, 1], !₂[2, 5]]
    let yLoop : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[3, 0], !₂[0, 4]]
    spmBoundaryApprox ySeg mSeg 0 = !₂[0, 0] ∧
      spmBoundaryApprox ySeg mSeg 2 = !₂[3, 4] ∧
      spmBoundaryApprox ySeg mSeg 1 = !₂[1, 0] ∧
      pmClosedBoundaryPt yLoop !₂[1, -1] = !₂[1, 0] := by
  let ySeg : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[3, 0], !₂[3, 4]]
  let mSeg : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[1, 1], !₂[2, 5]]
  let yLoop : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[3, 0], !₂[0, 4]]
  have h10_seg0 : !₂[(1 : ℝ), 0] ∈ segment ℝ (ySeg 0) (ySeg 1) :=
    ⟨2 / 3, 1 / 3, by norm_num, by norm_num, by norm_num,
      by ext i; fin_cases i <;> norm_num [ySeg]⟩
  have hspm1 : spmBoundaryApprox ySeg mSeg 1 = !₂[1, 0] := by
    set z := spmBoundaryApprox ySeg mSeg 1
    have hmem := spmBoundaryApprox_mem_polygonal ySeg mSeg 1
    have hleast :=
      spmBoundaryApprox_isLeast_interior ySeg mSeg (l := (1 : Fin 3)) (by decide) (by decide)
    have hd10 : dist (mSeg 1) (!₂[(1 : ℝ), 0]) ^ 2 = 1 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; norm_num [mSeg, Real.dist_eq]
    have hz_le : dist (mSeg 1) z ^ 2 ≤ 1 := by
      have hd_le : dist (mSeg 1) z ≤ dist (mSeg 1) !₂[(1 : ℝ), 0] :=
        hleast.2 ⟨!₂[(1 : ℝ), 0], Set.mem_iUnion.mpr ⟨0, h10_seg0⟩, rfl⟩
      nlinarith [dist_nonneg (x := mSeg 1) (y := z),
        dist_nonneg (x := mSeg 1) (y := !₂[(1 : ℝ), 0])]
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at hz_le
    simp only [Real.dist_eq, sq_abs] at hz_le
    rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
    fin_cases k
    · rcases hk with ⟨a, b, -, -, hab, hcomb⟩
      have hz1 : z 1 = 0 := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcomb
        norm_num [ySeg] at h; linarith
      have hm10 : mSeg 1 0 = 1 := by norm_num [mSeg]
      have hm11 : mSeg 1 1 = 1 := by norm_num [mSeg]
      rw [hz1, hm10, hm11] at hz_le
      have hz0 : z 0 = 1 := by nlinarith
      ext i; fin_cases i <;> [exact hz0; exact hz1]
    · rcases hk with ⟨a, b, -, -, hab, hcomb⟩
      have hz0 : z 0 = 3 := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcomb
        norm_num [ySeg] at h; linarith
      have hm10 : mSeg 1 0 = 1 := by norm_num [mSeg]
      rw [hz0, hm10] at hz_le
      exfalso; nlinarith [sq_nonneg (mSeg 1 1 - z 1)]
  have hloop : pmClosedBoundaryPt yLoop !₂[1, -1] = !₂[1, 0] := by
    have h10_loop0 : !₂[(1 : ℝ), 0] ∈ segment ℝ (yLoop 0) (segEndpointNext yLoop 0) :=
      ⟨2 / 3, 1 / 3, by norm_num, by norm_num, by norm_num,
        by ext i; fin_cases i <;> norm_num [yLoop, segEndpointNext]⟩
    set w := pmClosedBoundaryPt yLoop !₂[1, -1]
    obtain ⟨hw_mem, hw_least⟩ := pmClosedBoundaryPt_isLeast yLoop !₂[1, -1]
    have hd10 : dist (!₂[(1 : ℝ), -1]) (!₂[(1 : ℝ), 0]) ^ 2 = 1 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; norm_num [Real.dist_eq]
    have hw_le : dist (!₂[(1 : ℝ), -1]) w ^ 2 ≤ 1 := by
      have hd_le : dist (!₂[(1 : ℝ), -1]) w ≤ dist (!₂[(1 : ℝ), -1]) !₂[(1 : ℝ), 0] :=
        hw_least.2 ⟨!₂[(1 : ℝ), 0], Set.mem_iUnion.mpr ⟨0, h10_loop0⟩, rfl⟩
      nlinarith [dist_nonneg (x := !₂[(1 : ℝ), -1]) (y := w),
        dist_nonneg (x := !₂[(1 : ℝ), -1]) (y := !₂[(1 : ℝ), 0])]
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at hw_le
    simp only [Real.dist_eq, sq_abs] at hw_le
    rcases Set.mem_iUnion.mp hw_mem with ⟨i, hi⟩
    fin_cases i
    · rcases hi with ⟨a, b, -, -, -, hcomb⟩
      have hw1 : w 1 = 0 := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcomb
        norm_num [yLoop, segEndpointNext] at h; linarith
      norm_num [hw1] at hw_le
      have hw0 : w 0 = 1 := by nlinarith
      ext j; fin_cases j <;> [exact hw0; exact hw1]
    · rcases hi with ⟨a, b, ha, hb, hab, hcomb⟩
      have hw0 : w 0 = 3 * a := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcomb
        norm_num [yLoop, segEndpointNext] at h; linarith
      have hw1 : w 1 = 4 * b := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcomb
        norm_num [yLoop, segEndpointNext] at h; linarith
      norm_num [hw0, hw1, show b = 1 - a by linarith] at hw_le
      exfalso; nlinarith [sq_nonneg (5 * a - 23 / 5)]
    · rcases hi with ⟨a, b, ha, hb, hab, hcomb⟩
      have hw0 : w 0 = 0 := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcomb
        norm_num [yLoop, segEndpointNext] at h; linarith
      have hw1 : 0 ≤ w 1 := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcomb
        norm_num [yLoop, segEndpointNext] at h; linarith
      norm_num [hw0] at hw_le
      exfalso; nlinarith
  exact ⟨spmBoundaryApprox_zero ySeg mSeg,
    by simpa [ySeg] using spmBoundaryApprox_last ySeg mSeg, hspm1, hloop⟩

end PlanarWitnesses

end Papers.arxiv_2303_15459
